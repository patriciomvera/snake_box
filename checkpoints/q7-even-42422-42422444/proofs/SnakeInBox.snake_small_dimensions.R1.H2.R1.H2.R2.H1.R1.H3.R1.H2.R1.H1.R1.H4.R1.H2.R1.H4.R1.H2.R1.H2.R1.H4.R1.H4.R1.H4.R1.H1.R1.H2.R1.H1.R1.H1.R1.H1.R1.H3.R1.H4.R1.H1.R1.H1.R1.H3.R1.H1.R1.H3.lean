import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117009264881107028) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 1035930175722520634) (lf 2751782949) (lf 2751782949)) (node (lf 7449747535) (lf 675614713043927048) (lf 7449747535) (lf 7449747535)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149))) (node (node (lf 1155085) (lf 9150503880653881835548) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1080980466318360660) (lf 7449600047) (lf 7449600047)) (node (lf 8120967257) (lf 1044953869933281288) (lf 8120967257) (lf 8120967257)) (node (lf 3522881) (lf 1044957173300052048) (lf 3522881) (lf 3522881))) (node (node (lf 10182836931262867980292) (lf 8043735271623384268840) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 991285) (lf 1103500665089097736) (lf 991285) (lf 991285)) (node (lf 1612349146651181094) (lf 1044926382947483668) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3359091)) (node (node (lf 6375612447) (lf 8264979113515059462196) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 1103496269055787046) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192074417) (lf 8781650062872800903194) (lf 132507192074417) (lf 132507192074417)) (lf 981879282806915083))) (node (node (node (lf 1204363) (lf 1117012563684425818) (lf 1204363) (lf 1204363)) (node (lf 128104984289445) (lf 981890277923536960) (lf 128104984289445) (lf 128104984289445)) (node (lf 132506252353741) (lf 936823494652723208) (lf 132506252353741) (lf 132506252353741)) (node (lf 3277083) (lf 7969930282029413957674) (lf 3277083) (lf 3277083))) (node (node (lf 253969) (lf 8486511165991677591580) (lf 253969) (lf 253969)) (node (lf 62126769446953) (lf 9150666041026793046100) (lf 62126769446953) (lf 62126769446953)) (node (lf 122060489244874) (lf 1044916486805815308) (lf 122060489244874) (lf 122060489244874)) (lf 3490125)) (node (node (lf 7822230220957683957892) (lf 1008898682219397160) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104466155454618) (lf 1103496267310956556) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805189808295) (lf 8191102048734865047574) (lf 135805189808295) (lf 135805189808295)) (lf 3416479)) (node (node (lf 10625756967207516225564) (lf 8855355988668131672116) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15436669062) (lf 1103500667773452336) (lf 15436669062) (lf 15436669062)) (node (lf 2007267) (lf 936853181466918944) (lf 2007267) (lf 2007267)) (lf 1008905281637974068))) (node (node (node (lf 10000343173) (lf 136347495727115) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1080969471202197568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 7969741112153366380552) (lf 14698569875) (lf 14698569875)) (node (lf 3260711) (lf 7674728344649111994430) (lf 3260711) (lf 3260711))) (node (node (lf 2214731789) (lf 8486276985408123666472) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607889) (lf 1008926170010091610) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843297) (lf 936825693675978764) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 50031738724379) (lf 7084387488397454164012) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 1103489670912180246) (lf 105565935485086) (lf 105565935485086)) (node (lf 16040960203) (lf 8191237156723686408214) (lf 16040960203) (lf 16040960203)) (lf 1008892087766876188)) (node (node (lf 1351717) (lf 981883681524891700) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1103503967650562116) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 1044926384021225508) (lf 2007253) (lf 2007253)) (lf 1116994971229945914))) (node (node (node (lf 1630343) (lf 6641602571436743295004) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 981896875664425036) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 1044939576281907208) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309873) (lf 7969930296323065118788) (lf 3309873) (lf 3309873))) (node (node (lf 1204243) (lf 7527136365566029725736) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 9150666050922397696102) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 7453340366678639755276) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 18143888236565) (lf 1035922479141011500) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 134705073340448) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 1044926383350136858) (lf 1957999) (lf 1957999)) (lf 1008898681950502923)) (node (node (lf 810740302977712260) (lf 864793389747929146) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323595) (lf 1103503968992739416) (lf 130306155323595) (lf 130306155323595)) (node (lf 25636487262) (lf 7674638259462424887334) (lf 25636487262) (lf 25636487262)) (lf 1080969473014235200)))) (node (node (node (node (lf 548875) (lf 123154362794070) (lf 548875) (lf 548875)) (node (lf 2751782921) (lf 7822338327135587500096) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 7231799291609604079624) (lf 6375989319) (lf 6375989319)) (node (lf 3162383) (lf 7969930279830390702118) (lf 3162383) (lf 3162383))) (node (node (lf 81000834017446539126980612) (lf 8855392004271011168284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 8486484175180238897236) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 666609712812425228) (lf 16711950553) (lf 16711950553)) (lf 3260743)) (node (node (lf 99516339626131) (lf 8855392010868080934952) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705077) (lf 1103463281961631756) (lf 8120705077) (lf 8120705077)) (node (lf 128108608643271) (lf 7969930269934786052116) (lf 128108608643271) (lf 128108608643271)) (lf 3506547)) (node (node (lf 4228112407) (lf 864790090273521716) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 855777395541000234) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507057660081) (lf 882796790993436704) (lf 132507057660081) (lf 132507057660081)) (lf 1080958476085461003))) (node (node (node (lf 1597587) (lf 1035951066443415563) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957412) (lf 1080969471202082880) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131956429430988) (lf 6493992579054663139336) (lf 131956429430988) (lf 131956429430988)) (node (lf 3473693) (lf 7969849220534656024624) (lf 3473693) (lf 3473693))) (node (node (lf 1187979) (lf 1080949679992897564) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 1080983764853276758) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 999919527894007962) (lf 693631310576697356) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342673)) (node (node (lf 86871553228934) (lf 1035920280117870632) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 134700106776596) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 7305703369191469744150) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539325)) (node (node (lf 1335331) (lf 8265096207105371308084) (lf 1335331) (lf 1335331)) (node (lf 4765294601) (lf 882809988421550142) (lf 4765294601) (lf 4765294601)) (node (lf 2023635) (lf 891820483057057824) (lf 2023635) (lf 2023635)) (lf 1035926879402246196))) (node (node (node (lf 11074117765) (lf 1117019160754192486) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9150666030031676768320) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 7231916385199915925512) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195179) (lf 7674737351848366751806) (lf 3195179) (lf 3195179))) (node (node (lf 3288473609) (lf 7822230227550390878248) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 1080983764853358682) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287299617) (lf 1044925282898968588) (lf 53332287299617) (lf 53332287299617)) (lf 3490139)) (node (node (lf 120407194837147) (lf 8855301941074556616748) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592289) (lf 134705744887830) (lf 4362592289) (lf 4362592289)) (node (lf 15235375275) (lf 8191246163922941165590) (lf 15235375275) (lf 15235375275)) (lf 774711497837576203)) (node (node (lf 55528894308389) (lf 1008905279289163828) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175256455500754599946) (lf 936857581996605510) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 1044931881579446308) (lf 2039929) (lf 2039929)) (lf 954868683179196480))) (node (node (node (lf 11342520453) (lf 9150359765465805717532) (lf 11342520453) (lf 11342520453)) (node (lf 1062946280693907620) (lf 1008918473428697164) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12617996333166656897046) (lf 7969876220142187741192) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3506485) (lf 7674755370644922777670) (lf 3506485) (lf 3506485))) (node (node (lf 10134659219) (lf 8265006128515753967656) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751380) (lf 1103466580228128776) (lf 134152566751380) (lf 134152566751380)) (node (lf 15504007363) (lf 1044939576550342668) (lf 15504007363) (lf 15504007363)) (lf 3424615)) (node (node (lf 1279039888305635348) (lf 8855419034664868462636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235326147) (lf 1103486373316771876) (lf 15235326147) (lf 15235326147)) (node (lf 13503521126143398363182) (lf 8781415875692177211418) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1035920282332479528)) (node (node (lf 3154452519) (lf 918836584336949306) (lf 3154452519) (lf 3154452519)) (node (lf 130306155323589) (lf 1103512765488545886) (lf 130306155323589) (lf 130306155323589)) (node (lf 3260675) (lf 7231979452087373643814) (lf 3260675) (lf 3260675)) (lf 112159246549068)))) (node (node (node (node (lf 1106053) (lf 126450683002891) (lf 1106053) (lf 1106053)) (node (lf 3288670217) (lf 9150503900445091135552) (lf 3288670217) (lf 3288670217)) (node (lf 6510223439) (lf 1044917586049024008) (lf 6510223439) (lf 6510223439)) (node (lf 3293455) (lf 1044953871946547238) (lf 3293455) (lf 3293455))) (node (node (lf 112711552868493) (lf 85768618557468) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 8486511196778003169364) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275530) (lf 6493920523659648335884) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457353)) (node (node (lf 14295474325) (lf 92365688324136) (lf 14295474325) (lf 14295474325)) (node (lf 1414164371814629418) (lf 1103472078054785036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805324288199) (lf 891795194289324054) (lf 135805324288199) (lf 135805324288199)) (lf 3424633)) (node (node (lf 12819095707) (lf 8486367063997741006900) (lf 12819095707) (lf 12819095707)) (node (lf 116561924366468) (lf 1103500667370799146) (lf 116561924366468) (lf 116561924366468)) (node (lf 1085498367919390896) (lf 855777391849848864) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 864790093561856052))) (node (node (node (lf 1409359877) (lf 1117015860944044043) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 8486484164185122619456) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7969732104954111623176) (lf 1728595) (lf 1728595)) (node (lf 3211553) (lf 7674728336952530599984) (lf 3211553) (lf 3211553))) (node (node (lf 1302667) (lf 9150666010240467468316) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 1080987063388209238) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510338135) (lf 7010456379322219577356) (lf 6510338135) (lf 6510338135)) (lf 3473749)) (node (node (lf 14563844233) (lf 9150620980841263448104) (lf 14563844233) (lf 14563844233)) (node (lf 516155) (lf 1103490770289606676) (lf 516155) (lf 516155)) (node (lf 132506789404841) (lf 7453340372176197894166) (lf 132506789404841) (lf 132506789404841)) (lf 3441023)) (node (node (lf 6644129827) (lf 9150539922645040398388) (lf 6644129827) (lf 6644129827)) (node (lf 5973352517) (lf 1103492972131467326) (lf 5973352517) (lf 5973352517)) (node (lf 1728691) (lf 127556636950560) (lf 1728691) (lf 1728691)) (lf 1116991672695062580))) (node (node (node (lf 13221798021) (lf 6641584557038233780252) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 8486457149184428113996) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311307530437) (lf 8191147077034557440008) (lf 119311307530437) (lf 119311307530437)) (node (lf 3440941) (lf 7969930293024530235454) (lf 3440941) (lf 3440941))) (node (node (lf 5436219409) (lf 810740298614734888) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1035951066443448416) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401054597152) (lf 1044926382410612748) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408225)) (node (node (lf 120409073901723) (lf 954857684774584364) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953567408) (lf 134701180551200) (lf 12953567408) (lf 12953567408)) (node (lf 129757540335786) (lf 1044949472826228758) (lf 129757540335786) (lf 129757540335786)) (lf 810740301231980584)) (node (node (lf 99517145063587) (lf 1035926877187637300) (lf 99517145063587) (lf 99517145063587)) (node (lf 981896882577490058) (lf 134705745281094) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905708437736) (lf 7674728330355460833316) (lf 136905708437736) (lf 136905708437736)) (lf 981890277923356683))) (node (node (node (lf 106507) (lf 810733701544968220) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1117004865827799116) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 7969885227341442498568) (lf 5973401685) (lf 5973401685)) (node (lf 3227961) (lf 1044949476047454278) (lf 3227961) (lf 3227961))) (node (node (lf 10403111059) (lf 9150449844055423057960) (lf 10403111059) (lf 10403111059)) (node (lf 417815) (lf 1103475376321282056) (lf 417815) (lf 417815)) (node (lf 55531981545509) (lf 8191291194421656813580) (lf 55531981545509) (lf 55531981545509)) (lf 3309935)) (node (node (lf 10537353364) (lf 9150593961442522431532) (lf 10537353364) (lf 10537353364)) (node (lf 14161633475) (lf 1103496268921569316) (lf 14161633475) (lf 14161633475)) (node (lf 131957436235950) (lf 7231979445490303877146) (lf 131957436235950) (lf 131957436235950)) (lf 1116985075625295912)) (node (node (lf 127005338427555) (lf 954865382295502906) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062963875027697860) (lf 5682227753418909384712) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3482023) (lf 8191210143922015158310) (lf 3482023) (lf 3482023)) (lf 1117004867103031372)))) (node (node (node (node (lf 1597573) (lf 136347495612427) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 954868680830386240) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192781) (lf 747672307484590088) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162391) (lf 7674701312056231444522) (lf 3162391) (lf 3162391))) (node (node (lf 6346382602072256233604) (lf 8265123215508996046876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695688745) (lf 1080980466318475348) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765570287405265141786) (lf 7453151215494289850380) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293515)) (node (node (lf 99516339626117) (lf 8265123222106065813544) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834533905444192282) (lf 1103486371706159116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 127008828350631) (lf 7231871356900223533078) (lf 127008828350631) (lf 127008828350631)) (lf 3187075)) (node (node (lf 14966841503) (lf 918833285802065972) (lf 14966841503) (lf 14966841503)) (node (lf 6912925767) (lf 1103489672657010736) (lf 6912925767) (lf 6912925767)) (node (lf 811059) (lf 999895880608120864) (lf 811059) (lf 811059)) (lf 954862086109429812))) (node (node (node (lf 2483134469) (lf 131948912345095) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 8486511185782886891584) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 7010510420318724866056) (lf 14698586323) (lf 14698586323)) (node (lf 3309861) (lf 7969930285327948841008) (lf 3309861) (lf 3309861))) (node (node (lf 1433759) (lf 7822194198753371848744) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 136347495727190) (lf 106114751766673) (lf 106114751766673)) (node (lf 123160269373598) (lf 8191048000041778364428) (lf 123160269373598) (lf 123160269373598)) (lf 3408215)) (node (node (lf 118757323341960) (lf 810742496698466348) (lf 118757323341960) (lf 118757323341960)) (node (lf 864796144299262110) (lf 1103472078725873686) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1117024664621465768) (lf 1044939577221431318) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 756690501989793803)) (node (node (lf 12013854883) (lf 1035926877187522612) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061658427460) (lf 134705745215550) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 958565) (lf 127557845057568) (lf 958565) (lf 958565)) (lf 864793387331960843))) (node (node (node (lf 581639) (lf 8043537106642709839900) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1035940071327055948) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098995421161226388) (lf 7305766411889671651336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178801) (lf 1044957172092092478) (lf 3178801) (lf 3178801))) (node (node (lf 11879456905) (lf 7084387486198430908456) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 9150666047623862812768) (lf 12148170899) (lf 12148170899)) (node (lf 15101313232) (lf 7969759128750899150860) (lf 15101313232) (lf 15101313232)) (lf 3375461)) (node (node (lf 8043618172539944263818) (lf 8855392013067104190508) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581232) (lf 134703328296992) (lf 1581232) (lf 1581232)) (node (lf 1941677) (lf 855768595756744730) (lf 1941677) (lf 1941677)) (lf 918826692020633640)) (node (node (lf 99517413499013) (lf 9150620987438333214772) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104460) (lf 972891876573773904) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3113076) (lf 1044957170347261988) (lf 3113076) (lf 3113076)) (lf 1035933476472012864))) (node (node (node (lf 1155211) (lf 8264979100320919928860) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 981901273039814740) (lf 7449485359) (lf 7449485359)) (node (lf 8120901719) (lf 7969930263337716285448) (lf 8120901719) (lf 8120901719)) (node (lf 3473723) (lf 8191291228506517274698) (lf 3473723) (lf 3473723))) (node (node (lf 14161240211) (lf 918826689671823400) (lf 14161240211) (lf 14161240211)) (node (lf 4228177943) (lf 1103489669972656136) (lf 4228177943) (lf 4228177943)) (node (lf 1603345245796859940) (lf 7969687075554907602964) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3457393)) (node (node (lf 1302559) (lf 8855473077860397006892) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 1103478676869480486) (lf 5704884293) (lf 5704884293)) (node (lf 202317723713584) (lf 1044942876024799258) (lf 202317723713584) (lf 202317723713584)) (lf 837764092583575563)) (node (node (lf 1035923583082487942) (lf 1008908577824047162) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1062963875027648652) (lf 7674476113383164837896) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3227913) (lf 7674728331454972461094) (lf 3227913) (lf 3227913)) (lf 116557561495636))))) (node (node (node (node (node (lf 286725) (lf 1117009263874179083) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 1116994970223149114) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 6124994647185017716744) (lf 5302214727) (lf 5302214727)) (node (lf 3244301) (lf 8191246172719034187814) (lf 3244301) (lf 3244301))) (node (node (lf 42334217805837) (lf 954848888681562140) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1117009263874195540) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930389) (lf 1044957168468213768) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 8781650092559614853200) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 8265096200508301541416) (lf 10537312403) (lf 10537312403)) (node (lf 532521) (lf 1103503963624030216) (lf 532521) (lf 532521)) (node (lf 1612345298024710182) (lf 1044931880505704468) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3391859)) (node (node (lf 2080595991) (lf 9150422829054728552500) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1103500667102363686) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507191877809) (lf 936838887815544864) (lf 132507191877809) (lf 132507191877809)) (lf 1008900880973791243))) (node (node (node (lf 1335435) (lf 123154362826848) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 1008911876090413120) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085556881) (lf 972852292208558088) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326235) (lf 7231979457584931782704) (lf 3326235) (lf 3326235))) (node (node (lf 253963) (lf 8855446047466539712540) (lf 253963) (lf 253963)) (node (lf 62125695639569) (lf 1008926169741606998) (lf 62125695639569) (lf 62125695639569)) (node (lf 122060489244826) (lf 8781316788803793485836) (lf 122060489244826) (lf 122060489244826)) (lf 3539277)) (node (node (lf 1237015) (lf 8486511172588747358248) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 1103500665357533196) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076870068535266394310) (lf 1044926383081701398) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441021)) (node (node (lf 87046201075363972919820304) (lf 9150503893848021368884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457193447558) (lf 1103503966308384816) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007251) (lf 972881979022753824) (lf 2007251) (lf 2007251)) (lf 1008905281906409524))) (node (node (node (lf 11074084997) (lf 136348770959460) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1116998268758032448) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 8191102041038283653128) (lf 1744981) (lf 1744981)) (node (lf 3309863) (lf 7969876249829001691198) (lf 3309863) (lf 3309863))) (node (node (lf 3288473613) (lf 9150359772062875484200) (lf 3288473613) (lf 3288473613)) (node (lf 7084346957107568115856) (lf 8486511200076538052698) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53332690018385) (lf 972854491231813644) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 85232590957989897410068490) (lf 8486340038001930223660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844126878) (lf 1103490770423824406) (lf 105015844126878) (lf 105015844126878)) (node (lf 15906660555) (lf 1044942875756363798) (lf 15906660555) (lf 15906660555)) (lf 1035913683047514123)) (node (node (lf 55528894275619) (lf 8486484157588052852788) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 134705745264708) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 7969759141945038684196) (lf 2007221) (lf 2007221)) (lf 1116994970222805003))) (node (node (node (lf 1122313) (lf 8264916049926136627228) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 8486484170782192386124) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391797) (lf 8191291225207982391364) (lf 3391797) (lf 3391797))) (node (node (lf 1543675923) (lf 7822284270745919422504) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1103458883646619656) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6778806339) (lf 7674701295563557027852) (lf 6778806339) (lf 6778806339)) (lf 3539301)) (node (node (lf 18143888236557) (lf 1080958476085805100) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 16443572256) (lf 13356277955) (lf 13356277955)) (node (lf 7584211047) (lf 7010528444612839030810) (lf 7584211047) (lf 7584211047)) (lf 92365687947271)) (node (node (lf 810742502000967812) (lf 8486367067296275890234) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082829) (lf 134705745428568) (lf 114912724082829) (lf 114912724082829)) (node (lf 25636487230) (lf 7969786164642314584102) (lf 25636487230) (lf 25636487230)) (lf 1116998269764829248)))) (node (node (node (node (lf 548883) (lf 123151745466379) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 918839882871832640) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 7305586267904576503816) (lf 7449731143) (lf 7449731143)) (node (lf 3211535) (lf 8191291208715307974694) (lf 3211535) (lf 3211535))) (node (node (lf 112709673787525) (lf 9150539909450900865052) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 8855419056655101018196) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007636) (lf 6051198665889813790732) (lf 136354476007636) (lf 136354476007636)) (lf 3293511)) (node (node (lf 117110136283283) (lf 9150539916047970631720) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405189058732654632) (lf 693631316280950796) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 135805726957799) (lf 693636808134836246) (lf 135805726957799) (lf 135805726957799)) (lf 3252619)) (node (node (lf 6375596055) (lf 8043645206227906461748) (lf 6375596055) (lf 6375596055)) (node (lf 112163408068740) (lf 1103489672254357546) (lf 112163408068740) (lf 112163408068740)) (node (lf 132506789224625) (lf 891803990382395424) (lf 132506789224625) (lf 132506789224625)) (lf 1116987274648551468))) (node (node (node (lf 1597603) (lf 1080987064931844192) (lf 1597603) (lf 1597603)) (node (lf 1044928033423917192) (lf 1116998268757917760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123159329734800) (lf 7231862342004387381256) (lf 123159329734800) (lf 123159329734800)) (node (lf 3490077) (lf 8191210149419573297200) (lf 3490077) (lf 3490077))) (node (node (lf 1187975) (lf 1116978477548732444) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 1117012562409111638) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1826911) (lf 6125012663782550487052) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 10134659209) (lf 1080956277062664232) (lf 10134659209) (lf 10134659209)) (node (lf 4362592315) (lf 1103475377126588436) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266164902) (lf 1044931880639922198) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103)) (node (node (lf 2617548835) (lf 954862083760619572) (lf 2617548835) (lf 2617548835)) (node (lf 5973352519) (lf 1103489673596534846) (lf 5973352519) (lf 5973352519)) (node (lf 2023603) (lf 936856480001851424) (lf 2023603) (lf 2023603)) (lf 1035926877187244043))) (node (node (node (lf 13221601413) (lf 1117024657037197319) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 954875276960628812) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 7305703361494888349704) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260715) (lf 7969885257028256448574) (lf 3260715) (lf 3260715))) (node (node (lf 5435957257) (lf 810740297675210792) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827497287824) (lf 1117012562409193562) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1585320401457315920) (lf 6272640659568023879692) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539291)) (node (node (lf 102814874558611) (lf 9150449846254446313516) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 1103475377529241626) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857723248842) (lf 1044943975268007958) (lf 130857723248842) (lf 130857723248842)) (lf 774711504212951080)) (node (node (lf 55528894341157) (lf 8486511179185817124916) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1103496271203270726) (lf 13758980291) (lf 13758980291)) (node (lf 206716307144792) (lf 7674701308757696561188) (lf 206716307144792) (lf 206716307144792)) (lf 954868679756480523))) (node (node (node (lf 11342585993) (lf 7084360458003596869660) (lf 11342585993) (lf 11342585993)) (node (lf 1062946280693907596) (lf 9150593979034708475980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12617996333166656798742) (lf 8191237149027105013768) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3522869) (lf 8191264204709729747014) (lf 3522869) (lf 3522869))) (node (node (lf 10403094675) (lf 864783494143279144) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 134699301470216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504007331) (lf 7674728317161321299980) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 1279039888305635340) (lf 9150566939844758159404) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 1103489671851704356) (lf 13624729795) (lf 13624729795)) (node (lf 16175194343) (lf 7674638252865355120666) (lf 16175194343) (lf 16175194343)) (lf 1080956278606266408)) (node (node (lf 6912548903) (lf 9150503897146556252218) (lf 6912548903) (lf 6912548903)) (node (lf 114912724033677) (lf 134706148212846) (lf 114912724033677) (lf 114912724033677)) (node (lf 3318163) (lf 7305766428382346068006) (lf 3318163) (lf 3318163)) (lf 112156897542155)))) (node (node (node (node (lf 1138821) (lf 131950455947350) (lf 1138821) (lf 1138821)) (node (lf 97318121824421) (lf 954868679890862144) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192783) (lf 8781325793804024987656) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326223) (lf 1044957170481479718) (lf 3326223) (lf 3326223))) (node (node (lf 95118293049477) (lf 1035913683047989276) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 8855446078252865290324) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275482) (lf 7010429357724455305228) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490121)) (node (node (lf 12147925125) (lf 1035920280117755944) (lf 12147925125) (lf 12147925125)) (node (lf 1414164371814629402) (lf 1103473177566429196) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108608413863) (lf 7231862349700968775702) (lf 128108608413863) (lf 128108608413863)) (lf 3449251)) (node (node (lf 14966579355) (lf 8855301945472603127860) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 134705745051690) (lf 1630279) (lf 1630279)) (node (lf 1085498367650955440) (lf 855780690384781344) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 864790088797028363))) (node (node (node (lf 2483101701) (lf 1117015862219309152) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 8855419045659984740416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 8191093033839028895752) (lf 5839167571) (lf 5839167571)) (node (lf 3244321) (lf 1044942877501194288) (lf 3244321) (lf 3244321))) (node (node (lf 1433739) (lf 6641602578033813061672) (lf 1433739) (lf 1433739)) (node (lf 106114751766697) (lf 1117015860944044118) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510338127) (lf 7453178237092054122508) (lf 6510338127) (lf 6510338127)) (lf 3490133)) (node (node (lf 10067542152) (lf 9150666016837537234984) (lf 10067542152) (lf 10067542152)) (node (lf 516127) (lf 1103496267847827476) (lf 516127) (lf 516127)) (node (lf 136904835915945) (lf 7674701301061115166742) (lf 136904835915945) (lf 136904835915945)) (lf 3473791)) (node (node (lf 11208532131) (lf 981883680853770292) (lf 11208532131) (lf 11208532131)) (node (lf 5436383241) (lf 1103496270666399806) (lf 5436383241) (lf 5436383241)) (node (lf 1108019663920054450) (lf 999913472794427424) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1116991671687872523))) (node (node (node (lf 73735) (lf 7084306414808068325404) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 8855392030659290234956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311307415701) (lf 1044931879700398088) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457325) (lf 8191291221909447508030) (lf 3457325) (lf 3457325))) (node (node (lf 9731940489) (lf 8486313014205142695976) (lf 9731940489) (lf 9731940489)) (node (lf 483379) (lf 1080987063388242016) (lf 483379) (lf 483379)) (node (lf 123710025179345) (lf 7010528436916257636364) (lf 123710025179345) (lf 123710025179345)) (lf 3440993)) (node (node (lf 120409073868947) (lf 8043735273822407524396) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953567408) (lf 134701314785312) (lf 12953567408) (lf 12953567408)) (node (lf 130857051963562) (lf 8191327228716233981974) (lf 130857051963562) (lf 130857051963562)) (lf 837761893560287243)) (node (node (lf 99517413499043) (lf 1080962874132430900) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1103512763877933126) (lf 1679437) (lf 1679437)) (node (lf 136905708437720) (lf 1044942876695887908) (lf 136905708437720) (lf 136905708437720)) (lf 1008911876090232843))) (node (node (node (lf 221195) (lf 8486313007608072929308) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8855473095452583051340) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 8191246156226359771144) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277113) (lf 8191327255104513048646) (lf 3277113) (lf 3277113))) (node (node (lf 12013723795) (lf 7822338313941447966760) (lf 12013723795) (lf 12013723795)) (node (lf 516135) (lf 1103478674856214536) (lf 516135) (lf 516135)) (node (lf 1603345245797105732) (lf 1044949472155140108) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3375473)) (node (node (lf 10537353356) (lf 1035922479141126188) (lf 10537353356) (lf 10537353356)) (node (lf 8338874188302428700867) (lf 1103500666968145956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974385) (lf 7674701303260138422298) (lf 1974385) (lf 1974385)) (lf 1116985074618007563)) (node (node (lf 783718705347707014) (lf 9150539925943575281722) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 936861435992506508) (lf 6124949611188743929864) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3383707) (lf 1044939578295173158) (lf 3383707) (lf 3383707)) (lf 116557292945492)))) (node (node (node (node (lf 1204359) (lf 1008926169741606923) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 8486457142587358347328) (lf 128104984289447) (lf 128104984289447)) (node (lf 7584096337) (lf 855758700152094728) (lf 7584096337) (lf 7584096337)) (node (lf 3227927) (lf 7969849217236121141290) (lf 3227927) (lf 3227927))) (node (node (lf 7526974222789667537028) (lf 8486484144393913319452) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 1117009263874310228) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066907) (lf 7674512144379207122956) (lf 122610245066907) (lf 122610245066907)) (lf 3342667)) (node (node (lf 117108525670533) (lf 981877084455125032) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 1103489670241091596) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805726941383) (lf 7305658333195195957270) (lf 135805726941383) (lf 135805726941383)) (lf 3219847)) (node (node (lf 53330676293661) (lf 8265060178308352278580) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 1103490772168654896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 127555160375328) (lf 679987) (lf 679987)) (lf 98965106901044))) (node (node (node (lf 4630618117) (lf 131950455947364) (lf 4630618117) (lf 4630618117)) (node (lf 12550774955) (lf 8855446067257749012544) (lf 12550774955) (lf 12550774955)) (node (lf 14295916739) (lf 7231871349203642138632) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 1044953872617635888) (lf 3162407) (lf 3162407))) (node (node (lf 783713206245867654) (lf 774711500656181288) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 132504104607917) (lf 1080990361923141718) (lf 132504104607917) (lf 132504104607917)) (node (lf 123160269373598) (lf 1044919785340747788) (lf 123160269373598) (lf 123160269373598)) (lf 3424599)) (node (node (lf 14496743560) (lf 8264952087519248678956) (lf 14496743560) (lf 14496743560)) (node (lf 105565935583406) (lf 1103473178237517846) (lf 105565935583406) (lf 105565935583406)) (node (lf 131957033582760) (lf 8781505945485701529622) (lf 131957033582760) (lf 131957033582760)) (lf 810733698323546123)) (node (node (lf 15235080355) (lf 1080962874132316212) (lf 15235080355) (lf 15235080355)) (node (lf 1477229060987322376) (lf 1103490773510832196) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 958549) (lf 6494001601647080685604) (lf 958549) (lf 958549)) (lf 102260353220619))) (node (node (node (lf 1122439) (lf 8264898035527627112476) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 1080976068271849548) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070629994644) (lf 7674701293364533772296) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211569) (lf 7674737355146901635140) (lf 3211569) (lf 3211569))) (node (node (lf 14026940553) (lf 8043618178033072422952) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 1080990361923141732) (lf 12550824099) (lf 12550824099)) (node (lf 123709958062288) (lf 7969786150348663422988) (lf 123709958062288) (lf 123709958062288)) (lf 3391845)) (node (node (lf 8043618171440365453450) (lf 9150539918246993887276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 134703462531104) (lf 1597507) (lf 1597507)) (node (lf 16175177933) (lf 936833390257373210) (lf 16175177933) (lf 16175177933)) (lf 954855489039663144)) (node (node (lf 6641602578041397330052) (lf 9150666023434607001652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1495237412451287052) (lf 1103500669920936016) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007277) (lf 7010555472807673069606) (lf 2007277) (lf 2007277)) (lf 1080969471201902599))) (node (node (node (lf 1269899) (lf 8265006121918684200988) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1008922871206690900) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 8191291192222633558024) (lf 6510288981) (lf 6510288981)) (node (lf 3506491) (lf 8191327260602071187536) (lf 3506491) (lf 3506491))) (node (node (lf 7748434236364146507923) (lf 8486421100596199784488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396149972701069334) (lf 1103490769484300296) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1892455) (lf 855765297221861396) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 2214846491) (lf 9150620983040286703660) (lf 2214846491) (lf 2214846491)) (node (lf 6778626117) (lf 1103486373450989606) (lf 6778626117) (lf 6778626117)) (node (lf 1657386792661942320) (lf 7969930273233320935450) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 864785690750451723)) (node (node (lf 1035923583015338118) (lf 8486511182484352008250) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1044912088490803208) (lf 5436465227) (lf 5436465227)) (node (lf 3260681) (lf 8191237165519779430438) (lf 3260681) (lf 3260681)) (lf 1035944471588290644))))) (node (node (node (node (node (lf 155659) (lf 1117009265149542484) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 9150620990736868098106) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 6493929528659879837704) (lf 6375989323) (lf 6375989323)) (node (lf 3260685) (lf 1044943976341749798) (lf 3260685) (lf 3260685))) (node (node (lf 80999653353768227677749252) (lf 8265096193911231774748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8265123246295321624660) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 5534689831825006821388) (lf 15101272277) (lf 15101272277)) (node (lf 3211591) (lf 1044957173836922968) (lf 3211591) (lf 3211591))) (node (node (lf 12147925139) (lf 954855486690852904) (lf 12147925139) (lf 12147925139)) (node (lf 991297) (lf 134705744773128) (lf 991297) (lf 991297)) (node (lf 1612349146650951718) (lf 8191210134026410508308) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3424627)) (node (node (lf 4228112411) (lf 7527136372163099492404) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 134705745018918) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507057856721) (lf 127554354970656) (lf 132507057856721) (lf 132507057856721)) (lf 1035922481355735084))) (node (node (node (lf 1597579) (lf 123152013983755) (lf 1597579) (lf 1597579)) (node (lf 128104984289417) (lf 105559827857472) (lf 128104984289417) (lf 128104984289417)) (node (lf 132505178579089) (lf 127552475889672) (lf 132505178579089) (lf 132505178579089)) (node (lf 3375389) (lf 7305766433879904206896) (lf 3375389) (lf 3375389))) (node (node (lf 647215) (lf 9150593952646429409308) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 119853479051350) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060489179290) (lf 7231799293808627335180) (lf 122060489179290) (lf 122060489179290)) (lf 3178833)) (node (node (lf 5838659603) (lf 8855446054063609479208) (lf 5838659603) (lf 5838659603)) (node (lf 102816283967642) (lf 134705744805900) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076870068535266394278) (lf 8781397859094644441110) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473789)) (node (node (lf 10625756967207516225552) (lf 954862082821095476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436399685) (lf 134705745100848) (lf 5436399685) (lf 5436399685)) (node (lf 2007219) (lf 999903577189629984) (lf 2007219) (lf 2007219)) (lf 98962757812235))) (node (node (node (lf 13221568645) (lf 1080990363466727526) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 8855473088855513284672) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 1044926382142177288) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326247) (lf 8191237178713918963774) (lf 3326247) (lf 3326247))) (node (node (lf 5435957261) (lf 7084360464600666636328) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320616) (lf 8855446081551400173658) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332690018337) (lf 7231862344203410636812) (lf 53332690018337) (lf 53332690018337)) (lf 3440987)) (node (node (lf 87421711769747) (lf 7822284272944942678060) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 1103496267982045206) (lf 1581121) (lf 1581121)) (node (lf 15906463915) (lf 7674737329858134196246) (lf 15906463915) (lf 15906463915)) (lf 1116978477548142603)) (node (node (lf 29140078370853) (lf 8855419039062914973748) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175202411205714526218) (lf 1103512763743715396) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130791) (lf 7969786163542802956324) (lf 16712130791) (lf 16712130791)) (lf 1116994971498381370))) (node (node (node (lf 9740061023700435124228) (lf 774704904525938716) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 8855419052257054507084) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 7453367386077380771848) (lf 52232641372183) (lf 52232641372183)) (node (lf 3424565) (lf 1044949475913236548) (lf 3424565) (lf 3424565))) (node (node (lf 1812111379) (lf 864783493203755048) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 1103463281693196296) (lf 99517816152213) (lf 99517816152213)) (node (lf 6778806307) (lf 7969849200743446724620) (lf 6778806307) (lf 6778806307)) (lf 3359079)) (node (node (lf 15944730714125) (lf 1116987273641639980) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1103473179177041956) (lf 13624713411) (lf 13624713411)) (node (lf 7584210991) (lf 7674611231267590848538) (lf 7584210991) (lf 7584210991)) (lf 92368037249064)) (node (node (lf 810742502202318980) (lf 9150449853951027707962) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130305886871749) (lf 1103512765085892696) (lf 130305886871749) (lf 130305886871749)) (node (lf 25636356158) (lf 8191147093527231856678) (lf 25636356158) (lf 25636356158)) (lf 1116998268757737483)))) (node (node (node (node (lf 548899) (lf 9060515926) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 8043699256020504772672) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 7674521149379438624776) (lf 7449862223) (lf 7449862223)) (node (lf 3244303) (lf 1044949473899970598) (lf 3244303) (lf 3244303))) (node (node (lf 95118293082253) (lf 981870486714236956) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 9150566961834990714964) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (lf 3342663)) (node (node (lf 10537312389) (lf 981877083784003624) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 1103466580496564236) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 7010456384819777716246) (lf 131407277777095) (lf 131407277777095)) (lf 3375481)) (node (node (lf 6375858207) (lf 8265006135112823734324) (lf 6375858207) (lf 6375858207)) (node (lf 116561454579844) (lf 1103490771766001706) (lf 116561454579844) (lf 116561454579844)) (node (lf 1085498367919587536) (lf 972868784883023904) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1116987273641295883))) (node (node (node (lf 7158066364012550996100) (lf 1080987063388209163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 8265123235300205346880) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131955422757008) (lf 7305649318299359805448) (lf 131955422757008) (lf 131955422757008)) (node (lf 3522845) (lf 1044939578966261808) (lf 3522845) (lf 3522845))) (node (node (lf 1302673) (lf 8855473069064303984668) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 123152013983830) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775)) (lf 3391829)) (node (node (lf 14563860629) (lf 1116985074618499112) (lf 14563860629) (lf 14563860629)) (node (lf 4362592315) (lf 1103478675661520916) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 7231979443291280621590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 2885984291) (lf 8486457135990288580660) (lf 2885984291) (lf 2885984291)) (node (lf 5436399625) (lf 1103490773108179006) (lf 5436399625) (lf 5436399625)) (node (lf 1859795) (lf 127556502716448) (lf 1859795) (lf 1859795)) (lf 1035926879670681652))) (node (node (node (lf 11074183301) (lf 1117024657037197323) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 8043735291414593568844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12544308434414017740820) (lf 7674638242969750470664) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3375405) (lf 8191246185913173721150) (lf 3375405) (lf 3375405))) (node (node (lf 3288604689) (lf 8043591156435308150824) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827363070096) (lf 9150621008329054142554) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1585320401457315872) (lf 7674593209172499939340) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163)) (node (node (lf 120407060603027) (lf 8486421102795223040044) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362477601) (lf 1103489671180615706) (lf 4362477601) (lf 4362477601)) (node (lf 130857723248810) (lf 7969930271034297679894) (lf 130857723248810) (lf 130857723248810)) (lf 810740300963545128)) (node (node (lf 55528894275589) (lf 8855446060660679245876) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698520779) (lf 1103500669249847366) (lf 14698520779) (lf 14698520779)) (node (lf 136905775456473) (lf 7969849213937586257956) (lf 136905775456473) (lf 136905775456473)) (lf 105562176667712))) (node (node (node (lf 756683911430455428) (lf 7822230220953321111580) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062944631225090188) (lf 1035940071327170636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 1044942874816839688) (lf 1777753) (lf 1777753)) (node (lf 3408183) (lf 7969930297422576746566) (lf 3408183) (lf 3408183))) (node (node (lf 12013707411) (lf 8486367057400671240232) (lf 12013707411) (lf 12013707411)) (node (lf 134152566636692) (lf 1103472077786349576) (lf 134152566636692) (lf 134152566636692)) (node (lf 1859779) (lf 1044942875085275148) (lf 1859779) (lf 1859779)) (lf 3506535)) (node (node (lf 1279038238836817932) (lf 1008900881242652716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 1103490771363348516) (lf 14161600707) (lf 14161600707)) (node (lf 16175194287) (lf 8191147086930162090010) (lf 16175194287) (lf 16175194287)) (lf 1080956277062172683)) (node (node (lf 88859811084653856798556166) (lf 954865381355978810) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 5460866824533992112136) (lf 130306155323533) (lf 130306155323533)) (node (lf 3350935) (lf 7453340380972290916390) (lf 3350935) (lf 3350935)) (lf 1035940071326973963)))) (node (node (node (node (lf 1204357) (lf 131948912230411) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 8043735284817523802176) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223437) (lf 693629111553441800) (lf 6510223437) (lf 6510223437)) (node (lf 3195157) (lf 7969786166841337839658) (lf 3195157) (lf 3195157))) (node (node (lf 112710479093893) (lf 1080949679992782876) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 9150593983432754987092) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224209946) (lf 7231790286609372577804) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162443)) (node (node (lf 14295408773) (lf 1080956277062549544) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371814563866) (lf 1103475376589717516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 131407143526599) (lf 1044925283570057238) (lf 131407143526599) (lf 131407143526599)) (lf 3473785)) (node (node (lf 12819095703) (lf 9150449850652492824628) (lf 12819095703) (lf 12819095703)) (node (lf 5839052867) (lf 855780694075883568) (lf 5839052867) (lf 5839052867)) (node (lf 1085497268139327664) (lf 891809487940616224) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 918833285130780683))) (node (node (node (lf 4630585349) (lf 126452897726564) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 9150566950839874437184) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107603027) (lf 1044925282630533128) (lf 6107603027) (lf 6107603027)) (node (lf 3277089) (lf 7674737344151785357360) (lf 3277089) (lf 3277089))) (node (node (lf 1302663) (lf 7084324435803647606824) (lf 1302663) (lf 1302663)) (node (lf 97318390276241) (lf 126450683117654) (lf 97318390276241) (lf 97318390276241)) (node (lf 6376087639) (lf 7674539165976971395084) (lf 6376087639) (lf 6376087639)) (lf 3539285)) (node (node (lf 118757323341960) (lf 7084360466799689891884) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691405487) (lf 134705744871444) (lf 106115691405487) (lf 106115691405487)) (node (lf 136905372803241) (lf 7969849206241004863510) (lf 136905372803241) (lf 136905372803241)) (lf 3506559)) (node (node (lf 11476967587) (lf 1008905279020646452) (lf 11476967587) (lf 11476967587)) (node (lf 5973254153) (lf 972881980969123902) (lf 5973254153) (lf 5973254153)) (node (lf 2007157) (lf 127557308121120) (lf 2007157) (lf 2007157)) (lf 1116991672963498036))) (node (node (node (lf 188423) (lf 7822176177757792567324) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 9150539935839179931724) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1098997070630109380) (lf 8781442887394336833544) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3506477) (lf 1044949475510583358) (lf 3506477) (lf 3506477))) (node (node (lf 11879456909) (lf 8855247895680004816936) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 1117015860944076896) (lf 12550840499) (lf 12550840499)) (node (lf 123709958062288) (lf 7305676342096147333132) (lf 123709958062288) (lf 123709958062288)) (lf 3490145)) (node (node (lf 6862900449933387776138) (lf 8265096202707324796972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581246) (lf 134701985955872) (lf 1581246) (lf 1581246)) (node (lf 1974509) (lf 1044953870872805398) (lf 1974509) (lf 1974509)) (lf 864783496492089384)) (node (node (lf 99517413531813) (lf 1116991671688265780) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 1103496271471706186) (lf 44535388872717) (lf 44535388872717)) (node (lf 1121531563521933528) (lf 7969885242734605287460) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 105562176782400))) (node (node (node (lf 352267) (lf 9150395794262824747036) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 9150621000632472748108) (lf 3288719399) (lf 3288719399)) (node (lf 6510288983) (lf 1044943974328483848) (lf 6510288983) (lf 6510288983)) (node (lf 3359035) (lf 1044953874094030918) (lf 3359035) (lf 3359035))) (node (node (lf 14161207443) (lf 8043699242826365239336) (lf 14161207443) (lf 14161207443)) (node (lf 516119) (lf 855758703843328008) (lf 516119) (lf 516119)) (node (lf 1603345245797105700) (lf 8191327223218675843084) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3408241)) (node (node (lf 86321998758028) (lf 1080958476085919788) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1103503965503078436) (lf 1613893) (lf 1613893)) (node (lf 62129856716849) (lf 7969849208440028119066) (lf 62129856716849) (lf 62129856716849)) (lf 1116985075893731368)) (node (node (lf 8486285992611741450374) (lf 1008908577555529786) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027697804) (lf 7231754255613330292744) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3178761) (lf 8781505954281794551846) (lf 3178761) (lf 3178761)) (lf 1008922873824018516)))) (node (node (node (node (lf 1335431) (lf 1035947767908483083) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 8855392024062220468288) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223377) (lf 882780298318970888) (lf 6510223377) (lf 6510223377)) (node (lf 3277079) (lf 8191210146121038413866) (lf 3277079) (lf 3277079))) (node (node (lf 7527046280383705464964) (lf 9150566931048665137180) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 8855473099850629562452) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245001371) (lf 7969660049559096819724) (lf 122610245001371) (lf 122610245001371)) (lf 3440973)) (node (node (lf 117110136348821) (lf 8855419032465845207080) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911211163) (lf 1103490769752735756) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805726941351) (lf 7453232285785140805654) (lf 135805726941351) (lf 135805726941351)) (lf 3375485)) (node (node (lf 10625612834976808796176) (lf 918833286741590068) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356253318) (lf 1103492971191943216) (lf 13356253318) (lf 13356253318)) (node (lf 1666395640378834994) (lf 882809985133166624) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 98961818288139))) (node (node (node (lf 4630814725) (lf 131948912345099) (lf 4630814725) (lf 4630814725)) (node (lf 12550791339) (lf 9150593972437638709312) (lf 12550791339) (lf 12550791339)) (node (lf 14295916691) (lf 7305658325498614562824) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 1044957171152568368) (lf 3211559) (lf 3211559))) (node (node (lf 1187857) (lf 8043555127638289121320) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 1117019159478976598) (lf 106114751733905) (lf 106114751733905)) (node (lf 15034212510) (lf 855760899175350284) (lf 15034212510) (lf 15034212510)) (lf 3473751)) (node (node (lf 14496727176) (lf 8486313016404165951532) (lf 14496727176) (lf 14496727176)) (node (lf 105565935583390) (lf 1103478675795738646) (lf 105565935583390) (lf 105565935583390)) (node (lf 136355080093864) (lf 7305793441184017317910) (lf 136355080093864) (lf 136355080093864)) (lf 864776894657298443)) (node (node (lf 12013887651) (lf 1116991671688151092) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061658427400) (lf 1103496271069052996) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 958517) (lf 7231871364596804927524) (lf 958517) (lf 958517)) (lf 981886979388424203))) (node (node (node (lf 1237127) (lf 756690506016423964) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 1117004865827684428) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775721043) (lf 7969849198544423469064) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244337) (lf 7969885260326791331908) (lf 3244337) (lf 3244337))) (node (node (lf 14027202705) (lf 8264979106917989695528) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 1117019159478976612) (lf 12550824083) (lf 12550824083)) (node (lf 15101264080) (lf 1044931879968833548) (lf 15101264080) (lf 15101264080)) (lf 3424613)) (node (node (lf 8043618172539877081226) (lf 1008900880974135340) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 134704133701664) (lf 4765294659) (lf 4765294659)) (node (lf 16175177901) (lf 972862187813208090) (lf 16175177901) (lf 16175177901)) (lf 92368037134376)) (node (node (lf 810742502202319010) (lf 7822284280641524072506) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1495239061920055308) (lf 134705745363024) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1999084) (lf 7231916401692590342182) (lf 1999084) (lf 1999084)) (lf 1080969472745799744))) (node (node (node (lf 1400971) (lf 9150449837458353291292) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 116554944135252) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1044949471886704648) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522875) (lf 1044953874765119568) (lf 3522875) (lf 3522875))) (node (node (lf 1220629) (lf 9150503887250951602216) (lf 1220629) (lf 1220629)) (node (lf 532533) (lf 1103492968507588616) (lf 532533) (lf 532533)) (node (lf 61029808136231) (lf 972858889278324756) (lf 61029808136231) (lf 61029808136231)) (lf 3506545)) (node (node (lf 2214846487) (lf 9150666019036560490540) (lf 2214846487) (lf 2214846487)) (node (lf 6778691653) (lf 1103489671985922086) (lf 6778691653) (lf 6778691653)) (node (lf 202317723467824) (lf 8191291202118238208026) (lf 202317723467824) (lf 202317723467824)) (lf 918828887084204043)) (node (node (lf 1384489) (lf 8855446063959214129210) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 1044916486537379848) (lf 5436465223) (lf 5436465223)) (node (lf 3293449) (lf 1044942876830105638) (lf 3293449) (lf 3293449)) (lf 1035944469373550603))))) (node (node (node (node (node (lf 286731) (lf 119855827861590) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 9150666026733141884986) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 7010438362724686807048) (lf 7449731147) (lf 7449731147)) (node (lf 3326221) (lf 8781541983078813581350) (lf 3326221) (lf 3326221))) (node (node (lf 81000833945388945089052676) (lf 954848889621086236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 981901273710936148) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 5682263784414951669772) (lf 16711885013) (lf 16711885013)) (node (lf 3227975) (lf 1071984269159415896) (lf 3227975) (lf 3227975))) (node (node (lf 14295408787) (lf 8486457129393218813992) (lf 14295408787) (lf 14295408787)) (node (lf 991273) (lf 1103512759717183496) (lf 991273) (lf 991273)) (node (lf 13208364209366475784230) (lf 7969885233938512265236) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3473779)) (node (node (lf 6375596059) (lf 7822284277342989189172) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366530) (lf 1103512761730449446) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507057856689) (lf 855775192826560544) (lf 132507057856689) (lf 132507057856689)) (lf 1035922479140667403))) (node (node (node (lf 1335443) (lf 1035951068658057312) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 1035933474257289280) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353681) (lf 6125057697579801018376) (lf 132506252353681) (lf 132506252353681)) (node (lf 3391773) (lf 7453340386469849055280) (lf 3391773) (lf 3391773))) (node (node (lf 81605370723245044590002182) (lf 1035913683048103964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 1035947767908483158) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120410617757850) (lf 7674521151578461880332) (lf 120410617757850) (lf 120410617757850)) (lf 3211601)) (node (node (lf 10256777031044682629126) (lf 9150593959243499175976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855786745484361882) (lf 1103464382010146836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8781695141208057757862) (lf 7010555464011580047382) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506557)) (node (node (lf 10625756967207516209168) (lf 8043735278220454035508) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973270597) (lf 1103512762401538096) (lf 5973270597) (lf 5973270597)) (node (lf 2023651) (lf 1071961172301299744) (lf 2023651) (lf 2023651)) (lf 98965375451188))) (node (node (node (lf 10000375941) (lf 1117019159478976523) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9150620994035402981440) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 7674611221371986198536) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162411) (lf 1044942878440718398) (lf 3162411) (lf 3162411))) (node (node (lf 2214731785) (lf 7527082322370501181480) (lf 2214731785) (lf 2214731785)) (node (lf 8855234388183685070992) (lf 9150593986731289870426) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332689952801) (lf 7969732107153134878732) (lf 53332689952801) (lf 53332689952801)) (lf 3473755)) (node (node (lf 102815008792731) (lf 8043645201829859950636) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592305) (lf 1103500666028621846) (lf 4362592305) (lf 4362592305)) (node (lf 16040681643) (lf 7969885235038023893014) (lf 16040681643) (lf 16040681643)) (lf 1116978478823964700)) (node (node (lf 55528357437477) (lf 9150566944242804670516) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256454401242972170) (lf 1103492972668338246) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16645021926) (lf 8191147092427720228900) (lf 16645021926) (lf 16645021926)) (lf 918839882200645643))) (node (node (node (lf 9731907717) (lf 8486276978811053899804) (lf 9731907717) (lf 9731907717)) (node (lf 792728653582860428) (lf 9150566957436944203852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12617996333166656897094) (lf 7674728314962298044424) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3473717) (lf 1044953873959813188) (lf 3473717) (lf 3473717))) (node (node (lf 1812127763) (lf 8043645199630836695080) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751396) (lf 1103464381204840456) (lf 134152566751396) (lf 134152566751396)) (node (lf 1892579) (lf 8191210129628363997196) (lf 1892579) (lf 1892579)) (lf 3408231)) (node (node (lf 18143888187405) (lf 8486484153190006341676) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 1103478676735262756) (lf 14161584323) (lf 14161584323)) (node (lf 7449927727) (lf 8191120065332397817882) (lf 7449927727) (lf 7449927727)) (lf 92365687947275)) (node (node (lf 1368103) (lf 7822338323837052616762) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 134705745477726) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 1044931881713664038) (lf 3195139) (lf 3195139)) (lf 954875280248963148)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 8855355995265201438784) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 8191029983444245594120) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 8191327237512327004198) (lf 3260687) (lf 3260687))) (node (node (lf 112710479126669) (lf 1008892084881113116) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 1008922871475208276) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (lf 3408201)) (node (node (lf 12147990677) (lf 1008898681950879784) (lf 12147990677) (lf 12147990677)) (node (lf 34638576050203) (lf 134699569905676) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407277777063) (lf 855766396733489174) (lf 131407277777063) (lf 131407277777063)) (lf 3408249)) (node (node (lf 10671579287) (lf 864790091213045812) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 1103496269324222506) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1085498367919587504) (lf 127554489204768) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 837768490630152203))) (node (node (node (lf 872488965) (lf 1117015861950873696) (lf 872488965) (lf 872488965)) (node (lf 1044931881915941000) (lf 981890278594658368) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131956429430928) (lf 7674584199774221926408) (lf 131956429430928) (lf 131956429430928)) (node (lf 3178785) (lf 7305793455477668479024) (lf 3178785) (lf 3178785))) (node (node (lf 1433745) (lf 9150620974244193681436) (lf 1433745) (lf 1433745)) (node (lf 106114751783081) (lf 1035951066443415638) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510338139) (lf 6493947545257412608012) (lf 6510338139) (lf 6510338139)) (lf 3424597)) (node (node (lf 14563860617) (lf 8855473075661373751336) (lf 14563860617) (lf 14563860617)) (node (lf 532543) (lf 1103489670777962516) (lf 532543) (lf 532543)) (node (lf 136905372803303) (lf 7305766419586253045782) (lf 136905372803303) (lf 136905372803303)) (lf 3408255)) (node (node (lf 2886000675) (lf 8855392017465150701620) (lf 2886000675) (lf 2886000675)) (node (lf 5973270537) (lf 909831586185822270) (lf 5973270537) (lf 5973270537)) (node (lf 1859763) (lf 972886377069330464) (lf 1859763) (lf 1859763)) (lf 1080962874132037643))) (node (node (node (lf 13221666949) (lf 6346436651858344083484) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 8265096220299510841420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308436063486509076) (lf 7969786148149640167432) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3391789) (lf 1044943977952362558) (lf 3391789) (lf 3391789))) (node (node (lf 5436088337) (lf 8264952085320225423400) (lf 5436088337) (lf 5436088337)) (node (lf 434227) (lf 9150666044325327929434) (lf 434227) (lf 434227)) (node (lf 1585320401457250336) (lf 7969741114352389636108) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375457)) (node (node (lf 120409073885339) (lf 9150503889449974857772) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187619047604256) (lf 1103492969715548186) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130857723052202) (lf 8191291199919214952470) (lf 130857723052202) (lf 130857723052202)) (lf 810740295393411083)) (node (node (lf 88253503491431971867082756) (lf 9150593965840568942644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504387) (lf 1103503967784779846) (lf 14698504387) (lf 14698504387)) (node (lf 1121531563521933528) (lf 1044939578160955428) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 105558888153099))) (node (node (node (lf 1138699) (lf 8264952078723155656732) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1080976068271964236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 7674737322161552801800) (lf 53332287348821) (lf 53332287348821)) (node (lf 3424567) (lf 8191291226307494019142) (lf 3424567) (lf 3424567))) (node (node (lf 14161191059) (lf 8855301938875533361192) (lf 14161191059) (lf 14161191059)) (node (lf 417831) (lf 1103473177297993736) (lf 417831) (lf 417831)) (node (lf 1859747) (lf 7674737324360576057356) (lf 1859747) (lf 1859747)) (lf 3285391)) (node (node (lf 86321998758028) (lf 8486511174787770613804) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1103492970386636836) (lf 15235342531) (lf 15235342531)) (node (lf 16040911023) (lf 1044931880908357658) (lf 16040911023) (lf 16040911023)) (lf 1116985074618007559)) (node (node (lf 96218610196643) (lf 8043735281518988918842) (lf 96218610196643) (lf 96218610196643)) (node (lf 130305886822541) (lf 5534653800828964536328) (lf 130305886822541) (lf 130305886822541)) (node (lf 3416479) (lf 7969849215037097885734) (lf 3416479) (lf 3416479)) (lf 1117004865827602443)))) (node (node (node (node (lf 1335429) (lf 136348502523990) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 8265096213702441074752) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965261) (lf 1044919785072312328) (lf 7583965261) (lf 7583965261)) (node (lf 3227925) (lf 7453340383171314171946) (lf 3227925) (lf 3227925))) (node (node (lf 112711552966797) (lf 1116978477548617756) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1035944469373681748) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 7305577262904345001996) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195211)) (node (node (lf 14295670933) (lf 1116985074618384424) (lf 14295670933) (lf 14295670933)) (node (lf 1414162721943142426) (lf 1103478675124649996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143526567) (lf 7010510428015306260502) (lf 131407143526567) (lf 131407143526567)) (lf 3506553)) (node (node (lf 14966579351) (lf 7822338320538517733428) (lf 14966579351) (lf 14966579351)) (node (lf 6912860231) (lf 1103486374122078256) (lf 6912860231) (lf 6912860231)) (node (lf 811091) (lf 972874282441244704) (lf 811091) (lf 811091)) (lf 918833289358835764))) (node (node (node (lf 1409392645) (lf 126450683117579) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 1008911876358930496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 6494001586253917896712) (lf 6107619411) (lf 6107619411)) (node (lf 3293473) (lf 7969885249331675054128) (lf 3293473) (lf 3293473))) (node (node (lf 1433735) (lf 7527046293573482151976) (lf 1433735) (lf 1433735)) (node (lf 132503030833321) (lf 131948912345174) (lf 132503030833321) (lf 132503030833321)) (node (lf 15034212570) (lf 7969687071156861091852) (lf 15034212570) (lf 15034212570)) (lf 3359063)) (node (node (lf 14496743572) (lf 7822230229749414133804) (lf 14496743572) (lf 14496743572)) (node (lf 106115691405471) (lf 134700240994326) (lf 106115691405471) (lf 106115691405471)) (node (lf 136355549880550) (lf 8191210135125922136086) (lf 136355549880550) (lf 136355549880550)) (lf 3539327)) (node (node (lf 11476983971) (lf 98962758090804) (lf 11476983971) (lf 11476983971)) (node (lf 5973352457) (lf 999903578733396030) (lf 5973352457) (lf 5973352457)) (node (lf 991349) (lf 999917870841004064) (lf 991349) (lf 991349)) (lf 864793392096739386))) (node (node (node (lf 319495) (lf 756690505076899868) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 981896874993303628) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109332) (lf 7231979435594699227144) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3522861) (lf 8191327250706466537534) (lf 3522861) (lf 3522861))) (node (node (lf 14026940557) (lf 9150395800859894513704) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 9150621011627589025888) (lf 12148170915) (lf 12148170915)) (node (lf 15101313240) (lf 7453250294686092181516) (lf 15101313240) (lf 15101313240)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 8486457131592242069548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953567408) (lf 134702925594656) (lf 12953567408) (lf 12953567408)) (node (lf 1941709) (lf 765696601867157530) (lf 1941709) (lf 1941709)) (lf 864783491727163403)) (node (node (lf 99517145063557) (lf 8855473082258443518004) (lf 99517145063557) (lf 99517145063557)) (node (lf 1495239061920104516) (lf 134705745313866) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905574121688) (lf 7969930278730879074340) (lf 136905574121688) (lf 136905574121688)) (lf 105559827677195))) (node (node (node (lf 614411) (lf 7084387479601361141788) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 9150666036628746534988) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 8781541966586139164680) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391803) (lf 8781623065464292442182) (lf 3391803) (lf 3391803))) (node (node (lf 12013756563) (lf 8265060171711282511912) (lf 12013756563) (lf 12013756563)) (node (lf 319511) (lf 1103486371437723656) (lf 319511) (lf 319511)) (node (lf 13134604253569890156580) (lf 7010456383720266088468) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3441009)) (node (node (lf 10537304204) (lf 1116987273641754668) (lf 10537304204) (lf 10537304204)) (node (lf 6778560579) (lf 134705745002532) (lf 6778560579) (lf 6778560579)) (node (lf 202317723713616) (lf 8191210137324945391642) (lf 202317723713616) (lf 202317723713616)) (lf 810742494416699403)) (node (node (lf 1035920284480454790) (lf 1116994970223034426) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062962225558880396) (lf 7305541231908302716936) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3211529) (lf 7305793449980110340134) (lf 3211529) (lf 3211529)) (lf 116557293060180)))) (node (node (node (node (lf 1597575) (lf 1117012562409111563) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 9150539929242110165056) (lf 97318121808009) (lf 97318121808009)) (node (lf 101553901350691461298487312) (lf 891787497707929608) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195163) (lf 1044939578563608618) (lf 3195163) (lf 3195163))) (node (node (lf 7527046286980775231620) (lf 1008892085149630492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9150621005030519259220) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 8191020978444014092300) (lf 120410684874907) (lf 120410684874907)) (lf 3457357)) (node (node (lf 117110136283269) (lf 9150566937645734903848) (lf 117110136283269) (lf 117110136283269)) (node (lf 104466155454634) (lf 936825696159399948) (lf 104466155454634) (lf 104466155454634)) (node (lf 131407143297191) (lf 7969741119849947774998) (lf 131407143297191) (lf 131407143297191)) (lf 3391869)) (node (node (lf 10625756950164884652048) (lf 8486421107193269551156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457193447558) (lf 1103496269726875696) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023669) (lf 891817184522125344) (lf 2023669) (lf 2023669)) (lf 981883680853491723))) (node (node (node (lf 9463472261) (lf 136348502524004) (lf 9463472261) (lf 9463472261)) (node (lf 12550758563) (lf 1035933474257403968) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 7674593206973476683784) (lf 14698569923) (lf 14698569923)) (node (lf 3227943) (lf 7305793463174249873470) (lf 3227943) (lf 3227943))) (node (node (lf 1140957193) (lf 8264916056523206393896) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607913) (lf 1117024657037197398) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967062686) (lf 891789696731185164) (lf 14967062686) (lf 14967062686)) (lf 3490135)) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 1103486372377247766) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355549880488) (lf 7674728322658879438870) (lf 136355549880488) (lf 136355549880488)) (lf 981870486713761799)) (node (node (lf 15235113123) (lf 8265123228703135580212) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061658411016) (lf 1103500669115629636) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2040053) (lf 7969741127546529169444) (lf 2040053) (lf 2040053)) (lf 1080966172666970123))) (node (node (node (lf 1368199) (lf 9150341751067296202780) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 8265123241897275113548) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 8191210127429340741640) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260721) (lf 1044943978355015748) (lf 3260721) (lf 3260721))) (node (node (lf 936845489248239752) (lf 9150422822457658785832) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1482805) (lf 1117024657037197412) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 7231979437793722482700) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 1286173) (lf 94564711579692) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 134704670638112) (lf 5033730115) (lf 5033730115)) (node (lf 15906480301) (lf 7969741122048971030554) (lf 15906480301) (lf 15906480301)) (lf 1008898684568207400)) (node (node (lf 774711505958748292) (lf 8265006138411358617658) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724082885) (lf 1103512764549021776) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449862207) (lf 7305703377987562766374) (lf 7449862207) (lf 7449862207)) (lf 1080969471201902603))) (node (node (node (lf 1663115) (lf 8265060165114212745244) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1035944469373567060) (lf 7449468967) (lf 7449468967)) (node (lf 8120901717) (lf 8191327221019652587528) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 8781623070961850581072) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 954855485751328808) (lf 46732801187861) (lf 46732801187861)) (node (lf 434217) (lf 1103496267042521096) (lf 434217) (lf 434217)) (node (lf 1612349146651181126) (lf 1044925283435839508) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3539313)) (node (node (lf 4228128799) (lf 7084387492795500675124) (lf 4228128799) (lf 4228128799)) (node (lf 6778560517) (lf 1103490771497566246) (lf 6778560517) (lf 6778560517)) (node (lf 132507192074449) (lf 8191327230915257237530) (lf 132507192074449) (lf 132507192074449)) (lf 954857688062918700)) (node (node (lf 26940786663461) (lf 9150593969139103825978) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 5682272789415183171592) (lf 6376005711) (lf 6376005711)) (node (lf 3178765) (lf 7674737338654227218470) (lf 3178765) (lf 3178765)) (lf 1080980467862077524))))))
set_option maxRecDepth 524288 in
private def p27563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec375469f8df61a7a348c6fb0d211b7e37d86de8bd31cb42f446e58e5a1b92366c6cd0de118e636686388ce71bbc33946358dde18d22ecc7290bb11c2639385d88e0f1c942ec459d8e121672380c7070b3917a6380859c801f17a40074ded818e014c6f64f6d80be3db2773c07d1dcd3b3e2df8ece9f3f036c217409f80f2027a04ec07901390bae2e182ea83e7017c0f941fb80be07ea0fbc05f03ed07d602f81f483f3017c0fc424180fa0902756c07d1d59115e2e0845682530174094409b80f2026a04cc0790131116e2e0845a88ab170422a44598b821162174c5c305d10bb62e182ec8ba316fc2e845d58b7e175274fc07b1d3d055e03d815682ab01ec0aa415b80f6056a1d0c0610741173e2e285ce9db3170c76c4f7986d60e7279ac0db1d8d3a5602f8e948c8f0a5405d42358c8e08d26f6cf7900c934c6276802c9a3b155c2ee46538df6194a34dc0c91e6919862af82688c931984324464b8d363472310c02b03c508de0398236874701841d14237828608dc32586209a3b37b417b8d308d370bcc17a8d1c8cff19fc34d4f9d80e2030c125803901093e6e014801507193e6606c806d80b601b2764c0431d913e5e015838e9f2b06cc0ef4f93815a12fa7c8c0d91f1f086402f8f8f1ed9183e25d84c10349029e30780a69f1f005c0364f8d81ba02ea2ffc5ff011121de19788769f1708940364f29844a162c29d460980a6029c02986090e3217d479480649edf017c7b7471b86c20f22342c6850d2f1c6c34b461b814e186c0934f89805e0222309c613014d3e1e12282a49f0b182405341e583ca07b2381c7210e0616727c1c053040600cc0324f818bf219727bfc34b05553cae0538f2b03493cbe19887b88bcf003c0538f2f0bcd3df60da826a8d1b19fc34645ff8bfe029a305c60b014d3dee06a82c29ef33d640ce4f77815a0b0a7bac5f90c053dce21b84ad09251be602f86f8846701d41194f718e5e19de39086768c971bbc32546a983220a4419f46078d5219fc3034f6f8a260e827a6c07901aa097c7a645ed8bda1aa27b6c28503e53dae19483548df30a1437c4f6989263d9e39786c38e421b0a388c7130e21184630880a69db71afc36b87348d5b1c8435646478c8e3b6c1524f65884216427b1c4b10bc93d860c883429ebf0b4c18b4f5d85a60c4a7adc2d306620c4a33ac3130be717cc33a472b8e5a1cac2f2487381a621ca78dc0ad01623c6a31fc70b0c7d3d6631985f98e1617e279ac057040e3cd27abc65905553d5639686748c031c6c30042a79e3e0a9a757c59d0bb23abc3804f538b6e3d227a8cea10db13c9e2ce8f270db13d3e76a84f48e471c8c2ec4f4d809202627a1c0571e853d2e1bd8ed69e9317947a3c5f30e5517fe30487190bfd3d16061824b054d21ce03c803f0131219e43388730396229a2f6c0a70bda184a306c60d014d1a1e38586869e8706bc0f64f41805e02fc78e4ec780863b1a79fc085054a3cf630086618e36196a30dc61b0e1618322f5c5eb0cc1186638c86189e77015401980c71e3b01940538f1d0be93ce637786209e6f0a341a14f2983fa07ca31dcf290c753cd601880649e670d341524f318e3218ea30fc71b0c3d3cbe38d860a9e5b06740538f2b9e3a18ba0acc07b02b13ca638c85f48c2b067408086310e361852793c72d0e01190e2f586429e4b033c0ce4f23850e0d0a0f2c643014e17ac30841dd83ba005c0f2415d80f603c40ae4f21854a3c7e05386591e3b1c643044f1b808e026278cc0ad015e0d0a78bc05f05221be60d981f28be317c437c4f158bc63a8e75185ca9e27011475e4f1181b20b1a787c07b02b90cf639785e286770cf405c833a9dc3120420d8ee09e1b06e40dd85b29e17121c2e94f098b821772783c4810b953c162e585b71e0717bc38746638e42198a2f9c5f30e3b1c742ec4f018e3e132a77fc39908cd3bf6266871f8da217be2f7871f0bb1173e2df85ce9df7043c77cc5bf05aa0ba277bc6ad0e421b42769c11102e119962ec8ed30cc93bd62e082d5022e0ba2779c1990979174e2df85d28e0b1c142ce46af8e261aba778c5bf0a5e17142e846c18e5a1b022e7c52f0b9d3bbe23386ab0d6f1cb435b4eed8e261992775c2c1056202ea774c5a10bb93b9e14682409dcb155c1e683f09dc717842bb872b0e5a1bca770c5cb09961c4438986d29dbf16ec238843308913b76027839085cf170c1734edb8e32196230ec3ab18e91426377861c873f0e7c28485110b653b6616a82e69daf16e427c8ed58bb21b74769c7130e450e76030839c9da30a2405d4ecf8b8a1752766c3fb083d133e25784ce8baf16fc2eb4ecb8a7e14ec2e285d29d93016c06c821f00d93b1e02d822300d93b1608281d300593b0e144857087a301fc1e84ec1815a12ea75cc07f06ca3ae275fc06106c60e7a75ec05b01b601b275dc05b073d3ae61ef83d09d6f157c75ac5a30bb93ace2488eb18bb21b04757c72d0e393ab60db82409d571c3c36dc7210db53aa61268ea78bb2194c37d87249d4b157c2ee4ea38e1a3a86396872a9d3f03e40ab4e9d9d3a2a4c2398ab09d3b11dc23e8a809d3710ec21e802c9d330b4c74bc32b06213a560db828b03f53a4e256843709213a4623a84151d113a3e23c848114453a36182830711ca11dc47445cb8b6e172a745c417083629aa744c3990771) (ReplayFast.packedGroup 6 0x1a16201836107361a141e450a781ce186a852cd9d02c635c20e7c2030356073a851c11305d9428602380d504b2027284fc191063a055284ec28304ae06d41204c53a13a314c1048de6a13b08141088c448e571cac386509b86fa3b5a84cc0511f7d425e84880bb00f60c923f4c37906fa1fa284ac5f10e29424e7ba8084a12301f414680baa11f155c2a6508d81c6039c643461b80aa186a324c2b90abe0244135423384e60a943248232a11715d41555089831e03c4094508783220c7481342cd81aa0272162c2cd015e0b12840d08106b1421675085e0a10712242eb50819f1a137283fc4b11dfd41f67b5905e9a3f0bd468f507b89c213d283cc43308de112a83bc4e10ac613d428090758dca1b6282fc43320bd41ce39784e10db613d2838c4b11ec61334837c6d50e69417e2378f6308961abc39850598912135a423c10f05d120de2d58829822e0ba2408c5ab05d11ff60758154872320dc1c886d50d7e1acc82c884708da417c414848710221ff282fd0590912211a408c811096210cc76f905f099520de41b906d8b721c2282fc46d074a119a800c28d06813ffe21c84548fdb15542ee478786d60e8a1c8c7ed07221e1a40ec4dd09ae0d647c683548fdb416442387438b7e3ff21c8c391106e16e43a187fd06fa1fb23a1c07100ea11542d8881d0d8e194c3a1900104a51a8e22a85a90ba50e4635183908fdb416c82f47ab8b76416c227474380e201d412981c105cd1a8e82c88470d3b16fc68e43918d3a1fb41c8837520b2211c2df807700e20f6c351862d0cae20dc7ff80fd00e601c403a816d04a61d0c0e587aa9dbb013c1c547ab823a1eaa1c8cedd0d390e1e1c38019072141ae1f18428a0d30a7c833c41b20cb1c1c2f8857ca0c7035c04e506187ce0d941c4469da0b2211c2df869d0bb9416e35987088d3b416c3fe807700e2155c3f6837907b61a74357905f9dbe204282ec69f07b1416e22b85a920b2174c42350599e0a11e44085057895e133282ac43908ad414e16a8324a0a31ab436d84f30b2e1122827c4b50931413621986ad0891412e21c8458a0930cb418a504785aa0baa822c09702ed410e16a82e8a0830afc2c7503f9d4e094a81ec5c30bb940ee11d8324a073112c35987170b9540de1e684a0a06b1ab425890338da2132a818c14f094540be2578494903b01cc03b843108722072816c6c520571abc2255029857e0d62813c28d067d409631685d8a0471c3c2e5411b8236116240ec4971039408608e82eaa03f044422b501d853e094233cc6530cf1406e07f816ca0330aec1ac501785760d5a80ac23b0a990c5e38e82d11eaa0c5a781cf030b95404e11d831ea0230b5418f500f85a20c5a806c07700e2401a805c11d05d940261598352a00f10641ec500580e601c4801c19b02d540060e587aa9fff1e1c7fec5590bb93d8621a84968d170a3418e8f60800f015c34586870c86183400381ec9ff701dc203869483b700540ed47018dd61c027e1c19d1f8602127fcc04b01353fde2e181e09feb139c2a54ff3807e026a7f8c18f01e2055274fc49b1d3d3fbe16182c90b0208aa7f6c0f705aa05527f4c0d9008a3fa27d1c34b02fe37b273cc1dd03be0b5c174415982aa056407c84a09cd7013c7d14d3189de34c2734ce6b07fe10247344e6b9cf20ff473545158a2a146c2d94feb86de0db42d94fe9844a01b233ac2d30ce9199633282e29fcf155c2a84fe5850e0d027f1c19506813f86009806c9fbf07f40364fdd86c63f6e28683a29fb303742c5842c8b1316242ee4fd78b1610ba7eac05d032a02ea7e9c55d04d93f4619b80ba9f9f0ba40f04f8d850e06647c64fcd8ae23f2e27385509f93156c2ee4fc781d204a27e2c03100c9191e0ca805d0c8d067e0cf80871f8718043184fc1808601b27dfc36707193ef601781631bd9185e01481288203021408086170c053eee2aa85509f730c341a14fb79eb2067a7dac2d106213ece1ea80869f63049c284800e8b0b16142ee4faf86c60e727d6c36307113eae015838a9f5316fc2ee4fa7852a15c27d2c1990c8d3e8e229838c9f4306540944f8b8d0217627c4c29506813e1676a84f69eff1afc2ce4f3f81a601b279dc0d707d602721b4c363071908d603a8245035a08d21b3c36906ce16ca132c2650bb93b167a385e08e5b00bc6f647298daa132a38dc0c30072092c38d472787ae1c9635087088e430eb4705460980be182211ac2730469188600c86208e3701c479f45ff80e217fa0f2c05703c90e7e030839e8e3305f479d471382263b12385c2771efd1c1603b871a8df701847c546f180c23e32377c0711f1118761db861c80cb014c03244f78b7213da044c0710111050e0398142810b01c404243c580ee0f121cdc059073507b602b81ec824f015409343c380ee0f0a1e3c077078d021e038808685c716f4171444f8b76113a226c5bb0899112e2dd844a879301dc1e444498b76112227cc5b909f113ce2dc84f289eb16e427a46e98e261c1236ec7130dd11aee38986ba8cdf1c4c33746d78e261b72327c7210c9d189e39086268ce31c2c33846178e16185a34ac7191f091a0e38c86948d031a0c340467d8d0619f2335c6830cd5195e34186568c5b1a0c31646d58dae1b52364c6d70d911afe36b86be8d671b5c35946a18dae1a82349c6d70d2518ae36b862a8dd7)) (q (ReplayFast.packedGroup 6 0x4f23f8c7b510861d1c3f880ff07022cba661d179198635728c9c0dd09b5457e1d691768c3b036416545098a1231f430e8c808a13457c2845191953e0e0453a4871805e21c28c7c4f9093744142bc40f981f2126a7f9c0d31fe546360da81dea31710e4251518983261ff2275c4eb00593a8e75185e0a1270c941a14871817e424c0324865818e0192430c49d097521462ab84ed0796152a427c84f10a221840e4886490a307140e38870909f213c42e81cb10a1461e0d981faa30b08ec1345183809602622f3c07301ce060c2f347f3a3061fd423b87f2a30711f423988089e5b13f4796517180ba45c41d483ad1a7d46061d28c7aa2ab10d4224471f835645521f2c01f00220f941c544d18e3e13428bfc49d02ad45f62e0848aa2f705f4066861a9f8703047e1517982ce058465b412788ca049a8bbce5f076639c2043c1670182021a60fcc1d18420e9460f517580c2016c63a8c6d074a31f28b9c07104ea030c309517180ba016c604916f874a30327dbcfb700c945b612580888bdb17b420f516b8ac613fa8b4c56322cf0cbc2f151659cbe0ed473a516387520ebc733516197960ecc5dd515f875e0eb473e515d835e07927a1c27b1e85456e12582a6a2b331d41d38c6ca2af15742ee515583fe44ba8a9c17d03491fa62e0838c8fcf1fa43f3837b0fed1a267db8f828d0f0eb46a745099ce20edc73a40058d121a1c284860d000a049a295c5870a7d149e29585a70a4d45461e6854aa29f157c04b83f8a14f060c853514d839613e28a5c4e11dfe13cc36d86b88fff007c008838d00c2017c02e87ff10762114409837d073234f417b8df698ff41e407e81328ecb31fc2438764a29313842794fd788663bfa3b2c7651fae45243b2806100be0eb41d98e831bed4526030805d003e004417b838d075a0ecc69e4fd79fae02d402d801f002212f41c68c6a9faf1d9405a806100b60e9425e8c729d07007c008838c98ff3f5c3b2806100b63a0c63f83ad1ce544ce21984489faf1d9474183ab1a91382e23d84711011379641381eb0ebd1d9602f805d00b63a0c3b28c0f05ee310a3b2c7650ba61d9474180ab0b8a175c6f28e0b0a6a10bc8994e0b8eba1da41cc8d489bcb02ac02f82090422382c7eb8de49d0702d425e4e03815610bc2ad842a8ecb452c8a480b500c2017c02d84bd1d0614d43b28e0b1886380c2c58de5042244fa3b2d149229602d425e8e830a6a13ec236914d21d6162c2438764a29b018402d8c7b1cde082489f4e8389f602dc055806100be10bc2b88e0b1cde13f4741514ba29202d424384bd0156017c02e801f002244cc217852f0ff620d41c6837d1bf60bdc6a0513380be017489951499be202d425e846d016e017c02e8d4922920d0469b914d0732452a8a6c32f0fb1452605a84bd1a9211b42e885c522920d528a5c0b5097a017c404880f09961b3c75085e109fa384a8a4c32922920e643948808a2931ca44134d4980c2017c02e8d4905ee380a394c5e50e521cd28a3c2570585451615d81dea287018402f91418732381289fc3990eb944f61cc8c5586fa37da3b2c01f00220e3402d87650ff620d43b4837d040a0824624476580b61d9427e83990eba08141048c548ecb44f43ae875b0eca10cc1be8eff07721a4435e513d80c2016c1028209189544ee88c90329eff3dfc77f513988663bfc26591378d6e1b3a89ac06100be016c00f80111bfe30fc1d4838d1bf144ce70582f71a9d43ae05590eaa263005c0f9512f84ea0792896c1ab1e5b09fc0f64f0d89ce154a366c17f06923cb224dc49b1e1d1a6678681f28ad30f142b486cd0d3144ae2478142a25302ac0548365009e00b2893c0f5025144962e18ea4a24708c41e08552a243017402d8134a23f017c0fa80230175447621d838aa2370dec279511988f6445e1be9050888b165c22284f6a22b1bd42be511382e605c4023809ca2231a84370510f81064436383869f07b9442e2429054a213012c04f4fcb80fe01f47e5510786a60a5c2bc51058dae1bda881ced520f544061be84f8a1ff11fc78250fd80f201ec0b750fb8d6e11a287ccd3b05e634926fac2f71be943de059807f00fa169c2e290daa1eb37e417b8d3e9a27344c17b8dbca1e7071c27c50f187023b5a877c4170aed43b603f807b09493ef60bd8fbc9be317142e84d379a6e0bdc6f850eb8afe10ba874c7090daa105426550e78912174a872c1cb05c5438e38e833121c33a842f150cf80fe01e401280130aae433a86fc38109e516762ce86b308914376359859c9e0f16dc2f7870f1e0d436e2a885530aaa15c286cc5610bc5435e2b5858ea1ab0df422450d3816602c41a18354a1a3050485dd0bb0bb1433e1c683f6a19b1b7c33350cb80f201f415d90c082eb03f40ba50c98bb218b40b650c7886a112a35ac66b0d6943160178064a1871c1c2f88576a183157413550bf8e0e1b7c27950bd838e41ea855cfcd0a9d3d4e2b081be99f712ac7a94cbd80f201ec658ccb1215633ec0b28cbc996332c46ac50bb8cfa3d6a85ccec906b142de21783f4a16b008400985c30b820482859c4af092542c66ba8da302c63392857c07900f605ca856c5f10e0d40ae815872299ef416c2244cb199ee059c65850ab82c2058c6494cc382ca330a854c28b036e07d219ec90506f623ca0dfc5ef067906f60de81bf0b65) (ReplayFast.packedGroup 6 0x49cc4e752eb860a0c044c552e985fa268a936d26d138d492e925870ea1c3438437950dda1ba1132973c437096a3da42f24f3f896a3cfc82752e5812a05da971cf6b0bc91ba616786e8a5c33bc44e152df9ed63d2296ec4ab1e9144ee23d913aa5b71a4c37052d986fa33da96bc4af24d52aa625784b115514b5639792d38b7217ba968c111090e115a967d1050af944ee20d913aa3ab106c88c91d4a59b07ac28052cba3be13e21ebc41707ad4b2617e88e8a58f0a4c34c52c58dfa132a961c6f70af1425684a857ca5830b54423522f8da21cbc91752bf853e0a7447352bd853a15e2955c3491e913ac675892aaa5771b0424952b988f640d681a8edea45f12c491746fd8daa1bf295bc2a111794ad61bc8cf6a0030c948008320a5670a7c2bc52b185120d4a957c6e50de54ab61bc8edea55710d424950b3886a42ca462c30511894aa616d831ea54f0bfc48552a58902285a951d2a3139e11ec4d852a3890211fc4d452a185fa0bfc47850b780f201fc05490b6a4f710cc67b51c3a4f611ec24091c29b7339f46dc84c71d094a76948831ea4f74a7423f927aa53f05c48448136a53b29ec23c8a94a5370e74293527b88e22aca8e1c475150540ce088848724f6115a7b9cf73095a40ca24ac4cb2386125294cc4b1095e26ca906d20d13294a5e14180d5058d4a568448132a5270c84191807d2521368603d807d064513266d08e53099236926d0c4c50986368272bcda31ca2131c72b529185b60b74016528f895a40cc749528d882a1204265528b822205da944c30124e54a1e1ce8528a50b12c423b8ea2a50714cc2e84175810205d2940c5331d9d49fe2b08578a4fb0e648b5527b8b523c2a842c71d0ac612c48425279827e413a93bc55b1f51496e0e5925aa3ff12bc8ff5275865e3d8a45fc1cb039222fa939c2fd147949c602380d5013149be25a84af156549b617e8a34a4d70cbc7a4526982221162933c4811d5613d2932c5c11f91498e25a8aaca4c316bc18f525b8e463bb436b82e324b613da92fc0fd02d92076242881ca4bb020c384862b20053b761b28edca46716dc919525b86ea03f422c525980a2013422c42298a6a0afc1145257886a49562198aaaa40b48142e5525383963b5a917c5e1245e132a928c38119ed435623d90d4a49f0df45b5524d886a33da925c38120a1492618388d0a48f167c2d08522a0470df423f9022a48b1c1c39186df1dda490e171859909e9486e90d86e0a48312c42f045e9859e17a291fc1eb1b81134620784d0a47b0afc1a951c98daa1afc35991c8a47712c47a451c9886612c48e4523985ea11a224fc49f0b6533de2dd8cf6a46f40a449652359dd60d62919c46d1e0548c61ed911109ed48be20785610b1948b6024809ea4334864391522b8b561742914c4330895489e29a85d0a44b020c1ed42c381ba0b0a878c1cb21e1488e1678664a4430b3c171521fa3d6487c4d851eb860247aa90fc2fd143d433686682e2a43b13cc755ceab0b95486e359844ea047414481148c5860e231290cc6d72235485e1948352a42b10cc815521395aa11bc55c5211870244ca77ec4b11df9483e7288e4b074a390a906c30311ad482e239888ea41312bc7a45207863e06440ab51b780ba46da902c70f0d863a4a901c5c50a59480625a8f48a3ff12c4552411b870a046a8fec48708a947ee2db85b913a9469e8d382fd23f30c043f151f7905612c440951f58b6e16f43d850338d8640ca8f9c01903c147c6159826e8893113c22482e1088947be2198a20a3db0c144c851eb860a261a8f4c305131d479e182898ca3cb12d44da51e3840214028f0c44d23bf1acc37051dd8ac63c528edc13f06414766359844ca3af138485f51d58dea15da8e9c5630bc147461598358a39f171429151cd85fa0bfc47751cb895e12c453c51c98892119c1d284caa38f12d455751c580a20e3279fc6c90e6a3cfa8e1c6c10d9d0c5e2de83169abb357409d4f8b9f160d3a8e0c0ff20f146fe1be8edea37b0e7429651bb9d4246c28dcc2fd148546de02d8132a36b22c407f8aa0a36716dc2dd89b0a363158c2f151af884213620b4c19b02d146b60758120a357264c18289daa3532d8c5f384c717b946167b885e296c3461426184c916c143262dd80ff2191469e3c883050f6146165af84c717c13ede0638fb68ad3101c2b4517f832e04a2845c0d121153cce0668f32a2bf103c8af51738ab246128b6c03922d9459602b9172a2c7458c8b2512b830e44aa0e7c033039d3ece0628fb2a09f10dc827470b819a1c2a382c4030e0921860c98860a0bb064c8bf4087806e021a79fc32f0bc91bee06c86fa8ddf02fc37740f9832603e2756c03f1e7d3a7e0c98e9e8fd70a2c756479580a20e2a3c4c55520ba20f41ec879500e201dc03a85590fd61e228d2c14f0949403e0398075201d468e14780baa0bb41741ec47d7a33e1f5a82ec7950b7a01dc038870720ba105c3ca500da01a1a7c8d0c5bd0e0d467e0e582528fd7072c129919f0ca9094675382508f2b1e542ab87ea8f2b1e542ac85570ef941b62be903f852e0d623cac5bd00e201d40e5903e87b30f642ab879487b315543d787a500ee01c420b83d90d4241b28cfc6a106f60f6a8cec4e12235466e2998df0a3330a140fc5197836607da8cac5af0a5145e616a83208df3084c37c4d5d9f8e))) (q (q (ReplayFast.packedGroup 6 0x1f341f287b1102e174409c879b0b7a3ea41ac8587052e419c40947b1900e02d425e8139236e1ec43b280fd08da016c6a48d251002114c4178729075a0e946354d25905e417a621cc4302713486180879a9a2f04e43f1876509621f3263fc3c10a951ec6258813887cb1ec418083e498ef10cc23347b182721e6c25880b5097a0f9423b882f0e550f9609c83e50f621e6c621c4b10ec91c8617a8dea87cb04e41f28c430e4202d425e8801102e4e1402f805d18fe383c6a98c7705f2179263fc3e51886122a63bc05d00b61cbc3568c7e9887201c2e6859f00c217747018e8322ea45dc8af83a91cc9201e05a805b1ab91a1e030805f00ba34ec68b84fd1a5d0f962d48139016a12f46908e030d0e1c8425884af100e12841f291fc8e4312c440b4687816a12f409c805f00b61d9440b8c770d0e0bdc3908c428d0f017402d8687181d348605a84bd02723ea440b84b10b7a20bc7a44c778962352262ac677062120be02f805d104f0bd41798d20901303fc227413982722022411c4ab0e551d7e2b08f148a1741d428141398a1620bc09c875e8feb08ac15981e2827304e4285805d00b61e860998117091504e6285882f00ba016c09c80fd0f4231dc3fa47a180ba016c09c850b105e045c3afc3010f41142e285875f1011142e285806100be017468d88271a451d7e285876500c2017c23284611c02121c3fa806100be007c0088823071a3152285c2f71c0e142c3af8de500be016c11680b7016a02ac02e82f31a4a10bc15f83411a7134966f2806100b6007c00885091a4a45c2703cde500c201746a54de58a161d7c055806100ba016c00f80110a6a209c2178d4518160ecc1db8d3d1a8e3496243838c904f142c3af8533104e0e64404450b860e20bc0fe806100be0bfc3d088090a1616ac2e28829104e37943fa83992286382c2e68e008a170c1c41788090a1607f4030805f003e00442e88f0b0a5e1fd41c688271bca44f44114c778fe620ae21990388a1734942858df118ed142e4158d250a16208c030805f00ba016c00f8011060e20bc3b28f0b21d60e3440487f506fa4c7c17b84651bed349641580b70ae1304e14b8352905720ac6098c77860e20ba609c06100be304c273920298271d94030805f00ba209c2b18c131a4a4e1c7034c138eca018402e805b0412304c63b938788ca202280ac55920294e163f9880108de20ba845c279211539a62558e68a6c315549b0516d818645b28fdc5bd23f53fbe1448fee8d13031c344400580aa00129c1c6410bf64e06032800303d90ab615c82ad01754dfe08b937c8713013c1c4537d890a115a1a7c29f069d4dee0ea8ed8a6f3121426b472b8e56172a9bbc4af0bc94dd603c807f07ed4dce03d807f094d4dae8b18c80a52b16a42d580fa81a7034c04e5289a6d6287a542ca851c520d346d151e7a512479a787d29502dd147628e85b2958f10d4226443d887210f47874aaba4de2aac5635371805a052c949536f882a4db62588f00a6d711c451553698ada4d6c2c8532388fe4c8a9b3c481119d4d96088910aa6c7103c1df53618ad615329a9c7eb26bd385603d807d0649370e03f935299b7043c0bb4cd983320c82663ccc71c2a336c1248dc4998f331c122824b19b1331e66382471b854d7e7bc8526a6bb12f4252535b85060a242a65359850609029abc0ad08553dde05c8f769f6700ec7d9535583223c3a0edc02703b54d4e1b2802ca60b0aec1374e69880a39a28d9c5b105d1429e2de91b29c6b10848314e3188ca429a626cc4d1c620ea471a5255a60a495454653518292128a9a7c90b08f6249a9a6c927082a23f28e5c32f23954d2e1428524a6934d044235347a2fe04ca9a2ce291b9a091470d53438aa215b41204109821200b29a0c2d705b200b279dc04b1e754cfe4b8847b12b54cf60cb813aa677312c2328c04a6730cbc19888d8a3970cc44f24aab89622aaa53dd1cb14f50c5619685e51ee20c5299bc42b0b214cd60a48170a54b11ec23a89a49dff10dc25a8efea30b025c1fa4e2b821e0bb26ccc32d230a0c526cbd2a305fa28f66cb8a1f08f628f26cbc47f25492a161a383491b2d29ee53d84b5150927be4f78347069a36924f7ce2b069236624f6c33113b919be4f684b513dd03be337873081db03b407785b2a667242c2388916a66303ac0b9532f865a46c2996c41720c94a8620a92a0a41b231490652a186f211ec730520da5424832462c30111894cae5548ea29fa30cd47e85329811a0ae4135532786fa494a992c42109b94c8e23c8a1287c30f842ee5321a11204d298fcd3f18120eb469e531da11205c298dc14f094d4c6605780ad06814c5e4bd81cb13b14c560e581c911854c4e29f8522a12f16ac2e94427884e425a988d2f305cd47be21a91eea61f16ac873530d92fa072c4ed52bb85fa269281fd2bb0e393da681f85788d7b1bac35e45e1896a10dc7b485e0a5b310cc96c530b865e3d1e7a391b0a6130df4879530786f643ca982c435086e2a0a981c42301754c0618089c0a3d30c048f4524ba496172a92dc5b924b513ae27484eaa3b70ca48ed8492a5ff11e44da52fd8706116297dc02b03bd4be676d8468a5ef166c2494f038b723c0a4a8c47708fa254287dd0fb0e194bd617e894aa5e707440eb802ca5e30c1447352ef860a238a976c14f02e14ba69748a10a4e7) (ReplayFast.packedGroup 6 0x1bbe7ba86eea7a30ca441153cf8a5a14da9d9c3ad07664ecc5e853cd875a2f429e5c30711954f2617e8a2aa2fb16fc8be53c796724f1617b8b6496f70c144c44b3f87522efa59dcb3b16f60bdc59f53c38b0214fa9d8c3ad17992cee17a82f316754a9e2df85c10b864ec495389b0a7630c042e085c3274f0c1c4645111819603245cf4cfd9f020aaa4b6c481120524ee2df85c32419111e23680fd088e04f2427c8cf1392071c49d41c5917e25b40e2892087bb0f7488884f8888f03f4223846d026e16fc2e093b119fa470a223d3a708da03f42238ead02ee4f1426e8f1316b22f0c223846d01fa16fc2ed85c31d5a4f0c29f8177278a1374789858b16d6213c58d53c58b7e17042e192a301fe11ec23f88a4909f059c137884ea787170c02181e1036a07742ed8ead1d9209aa9e0c58b0a7d4eee1f193b781ae10b2793cf2709e54ece5e1805127314e9e9d3846d01fa16fc2e085c327660d6409b8ec9044a33f49dd8b76a76b2db41d68b70a74f4ed49d385c1070e11b407e85bf23864e8c26e83eb02ed4ed69da93b717854ed69d9806b1d8e4ed49db8b6aa77f09fc13a8ba6a77b06ac13a81eca7770b8495153b9875e2eea9dbc44727614ed617085bf0b864e9c4de53b388da03f409e53b18b7e17049d38a82a75f0fac1c34ff987d63fe29d6c0ff13454eae2df85c313aa03fc45553a98b7e170c8dcd1b913a94e8e2df85c327454e9e23f85c10b8647aa9d2c19909ad4e8e4de85bf0b822a0c07f8896a743229407f8a948fe71fcc40b539f8b7e17048e1539d8b8616fc2e092a3267e072c909d21315354e6e0228368a73317041b453979d5a04f278fc0d11e3d4e562ac939389ce15329c8c23b047e077a15ac2b504dd4e3e0f981b905cd3b562dc8ed4a313129c8c484a09f57005c7d5538d85ae0b9a9c5c20f04224b3e96784f8a34b0f348d24cd9832633629c4c05300aa01646055387830605ec60041a3898e068a38dc34b04ee1c6a883d105041a441a97cd2f90bc94d862198f63096211bc97c52b1890a116a069c03f01a548ae02784549ddf44cc2198eee86230cc41698310893f127c192521d89ce4d82771c5631dc5485e21083f0a3fb15ac7fa49e38662278a6f3c29103e537266e482010416379a6e4cdc9040a37028a6c5350bad33f68a6835899f3327467c816319f9463e64a83a7192d453626e80db09ae065c02e914d0042005405d82af00d945de49688d70396230a8bac1c5038e27528a6d17f09ad44160199104872f01641cb8694a28700941c541bd837a09020acc191063a056289ec50f03e9441e7c082a49eb33d640324d0d82fe3432882c20d00c943ae2ee83e90b1241ce06e842ca0cf02b42165039890a13727b4c0151ed13e5e0c98154995b01d40398cac9e3f09e478f908a846706b41228232846b32446458235191d3da6014838a9e4303641ac4e5789f606ac0f6472185ee1c82707c30305fe2632264c4c91cad37ae0db828b03e526161e684a691470a4c0fc48a1860a0c044c2489f8526461a43fc0511f2e078a43dc05103c521e691582e690df4d04016810505d1218e219847320711c0619486f5220d1bce20b837b0a0f15dc88284f283cf141c450885b10f6079c6f5889f09c2155445185630de61c042ac85570db6218c43f84f303960e0443788850e23045c176450790b621ec814885b10f6079c6f5919b0aae21fc2ac8863114a228c44f837b082e1c442be829706a60ca428385cb243a1c3c2cc86db0cee453427c886f048a3b6418888788a0f466c28388a48e231bdc3888e0e9e2b16ac1734deb90f6070444f8deb114a40a478a88a29bd7141c44f81c10b961c3c36d855709f20dec43f46f38aaa228c1decdeb0dda3c820f3c87b03ce1bcc437885b077a0d62755c37d08fe1d0675584f8877b0ef444f81c10e8204e414b8221057e084c4518f211142149c2738ff50a9a0dac84e92f3020a410a790c563093641ea78ad19b1142223e83b82f31bd50ef62b0889f03aa075c0e083bd1142466c45290291146223c2f1832925623c54056842f0132304c8c7837506f60fe443f4f158e8204e41a982bd01750ef61de902911451c0637a8f688de7079c379885a89ff1c0427f4e0f8a0e172a705c4e71c0f3fd47bc852c911f1cbc39887330db61c442f884f90b960ec42bb46f390f60c0445290291146466c45081c10ac6227c1dec35920f60a5c24d41e790f6216c1de902911461bcc14b82b3055e079c45285b7060221bc1738ed905ae09042f786f50af215842a646f386b221ea1dec87b10b6079c45285af05ce0ef2375c6eb0e651bb61948c128a0f11e444743bd860221ba0f3c89f23362284270850711460afc29a859503ce175c117840f0dda11b40318693111e0e641de4507a336228427085630a0e0a5c2bc86f70de61b74750850105e646c2283d19b1142141c39992172361141e2b184e10dbe1bac114c5f109e645ac1d2857683cf466c45082bf0a6a08a42c781e70ac2141c1cc888e9c070f3c2504deba0e646c26f2c0d107fe3c826a9ca4705fa27626a4c3210b4a34723a5c07d00f2099c3a54d3b836607ca692c07d051602ea690c0db09a610aa417c2b703c514160f585048f631ab434745878f62161c40380b5097a04e4258882f08da12c439547b19a42161a3cdc4e72029161e3d8879b05fa)) (q (ReplayFast.packedGroup 6 0x328c13c840b1e6a322c2b980db00b2016c0938641191a34946478075048a0a9a320c58b192215fc65182791e6a322c06d86409e6732846908c971e6632447f493f89e673cd464580db1a42325c89e8f571e2607f410e8c8d0c82328ca0094268c8332241a681ab019a016c0938f2d0c8218fc31a865d1e660aac647942121221304649817f03493d5e8c78d21824e0e74014836306d6328437d8d21025204da37dc0190df632441b58c9900ee0d8c64a8c9b07f6506489e8c89019a0e84a09850d0a26328c646857500ae1a541a682051ead34862698d211f3e156c1fb5131819e322284fc4fb0ae110162048405192d049e093909f1909049e0938c8d032a509a84fc127283510162068405194632641b58fda8cbf160c2174127a26205e40938c9104322fb432f944100a651146498c9f0bf617e431a8c89018e0d240d294391eea13046428c9b031e321c039908d0b06328ca1b840d0c194236056842e824f049c7c3c0cd1911197e898819528763212093c1270c330d346444127a89218640bc8f870cba197c2fc8635288a2fb464481a5024e423464b4127824e324c9f6909f193d4fb60cb942aa13f32242628c9d05ea5042846d131211a147c651943b213d423605c93ec9f0f0a5c8989433288e423464b943f191608bc2898e95191e09cc7c3508da88e512430c91312866049c6498277054a50fc14b9131191608bc12282f5191e321474a81970a1e50a464f412782f206540c88199190a42340938c9ea89317d4a22944717d93cce13982451e65511ea049130a88b44c4650821b042e3244645944381924412a1fc217194150f610d8ca0a26350f4a1f80ad017244c2a1ec195032e324c64f943d285150ce0fe80b903e6005c056806d2865427e6428195032e427aa19cbed017207cc0d99432a883065ca1fd439190950f605c941f03f150eea049439824604caa1bc28119260654099543580da2fb2a19c20f19153dd60658f74a863328410d8c90a85f08041058c8d1f223242a16cfe922b950ae17a8c84a853177c6514ebb9d760064036542785e6324aa12c2f319195016a028c8ca25f01d40d7871f225e322c0fe82071f822fb2a11cc8d05f2324aa10c5730aea10bc64d41ed875632720d6c1ad04f6080c0f653eda7da07eaa0fc50f194150760cc8547094e12faa0dc2f7191950661d88c9ca7f707f406d8fc127f5505e28983a2a82b016c06c80baa7fb05fc13b8694855301641fd8077019e0e941d58c95193a01147f48c91227a504c34a862f0cb2503c20d834d05560aa4102820b048632349fe8c8aa82705f4a08c12f19095036a068c9ea27b09c4139827504f2323c6468ca3036e087489e540f869a0692a06c46508be32140978c9c8d0b1194342540b8a263282a04c21d19414fe61d38c94a26344c4036515d874a325284fd3f91925067603a915c80074e0c31a82f7033a32140af82f31926000c03a8073191e321c078909e80071a540f285f500062192a03c1ff040e32846458bed280a3cd464d5405875a2fb41d59403993a04bc9ff54018332016c06d9091052a3e9403f8ca10afe3f342ab842ca7ff0bdc64253fd842a3e521cbc073027e065402e93fd17da04bc64e8c8907560e9c0bd8c9b192a328406d8f351e263fa48488c8b03fa08746488c8f048a323413a80cd1e663d0c1cb8658a7fb06541d783a9075a327464a8c9b09a645fc25c8015005203d41c583df094d4fee1008c8aa7f3177c64f53f78bbe324a9fac4fd06ba102c1cd408d811a05da634d3f518d20eb473053f5874a0ea463c53f3865e0cc44f049e3865e278a4a0c32f066225028c3d18703f14fc6579834b15ed461e8c3822ea7df287c43e80ff132943ee87d85caa7db00ac1d153eb80320e8a9d8d3b117b54fa60238120a0c3012c2e09060a75f17049d753e7809e04829f2c4c109154f8e022806c92770adc15d893aa7c3012c9cc4dc186ca0e3269bcdc1041e3112413c8271a6d40b61928191063d124621a902d09214f7e198872882ab03dc0aa53dd875a0e9463653db9caa0bd46a853d1891212da860c0171fa700ac1c64079821e43f2011c0790046430267cc4332569330e03f807d1f7520be6618cf880f301e403e8fd28047004c011882f03c14d76058807f00f64d727e5c5591f954f2e82990d29e1b01fc03e8f0ca78b16ac2d78522a18301e403e90c0892710dc24951958b5646529d4c5d70262204640885d09fc302a47f050db816601fc03e90daa0a701f403d9052a747075471553918aba3ea27cbc4a71f2e12828b9c23b22e609b47acc0d50135111e76c9043009a4e4210fc4470602087a59ccf59034d087e22382e12752087c1ac85bf0b82287c84d8a42843f03f49e58b39043e04cc98e93a29673111c17093cb01fa2ce40b893a2967342240998b3904324f129e5c4470b7e0bfc48b53a9888e0d1417085bf0b82170c90f909b27513a9e7538254888f16fc2e18447137946a61d68b5a888f111c8d485c306b226249e985c10b7e4f441a693cb16bd4f462e085c306b226249e985bf17424f2e245882309b146a618293d127b613642e189b5235208949e553dba7a2136407e93d98b7e1704245813ca7af16842cf85bf0a7e14dc10d852ca79b2c149e68bdca7ab04bc5f153d1888e170c4c493d106a94f4e1a4834716a93dd626381810349) (ReplayFast.packedGroup 6 0x44c464480a7190a05f402a834d1a42327c26380fb0c6e18bc2f58695211601d41028c8f1bd63232004cfe1014e321406c80e119463b240368c8b003204dc0048c97282e506a004c00319360e4c00d942f0011038609380e08007000c7ab8c908007029c6428003030e079610e941a830f036c0a1c06d01eb00641ce4003a27a3e1c0018ca3014e32146448641193e10340be8c9701ea119400b8045000a32549fa835d191a0e6c10e84fb03ed03ee7c3940e81eb000c6518f351916036c03681fd043a0022070c2892829006e64482a919320e4ca168c9122ba016c00380451b8606cc7998c97280a328464482a9193201fc2ba827900b60ff402c9131024e502400d85eb025e32140be834d0c221db491a8756814b501464b401b99120d34845400380363284001857f014a323417b8c85014f001c0938128814b02bc0534003992215fc093800301ea448405d807d191e029464680a78a1e15c2052c205193a03d42bf80a70c320292053d09f1e85029610282751f0e18fc32e82a5048a322c79a8bed076a0ebc64a8fdd192d000e2bf842f085a324409384d3193e32242028181069a0384646800309f603ec05380a5017503ee02e93fe81c332447c3812700be0a4c287911f1a4a085c0fe823480070d347c3812700ae09d4102912f0006323c5f6807d051e016c05d401b99422c2400d8f570a1a2fb464b83a921d63252052d0cf090614da00dcca10afe3b0a006c0dd1da1001e0938021003600a40038c850286325c07d8c87001a102c204840307fa328c64f8c99193612741e8886126060a4c14a9422801b001c642941b001a327c070828b191e01d4052828519223e1c0038c8500aa0a4464981890c2619fc0c386950c5e049c644834b0312183a0c3c0fb190e050c64b848d093a1c1464c40e181c22fb4013940903e503860a18c97075a003464f862301f6321c0a18c97000e321402a80a50052006c0108027024e326c64480bb02fa036c5f680e108c6327426984b9091a127464c807706c2182c3048697006a00cc1e18c9519160f4c3ca40e1801a327c07d8c870286325c0038c85014a038430d80770752326464a849d1d7100360138187191a003414881f303ca3e1ca1841e581f6321c006868b191e01d40038c850316050c64b8465014a038430d41af881238c207dc007190a506c07d8291001903ee07d802703f503ee013800d052207cc0d78c91027e00341488623000e32140c180730286325c02a80a5283e328c07d94090816085c5f68695191617d488241af804e50f47b6400d801a324a07dd295278a148c2d680fa830f001c9ff4143800e3214a0d940b00520e8a006d42b000f001c0068ca301eb0a4c64680a7852a509a006c007001a32441428c8d050e509a006c00d191a03d45f6821101e2321c003829119260a2c647830f014e0d1c7c382330a39029e0788c87000e0034646829119260a2c647830f01ea2fb40798211064e0a5c1a380a681eb03c46438007001a32341488c930516323c18780f3064e02bc00a8fdf192632241a58f87052e08cc6458215014f0d4446c400d800e02bc00a800d03fa081ca1a400d8052148402b8f87014e001c0788c8700e603d407980a5005218443219427051a323c0d78f2d001a325a053c0f10a2e321a006cb09073e3282003c0290c8a061c6518ee70042006c09380bb017a1834649827f191a015c0788c8700e6029407084fd081632240bd80a7072e001c0f28f39193e00341cd84b51f72050a0c3c1870ae215cc09380f101e618346498f8f19323b9c010801b017602f464380a501c2424c1a18341061a0d147758c910556196c30f912b0791061e584812701e203cc07a860d19263e3c64c8515030e325a7c7c5472125061e010801b024e02ec05e860d192609fc64680f1190e02940708403030e327c28b839780ae01cc3088643072d061e02b8073030e029c79c8343061a44aa773c0f501e600a45848ca11dce0e7c64b4ee78042049c13f8c8d280e3244a0a820917d91a3624684be8c47006c0108127017a02ea306c27f28491486205864484ff03d40798027161207ec13f8c970a33146429085b284ff009c0f9827f28122fb213fc0210036049c05d80bd161203d4079802703f609fc651840b00b207cc0fe80f1190e01cc05285171e3a00cc28ecca1042e322a28bc17b1911029613885171946009c052941f03f5145e13c8c91014a09c4013943d03e509fe28b851c814b323413d8c8f04fa324c306831d04fe328c09380a50793327ca0e8441097d0296646827b191e09fc6518547193209f4649860d063a321c18680a501c200a4247912b0c4619fc1e483610c8b0e7464b460d991a09d46488127004209c413e8c93003602ec13d8c8f004e3b9c15c9026801332340d58c971e5a191431f86430d1a0024a068c8d0c82326ca0183ab192d0026205827f09fa015c64493f50736325400480450c1a327c3208c9b22620eac30894131939183664481810c1a02f4066806d192208946504f5781ba08943208c9f024e016c7f08ed119463fa464a8f3519163d5c64681ab1f1e325c378828727ed3e3e3208c9f27f60e9c7968c9d0c8a04bc3468c8508ca4fd27abc0dd1f1d3cce1058c8a8c83348464b8c8901b63ccc64e941309a610bc6508f350b16322c648820b1912162c64880cd0afe)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2d585b10a524b1c9e24e67822e399c1764f1f842e4f3a0dec54b0aa20a3c0de4e6786b23b2409e495d92ba31d68af93dd18e9257663e8e65075239c24a8c171109f05dc320d0890c8111ce4a8895d08e625520e2c1c5109d26fe4d583791339202694c91e5137d08562008f1e8087010c0d9821521151ad67338e75074a39f220fc80901fe1ad2044c089083d43669919288996701c403b8cb280371a5c00d433f82824b9a058c0b120a60cfa86bce6d0aea38da150c29b054225f2303c5b90b762a6a044c6070111335e03a807100ee335a0d7c073035d28ae86b8a2b060e239286bc3050606245a862c4371429427e220843f0059425e84b892d0606290a84bc307060a23aa849d09306060c1c43e509390be0c144294101806e040274ec47308fa243a077c0ef05f5343649988c3053e23c2685c20f10c930561bd83d697ff3a7456c8abf08de2a8211ccad309622ada0c4d387182a05f45ff41858ab213bc11c854c830706140c1817d031235620c2cd0b02f606146874d0b9a1a342a813c4d308513aee0ea82ec83eb0874a0b851300563aec05781f49b7301f48d1415583220c6c0aa4a6d8192014c13c840b1e392946528837d14d936d68138db5098636e2845c06d015e07ca840c2f71a7141766a882f71c19409e2628db8a03f040c0b74ff9a0860cea7fac4ed079e154a7f0c0431cf135566aa82f71c21150e2d68543094d0406072816502013f7e01888649fb703742174cd580ea01c466a4169a04a05a27e9c3812436437a7dfc3f523060fc27dcc4711dbe1ec41dc46cf8d9e132a7dbc3cd00153e3e23a8437095a3dfa7a2c53121ad3cf68b68f3d1e893e1e0099142997b32f43a34f5d84624e52090c029003204827abc05106d121de19888769e8302fc8624f3986563d72799c5bb0b7a261a796c8a125d11ad635a82e295bf274c1808ade9e0303cc7d040f781ee056a233c43708cd3bbe1988f629dd70cc42f24ee78836443a233c4b508cd3b46083811500593ac623891c88c2714d4309465f81ba197a753c259252d1476142851c814b03740524e918ab6485a72dc55d260938c62aa91fc995b01c4656415d831e0572692c0d71ff116762dd859c8fe3170c3f84d218aaa4d0a67ec5c52379179e02a85e68dd316f43744ca38aaa4da2637c5b70b7a271a1f3d2eb24d90e2e025836507ce0e2a634c0c322b50a2e1458c69075e0eac1d38c6685170a2c65183b5076231ba651ce5b076e318a145c28b1cb9328624184d4993f0a440fc4c9da5b63a4264dc4b10e5132661cc84e103d6140a64bc2bd06b132561be8eee99270e642588eee992312c4647c3311e9132362b1868a8a0b0e642824c8b8b7640aa644c48308ad294e52991be990f137c2794c85a24e3f1c22b4c35a1020d525f6c485203d2c260a0903e954f16e4270921894a7477c27948f98b8a174a46cc47f24950a2e1458e6c9147198c74a831e90c301447e981e28f470e1c1c6804b07e91e568d582fd060229223b6c07100a63d02382c0831d4d0e5e14e83968df713848e986eb8dd645aa361c5510a960a3c2b8468ba1c215da0f2c56303c919de16882e28cc70a440fd465ba12e0b9a322d1bb0db1190e27090de8c83034c099463983961b6c3319242889311ec1be84488c6f137c86c854c8c5f07b42d689848c470df43d5461f9a623eea30dc37d06f6294a30cc17d1bd9184e15b858e8c2311d42568f008c1f143c45143138e5e19dc36192f70625006e203801a8a43148419e88f8807700bc01c803b185518367f5839c8c1705f47db433d86f20cf2304c04f1f7d14861be833c8a3b08640fa4517819221941a68cfc8a0f08347d144b982e6011c0b8449d9cfa399c1d98c808937157478440eb81d6055a04dc0470135118e8f39272881334dc1048201186910162ab91508793167c752439f805609041478850873713bc0f643978ac6126c85e426d8ab208ec136435f8ada02ea1a5c485022e04f2193c55f04dd0c3e55384b115850aa65548ac4851731a41d98c7084f715742af842c83cb1384283419d84f606720c3d089064102562d48301046a26d404a846d08e6407c4d44095860208d42e289c906020c144c68307119e40a44e689b50b4e16ac2d485cb0e1e1c5433b86ad0d861a4404a80fd022220ac4d44095936a02544cd8187242226a20c3c45902e20dd484484170266018c1df4095936a1e8c09c817702e2025409f90891eb604dc4c0814f0aae052c24589bf03ca08fc0c3427fa63a04ca11ac5ab108d08ce2ac823b0aa107b61e68fe683cb00b474d92fc830f154419283c124f1049e2dd8eb081f7157c8c240e182ce1c6a053c19102dd029614485830591006e1af83c48017155c7fa4003814e321400194388013147c1d040078506451a002c6390bf9000e65080a7190a0794001801b1946001464b86fb1fb500160018c9b19120aa464c80a7190a001c0028465193e00240398c8702ee4172004c009192244f40538c8500aa32240be8003193644c41fe86950c5e00142328c9f024e503c26084bc800b32240538c850006326c8988009192244f41fe817d000a02948bd83a5001632541cd93e309f602bc0fc941a814b000c64d8c890036328c1548c9900ea151c647401b8006326c0708c9703da325c0018c9b00360292070c003193610040048c91227a) (ReplayFast.packedGroup 6 0x323ffc01125390ab600882ac8ff700449a447f7802221ba3fac01126e11fce0088dc28fcf00447e847e380224d023eec0112605109e00884268fb3004491a47cd80224bca3e4c01125211f0600892928f6f004484847a9802220723ccc0111f491e2e0088f8c8e27004438940bb802202ea016c01100591dfe0088e9a8ee3004426c800d06b11d9683384d88ebf137c202475d8be241b23adc10f02e11d662af8fa88e43122426e46398b863f222c3c011130a054c81b83cd0aaa0c7430f854f1f4a1094297c08b07e914ae11d926104650f9604f9109008e11621a5d35b034f0354164415982b20c744c241598aae0f340f6854f09ce3e9a084d037234a16b408441398022053c9769031023244f2084c3cd03da056425240b78022427c701802c816b004469840ab820a0186008931080bf052c80f405b8706115200fc01102320422008c01f07ca004200fc01f016e1edc1ac401f80220f942c3801107ca007c243805b0ed204e40558813085e106c89a82f71d061c8202ec3a91bf1016e00883e51886004200fc01107ca1d9409c84b1016e004447c880f07ca1d940e0880d0ed20ef48fb401d80661862008c01d1e0a02dc008846d034e399c2c34011802214ac05b80b5003e08843d48011003a201c23685cb0e1e14ac05b801f056646dc07e834b00b61e643bf86390fed016e38a85f10e1e1ab4227837d016e0afc02d85dd0aae1f9a02dc29700c24f5c93f883a803f007c00e91b701fa201c236834b0eba20ac3ad401d80b60174297813301fa200400e91f5100e11b402f474d86fa344a297c01d100e12142c3401d900e11b4295801f0ee2004411082ed0e2203f400e880080bf40ac2198816803b1a1c40b40118a5e14ac05b801f0ee20acc02f805b0456004400e883f03c6201c236805d00b604cc07e81170c462002297c807016e0d54236874d0a5602d402e805b06523c8c0998ef501fa018402f852f0ebe149a297c52f016e170c295801f0b96477438786ad0ffe0afc7e4875b0eba4ab43ac474d8a5602dc02f805b002200743fa801f06021d323b5c55720791da62aa903c8e43018402e805b22e24c7c3908d448a570d6405b401f816e0c1c0fe801f002200741ac876b20321e2c41f81df0ed2071c2958f090bba20041c6924e8ed707f402f805b0022007429f84090ed6078219cc11d067240823b5c0b7002200743b5903c8f6f02dc05a85870f533b643c2cf2306a907fe0ff8aee8ed70d6413081de834f4e143f941a18ab21532050c1a7014206823b4c0b700be016c008801d18a6451420447218766302a345c37d09c2294a1f2c489100d0d2e2428806867316c422b42ef823a46cc22c41d5890a115205bc2ef060a0bbc0ea880708da0d2c05b80b50d160ce43e0832b0e420f941d4876900ba016c00f8e6b02651da602f805d0f9234b2345ced920863bd40e080fd100220fc1be92cb089d1a1e2dd92148a5f203c43187fa8697469c0eac2ef016e02d41a5834103aa14bc29a832f0e420c0c89f876883ab02dc05a834105de0cbc390834b03aa0c0c1f285330b8a0eb43b586870ac21a2a390c06100be01743aa468780c2017c273852c83ab02dc05a834105de0cbc1a5806100be15c40ea88450d0e1c841cc881283ab14ec177832f07ca0bf402f805d00b61edc3d487cd044e07543c2829f1a4e0bdc6ed47cd906a14ec05b80ab00c2007c008822105923aec38880fd071a1fec1be8e3f075e1eaa3dbc05f0f6d1f2617b8de88f6f158c6fa86868f2313841cc84f320ea45aa3aac7211a5d0f9602f805d00b630e417b8c06869702dc05a834a85df02dc05a82ef06970d043db83e485df0bbc1a591f90f210bbe3aa85330fb20bbc3ee80b7016a018402f805d068215c43e6856307321c8487c475586961e4417f875486970bbc3ee80b70156018402f805d00b61f243aa82cb1a660d2c18387e309121f3409c842f0eca106c99d8205187d0d2e3e480b705de02ac165875500c2017c02d801f002208241088ddf075a0ea46f08ddd085e0d2c1c64d338f9234ca614c205185134ce69982ef1a7314fc3eac8f90a751f2602e805b026634e43ea81c1022e1f241be84f90dc21acc76f87cc9a730bbc05b80ab00be016c11382c91d7603f43ea87111a721f2423887cc9a731c4431187c89a670bbc05b80ab00be016c3aa82cb18a5345e2ae903c8f6f017c02e87a185ea0bcc69143e580be0174178d0811be50bbe68b85c9016e02d4030805d00b60bbc3ec91f90f220bc43db833906620f9469c8c071a5e1a1c2bf83ad1a650f9668b82ef0fb217248fc879105e202d405b833900c2017c8a3872085e33b648218ef5038203f43e487d508fe0df4270921b09ed0bbe1778d1700c2017c18387550a62139c29442ef9a2e017c00f82ef0fb20c1c3aa85310ad64a6a177cd170b920bbc1f2805d00b61e8409d42ef8f9a0e6468b847900c2017c02e82ef1c02346c24282f122b50bbe68b839908f2018402e82f705de351c242915b8faa1f24270837d0866167268bc0b7016a018402f805d0fc61f3468b85c506821f641cc91518e4234bc1798d1a9a2f1f8c8738d16a28f0e643e65143880a16b481b513d8b62427c898c23f064944be2dc91d6a2570dec887512180a239e2414c11705da20a416c83591d9204cc88fcfa106a944167808132a1d7)) (q (ReplayFast.packedGroup 6 0x384a0e7c0eb0aaa073c1738ed90b5e0b5c1ac90190b024d642a641cf8aaa0d6488290190b02013408280eda31a479a075c0eb068a0b9c1768ed905ae044c07683591eda10243b58355070e3d6429081191af103b629f80eb1db21d0c6db4005800a073a075cfcb20a6410c0268105016a03ac7bc82d50b86111c2a991c9074103ae7e590532086013408280b501da0b542238fd1064a03ac0f6838723462572084c5710a9903b67e582d5068a170c16f853f0a76172427d84e70b8a410c22385b3009a03b430490111fa20c948938e9f02ae3c5c084918f06e2123424f843f013e10a41ce8cd700ba19cc5fb8c1f0ce21a140f485208ce331ac8c08c7283d34e240c08e6903d20bdc33884c718191a1698f8c630d0a3192339c05d0ce600bc01a82f7194947b61478240a3cf15342a7807f01693f2e6db87138b863ff21b8c4e70ab23f2c38983710aa147967b68de706ad013e027838c9f7b14846bccdad1af233b47de8c6ca20b44141aa51c9873a146c7f551ab80f602ea795cc4505ee30426f1d1c7074119c60608f2a8313062433886332356458a69acd35040a08246274d35988208446f14d1f9a3e0bdc1798d349a3f347c6f74f8185563e0403251bba172472202ec05d2375477e97d838c8cbb032413a82a50cba17e431f9380a3bb183429451c985da0104790806ca38f144430651bd87422572702ce05075a38328d3d0b9234d36ee108820f041236ea8d1d07306b130b66168c2f074a30aa65fcdff197e00bc01991a2a37730fc61d83a51879441688282e8a36f44941c346738ce637fe104805d80ba0ecc1d68df680bb01746ff4bf797ea2fe41d28bf6a30b31241d28c4a99d7463c8c24673861619cc2fd80651e82032c67783a919d546ce1d983a91a8932fe18586730bf621947a08cbea35703040d251a78cb604c417651a3806a33128c1c22506b132fe66083ad197d458e60082f71831456620d91829d0f08841ac40039e823f140014e7da2c6456271dcab9096a2b2a554ce871c7615d473e42a995520aa28c7c3590912196c764909ea30f105453b51859fb60d62154cab1096a0aa28c1d2c50af93c9e27085b906fa10cc793517b86fa4b2c8df517387420dca8b8c5bb0e0e1b7c1be84f30b2e33da6dbc35906aa3c8c1438db69f730de47dc4bed82222fb28b5c3470af1457e04c842309b9457619891b0a2b713cc2cb844c91c30c1c4704a4f821e05dc0b880d32641292e52784771495453e21b85e8a28f02a405982c8848b09cc1228884a18b47bc8625145822e44fe8d98456a23b4b4c3875045864a40b40754bed82ee024c8228bed090a447422d513d8fc60b9a89ac415134103ee8a787f301f54486805811d22420bba0fdc28503f5441e07982e8a1db0e8c1b684548fe316fc3f850b5890a20fa055c2d5015504e687681388347033c0d14d0b8066342a309c55d0c2532ce0398cb28c0f16dc3034f1d88764bf259cc0531e39031e0638b388fe342d43f845178422145a283c0330a0d0cf61e9833c9b4303349fe4d538ab245ca442c0c9220d17a62de85e8834706040d147ffa03e354a239c473267d138e6d087fe86ef0ddc27184f29107221423e8477110515be388856e856b157c04882b4a2130dcc2d4852893cf0df41bd89e698d301c4634456f8ade3c1287cc7dd09b102c605980b08f9b045c8d9937c8217042c3e682eca18b431450940618fc60182875d35506a942fe9988176829302b40a440618fee009c03042cd84be0b32055c0ab2085427e1aa90919aba065409d5081860a0c1c477507583ae428a44ad1331129376e8ff8ddaa09b054482084a50b623362820c151094d40c666c9000a05716948755021a30e08b2187c30f095e471a80fc30123d904660aa81910ffa0ba200fc11903ae074400f411985ce0bb408c87e2803f1f8c00f82e89fa30cdc8084fa580521fda6dccdb920a93e362af8f0892a304444a846418c8205c262acc550e5d399e73384dc94fb11e423f8a7c9d773aec91e4edf87d20e1a768c37914dd3aee814833a9d3b0cdc3ec4e9b81a605da741c049009a05da3c5c35509ae1e2c26e4e6b817236de05682c692db3a744b64cf599ea35fc0b18db6910b482c4424425884a02ea733cf3b02ed380e21984b125f2417c07e94389bf30d242664df5805600640ef4de1956a2b4483c8a969bb7498c56041498292444a6e1c1370276010475e4db9887246226a3c0ad097934ce2aa856b0b1934c60cd8856900f4134397411f8bb61652085c11f02150e0e698845708aa0e0c4034d3188761dfc403838508b534be25e8193094d078613481e104d5349e91584568217042c0164b09886e12d45844d1386024a8a189c33126ee12bc0a08312988715ac8204705838e1c1261ac5550c6d294e9a384d8947b043c09b42b78aba0adc134486f9bd64d7a431c30514792116273908e907f42bc400c80109ad15be182932282bb15bc05d413582ee05c4756815d0269182e019860a83c301240f0483b8b7242fa41ac0510efd20ae15e82af01752076088848502ee137479d845a902f047419c845b08ae014488e4813844609fa3b2c1910eca13641f68172901f06440b840f997da044424284d701f205c2008c0111b712036008909e900f00447684801802230d230fc0110c3d13ae00884ea86bf00441af400d8022) (ReplayFast.packedGroup 6 0x11ce0e081d7213611ca2beced7060a335a2a1c0eb02324a048a285b920ea0bb417380fd020a16c455587230d5e07ec239847f06fa495c226447381d608ac2dc85d90cfa03ac7a490d90cde0c1479c8a8d0282222a115d1cb08fe0c144f641fb870e0cec78291cb19ae390a08cc07b0912121423681190382075e7828cd71dad046603d8489090a11b42dc907505da0b9c07e81050b622aac7828cd7197d042e11781fb045501ee08c807b01ee07440eb8ce303be489c2d38d2081ef0bb417381130b6216ac2d7810a80f70464239857d229a4a0407b83a30b1207440eb87f700f601f401080b321b61d1c2a18ca481ef04642be928108e603dc1c384ed0742164c3888747838204648a68429250203dc1c380eb067612dc743828b044639647238db514d1164e08c857d0cb5162617682e7020a044c2d782d721b600b22bec473023203dc1c380eb0b1215f40e881d70fee43dc1ce92270b2515f61c3857c8b13046423980f7070e03ac2e187ed0b12466c1d085928e230f3c21f83728b2710a419d8671025e088c0218e690ea91626075833b08e6006408c85c301ee1fb4014846d05da0b9c07e85b1155612dc2c4919b0b2616ec53d8bb68b271c8c38e86af1d4237848d88c648b13466c73e85b90e3a3a8439186d709e6186c8d88c631fa629422bec2ed05ce041408981310b5616bc16b802d244e436c1ce84290a662572239c11901d603dc8cd89e682b700a4012815a862700a40adc3cf101a3e5a08cc863023215f40eb81d102b6077c69085ad0b5e13b417487f7231220cc3e28747062620820adc86301d6472c07b81190afa075c0e881c10676056c682847282b715f407b8387023236dc07588632396075c0e8833b02b616bc27682e90fee0e8c09880a9085619c20adc86301d603dc2be86070e461b5c9168387023236dc8e581d703a2070419d8d211986018401483cf02b6312c66b907b19be42944574473a45a0e1c6db81d10b8634843c385890ce23b2411185930a8e1ad467484728b1310ac2c48585015e01ac810411981d6218c8e5857d01ee0cec671838708521c4408c8e511c82335c9094d0589be13b46e088430fed218e07580f710c5338e0eb81d103be155c65e84ed216e1fda65ec5571fce47b42a5457d8e220b9c16b85af0b5616c417680f70afa32f46714ce786f20df45384ce381d6472c3038113020a0cec690810b15561fcc6258cd72386390a66bc37b06fa29522bec71105ce16bc2d585b105da044c08280f7197a03ac30391cb0676042c55583870852027c62581190bde372c7288ce31c821bd4239824b0afa186a65ec0eb10c7218c7824aab9f2e01fc1e780608e2303dc245410b8b86077c2ab81bc81ef03ac19d81170e220ba40e885b10b560b6474e8f0b239632f40858f1d19ae48b407b8aab096e2edc6bb8d0519ce059444b920111393a7608b9233227d3a1e2dc8f491b8213841874e7d8b72165c27085ef19161cbc6314e1f80864652674ce1f1c5a091c6744e69a7b638be1d28e4693cf4fcc4f18ed509c213cc8ce837d13ce0cac5044e079ca231741d68e4a9bff13846e0c5b91e9d36de298921d1c6215ac9a94d218aaa34842a54cd78052335a6bcc0b9015a0b226aac157200133ae16a8321211204ea66bc3cf1f2d32fe3d58a8311162a3458489f2994b15c48f34c8387963f9a639c4ed0aa5319654c90c71591318e54893771511316e02082ec98b3350c1d28d4a8a133afc2844c579da22a62534ca8f06f229a23c2c78506b1312e4558acb21a2280a4b6c96d269d31261178513044d307e1c3895c97ef039430a48f78106095243cc05123bd21be2848fad0ec920d673e936a8ce320d433883a90766392241ace4118ae0eb471f45418a8230423f1c3b3075a38ba3b2c49d0eca0ed41d88c7c8ecb31b41db8e648d0b105c47b40eb81d61a1485c82ec81d7043c075433983321d9208ec3871f0e3eac08e8339106a115a3c5c37d25711a16075810f220919ce2b58e3110de48722a0cd510766350a293d1090a82149a338cc59074a316a075c82901d518262878226893f15542b58e0686e30bdc185d31f236645bc60542e5815202cc163415580ba08146ff8c4b189a0e9462440eb82aa03ac17282ed0262469c09593cb06b2089410c878b23863552172d0b902a9077e03f83cb00c1073e19b8350831315648f8415581d6073c76c8ebb06b203ac0e793cb057a05541158879213e122c3b583550312077a0aad09f039e3b640aa848b05ca0d520aac1cf02aa196a172c76b1e460626833819909b105560e782ed025a03ac10d82b320ea0af404c82e727961f8c0fe82df19d6466c8c7835502aa0e847d385c9068a21441c38ef300ba32fc1858bf7183e19c40c484c705830bdc60641cf81d640a40e7835883bf0a4405d41cf81d6084c15e81cf20ea170c3b58355220a0e1c08282e52796077c21691bc83bf02d48ee85a9085a25747bc85150aa61f9c84e41cf9d0e03ae8dd80ea82333a2c53b8aa125422b62076d21d0a7903ae0758555068a170c0e79105022603b41738ed91a2e0d641aa85b10b5616bc16b90d302320b047b681bd0fee1dac04c840906ca3ef2076c0eb039e441408281130aaa40641ac835501da160c2b583a1093e0dc40ef449f80fa3a7484e41df9f7613bc0ef43719b8225720f4cc830412))) (q (q (ReplayFast.packedGroup 6 0x292415086b4888f007c2234747820a044c01642cd80920b32388c01f2241142e0f5850b21791ad614e894a8cdf007c0fb91972719164e2c98a6a8c3f3a34782460992ca020c52e45d5860a22d22c9c46f14b91626452888b08de225a2bec41b0c21150e62687e3230915062dc8f8487bb105c1ee40259aa6011c136401380260092293c35f0a99146619481be804b00941c6937486e70dcc6614515805a0f3c30f45118b92470a280c6e50e391116270850087df103c77243738b5a4dca1b8c56110a10dbe2ab8f0886db0e048f090de8273053c818813886d70e048eb42418106094211ac31f205a0d020efc02f0a2d0466243914c81574cf46ae40799b3e0d34712405da41e017472083ab1c7d01761d383b11c91007e00f82d5108e0172030cd0f05ee361a00fc05d108e046403c805d0b5e436c00f80192746043c71580ab00c205dc166809d01a60daa08cc05d258201749d1810f02ee05c484481330232034a055c10f102638aa03cc05d258201e203dc14f087e0f3c253407980ba01e4055807b00ba4e8c00c8029005621442aa91e704824d640579336815701ec42880ab06de01740ef807b003200ac11a436b815e4082145c5a90b4e0dca055c019005601ec02e84ed015608d62a58c730ab20904057809d19b508ae11a85d4815708ac03d84ed01560a2c02e836505de10a4075833b13ce0b5e7278e2f1ca908ae115805d044638aa115c365015610a403d84ed0516017417780eb067608ac338428b8a66473a055c36500f6017405582ef085214dc245849c81570d9427682ef051602ac291428b85de02ac78f8e2a815716ac173848b015501ee02e807b00f301e400f407b80f60a2c8cd83a085170174087807b02e20d8c177848b211228f20efc07f06d6007a08ec7070f5633dc36f8444816f13b41cf8c8280f701ec02e80b7207a04741f78cda823b0174423810f0b6216bc87e8373003d01ee03d80b7816e077c02e9075108e043c2d885af25a20e1c1b990fd0ff502de02e88470b5e4e8c0ef82d71a42017471580b7015710a408e80aa816f11b402e8e2b021e4e8c42381df016e0e1c4278ed2816f16bc2d88373016e436c00f40b781d60bbc05b422d85120b220efc05d03be043c40881df00ba4e8c42385ab244e043c03f801f003214cc2b880af013a05da0efc05d1c56043c03f801f06ca077c055842b00d604f20efc05d00fe007c1b282ef0915075e1be8740816f10a405b8e1f183d02de0e0833b044619c40eb93f281570a2c111849c80bb1dac02e407ba0ea077a02ec07b20a602ac16a85c300ba0dac7f585110a4e175c05b8e310b8d02de03d8ef506e2017428885270bae0b542e1905301563fac1b6836b005241d407585c70a2a1464116806b085a02dc2be8d54845b21bc839822c8a4f0dc402e851100f60b542e1905301563fac1b6836b20863bd49bd80eb091204c409685270a2a14641168e3108da0e1c0148d7920023554250902718e6421c782810b0a8237f417c8e468a2301ec16a85c320a602ac7f585110741149e24485c680bb1da402e451b8b0a0a2a05bccd909b5017603d8ef5070e0dc4821907500ba414c055802900560b5407580b7106a01ac216849d8d6a146c73283ab1cbd02de098895d20ce134c05b8d5480bb01ec77a838706e23b64111805d09121274145405d80f63b6410b82231dea0e1c83a90530156410c16a80eb0b8614dc274805d0a4e12768338d5c80bb0e1c014802b025a12741b9805d20ce0f3c6aa449d901a3554833805c86e3170c3f6807b20a602ac01590431dea0b5424e88a306e20e842148c1f026204ac21483870d6a146c6fe82f71a85146e1d883a71ce10dc676c8223074210a477a838705163bd4821812d085201761c3837100b9127603d8ef52086414c05582d50b86127429985c525020e1c2148feb0262257224ec07b20a602ac76c8ef505aa170c1c384290916470c28d843f0a4e1274021806b0a863de428a857d887e3fd411e90410175150e27483cf2211149e11191c70515146e03d8ef520a6470c2458429070e03ac05584e91db200a49bd82d50b86355425b8d790bba150c111804323ba149c28d8aa905523a122a1d09119d511ce6308e55075a393a189cc5f1c9a0eb4729422ba7e611cc4f181fb8b720df48eb41d18c1208ba0add0510de9042e66b8ce7153501ee389807a81ef12248a6407b8ed201ec08580618f9a41d40ef90cf01ee01840e884ed1979046683a81df09ce03dc0e88cbc821701ec3e680eb0676042c9f981190912196c2eb8223070e056c5da8af5076a2ea20adc0eb27e63d242559058823341d4085807b0f9a056c0e881fb0232210c87f87f883f7181c11581fb1e0a312a0adc07b0f9a181c83a810b05da0b9c07e858902b608ae4f8888721a22a1a0adc6070e461abc0ad81fb88e211fc55c415b9e0a431c565411986260182085c15b023241d403d87cd070e042c32d85d3038216a42d390f7074201841b983c10b721c2476b8dc10d42186c2708c1514a1042e03d87cd070e056c075833b0a6e042c0e081d70456391c6e0857d06fa138450d410b81d6056c29b807b0f9a0e1c08c833b05da0b9c16b810b03f601ac09589e7085a391c1d893da88e70cbc4f6415b80f604648a2928120ea150c0e8847302b60184054842d09b916262d882d91555) (ReplayFast.packedGroup 6 0x82c100820f186d05060a089c699bf433483d4cd786fa265a65fc37d18950dae2dc836a8c8b19148a44c9d86f632748ce42e18b723b5c39182e10dae1abc8ad4c6389c2318a652c47124f5321e20b92ce990743849594c7f8836326a60fc37d183d1bf620d84cb0dfa15da639c41b26d9208e21483871045201e403924098cb11ec08e4c638396370262fc41b1899310e368872f1885316625886fa989b158c8614c4b88f6324a621c4b11bf23d8a60fc5b90e461abc38386df09e6165c86a4c159ef23ebc1fb486fa2921b6436d8ea10dea158c4374b3f9ea2452257ac4b125563bf24c2c4152571257623d88d9886641fa437d16b2361208e08587970916470c7304811883612c4771480d8b723d1a3fac5371d011e5e745918715b11d0681b840503da26146a3819300211b0e24392808b8f1b0c2e385b90e0e1b7c361907b0e820dec4a7477186ea1b0e2dc86c323ae25ea3a0c1cb09e2446c4d1470f8aae2042361c5b924a6475c4ec45c786f629d22d6c1cb089d114606e80ba889f16e4922443d82224e5c945438b86fa45221a1c5550a4d0b5e756806d008a0fe20dec20f0ddd067e1ba874082b32574781414d8b62349a0a5c2e1089d040e0a68102828b03040cf40b58b5a02d40a68984812b155c75a87f4812703ac046c2b1012a0234857835905661ea404b88d8811b02541588c1f02224a2c769808d2112024c09991d100d90256158809506aa0d64857895111b2325c889819110550256158815924ca42d40ac82b102224a2c0868f1d21fa05c404780950296138c0a380b5101a0cd41a18570812b155c0ac82b1022205c4844813708da172c38a85f10e1e1b6c94581331d5a43f478e810d0b82172421e880f266a0514846839d06a202d414b822504320b5c1c584510d86152c0de8561012a15e499542d7a0ba0b5c17a8c58887b155c04781710b8221bc21e83750716321c2a581bd02ba171a0acc2b1183e0d5441f832908da056441191ae82b3307c1588355215e04343cb814b066e056405a880d097e1dc23cbcc1f056220fc2368359052e0d543c281990672136457a840f167e172c38786ad06021e5a59fd0950b95052e0a58103820605c257acf231d6a06649a8486f82e210f422c480d90a2423c11f802c868705741a1410d821a4b923fac3cd26350d0e847823d01750ab61e691a5209a12f2146cb3f1799025e04b855f1dd205cc85f8eb7215e19241a18193051a0ab41ab4343a06e43aa146c19906860a3414a908e8f9b00ac8f9461fa6521f9a271c4e30fe911f616e832088f30f346dc42b1856211e400f861f08f2007c15887cd223a20342e544799e0a0ac423c8b7a85630ac41b78c151e0a310c0758af508fa21ba621c01f182a307e78285c91a25305615890cf1e0a11b44004bb78fce0d525dac20520ed2bd618093a682b3155c2ee83550b4605624f8d37913e240e24cdc4e10bd1138e11f84e291c310c422b47fba6ba161a324c55f219e17742d286488b0f0f34119852b0b5a161a324c23b202619243f34797938a1e5c4d743098ac208c484742b18562007c18480eb060a23823cbc37d0ff50f4616a823b20760f44816802902ad15be821844705aa4112158c30106122284184856f0f2e13ec1588af513363b8425889988f2f267c270899b018a0704933456f86121e5c06281c10f523aac4cb4309818a07047a540c58b920c2400f856f018a425a184c56f176e0c245da89b6976f03142b78a25176b11e4782486b870211322dbc561272915be06285b70ade2312393c2311d2d16de06285c9003e16dc78384628b6f1c9c18080c50b92007c3ca8f2d0b6e17bc38486f50d422a9c80f84e7060a21ac1bd841707ae443c2ac893496f70c045bd4727818a172400f8f2d0b6e2ed4718856b0a624d7c5348d3307823e442078bb7243e0e043934bb7890a02ac26b4bb58b92007c3ff85c9154e3cb2534c5551e89218e27086d70dba478c83d42b1860229a2062c0c5056203ac4314ba9919624e485e89b890c7218c78240c586023c14158801f01892bd600f89a1133e2aae2aa85311885292e23f8a4a8e0b0a74382486d89c249f2158c2b114a221b246ccaa906022362436c0eb10d923669d388d914d12aa6180924890db0c0443690ff274d29a618388c690db0ac44368a51890a40e49bc8427015521b6180886c947b072c7a5486d803e21b487f89aa90db28f400f91d10b6e43fc4cb886d126e105c8954a3d8562007c87f89ae93e312147ff8f130155109e06d842c856340a41aa835905620ca4782846d19f6136c6e181951e463c04213450b89c2142a4f6c4ed1905016e21d805a93d33c7c29f4771a15e1dc22c3c58702b109b6118919e804b08ec6a9826d004a005400c904b07a216bc903903a87a30f4411949e78b823ff2084c55904764054816815d021124f68a490f3127904d608884850269278e7c9919287af43bc1eb856118fd257674783090189228e52c932f13d1221e0988e9a909f0c1c427486f860e0c04467486386020c1c9b3484f86022352423c4d706a220ce0cc84be9043460c09e40c589024bfa044c0c501111bbe3778f4084db354c025826c9027064c05d4811879a1b0a406c47f0f891fee23f91548adf03ac2b747f994aa020c4ad47e382f245923e2c30725dd0a861508d0c8d6b009482342a18542)) (q (ReplayFast.packedGroup 6 0x347c99c809b19ca3fc4858887104863ddc7e340059e9a49c46e68243000a342a123c04903e6099c024809b03e6091c108810f1a6a21dc1798c41041e36fc7a6813b199e3fc40b18d5e83e7026c02481f284cf36341048c22848f37bc1048c5c8423410c04d91790422026c0248d1e8423063c7e341f38256347a003c0071b69026e98c809b030b01b400a80411f4204da076c8d305fa23b204dc09b0172357204dcfe30275012602493191bce005c03690908093012404d865b0136012442880ed1bd607cc9a282110ba6175c2e2860f030a07da0f9c0ed267207cc6f592a8842322cc17e88b483e7012447c81f6813715f4024cdeb013634ec8cb8293272a03b46f5920d0a32404499c809b0df238a470d85d5048e33940248f948137483471580ed1bd614648089339115e4d1410881f3015e1754133866101360bb22eac5d5118508463a58017042103b6424920d01da240e37c88afa71a3db2108c02b227903b66f58849241a146480880ed232e240c107820b115d03b66f58849241a14648088211115e082c4818043126203b46404903a41a240c84b49319bd621249068519202234ec021829318ba472c8409395053a2502481ce2b1b9a0ac48e548af9bd6483428c9011189e38a402191cb1c560ac484b42119bd6212490685192022084471483072395212642888490422083c2be8dc490a323e48cc4849909223e40fb81f9002e02bc0364849989e082c618857d91f2465a28cc33b1e2e3b621dec51910a20ef228cc849142d0ef648183bd0afa285c8cd851912aa40641cb8a8e8afb240c00f82fd1351146645789a9126216f417f857d0a322a3a1deca9506020c1c1de493186022a52457c84901d6285a428c0eb05fe26a2424c2fd06060ef64d4801f12050e5e5488a93072e0ef44aa43978b720e5c481801f135214660e59102877b2a4428c83bd120514662b185b90a3240223e0c8cb038e24e23b8c35906aa0a1c1634705939e0bfc49346ad8e8e0ba213dc3ed04f6418a32cc70b1b421962334cd2f096d199e12586ee8ccb2cd42ee45c7811a2aa22bec90323362a42293c2fd119114562388fd6861311c45bd42ada36a276a0a6c05b064205343e0408f811e1ffc156801f12610ab60478303148d025e0a98514811f19a404791d1012d04361989208811f0ab4184808f24ca29d2047c66915ba043456b84150b7a0dec4bd808f221e22ba184c30901d6171c56e44e38b721c12184c10d055a2b5c4bd8add0b72138c00f830889c7276416793170b722b843b887231dda0b8c07e904b157a15f456642ad855a19a2184c93115c20a7456e81c71b82137c18442ad95ba023c68982cf05be2a7c2dd93170cc9043604780eb13b216f41678add262e043442487a8821b344c332409785fe24c2047c669021a25ec42482df055a2b7498b84e30cce194c04b855702ee3ba4040808f233e0d54118880f0a4e3e9c84744e3859e212417f82e3126203f41aa8359101e0abc41590f8855b0434271883f090a0ab2271c5bd0e450ab635786ac821b2b741568a9f01d627642de810d15ae4c5c8c88c64855b2544086c0eb13b216f456b8849158e1c745028ea1055a2b349bb84af06523b142b08851021a138a563cc91157919a607589d8812f0dbc04b876b13b22b7498b80fd0cd2281433b86670dbe0dbc8808a9e8cd31dac4ec8add262e0dbc54f8095159a0b3c17186690d661d961be8ac68a1314243b24e5585aa08d26dac2d51b69394e017803717f9393e17f83071379393648b830111952dee5bd93c9137907be0f781b90469354e2dc8d528f43086c8b142f18f420bc2415c355033242bc4154bf385ee086c5f94e49891a12da434c869127d391e0ee8b771c7f45dc71f9175262a24fa71fc92d22ea25da71ec46905ea3d8a717c5631d421b948d882f30889387e24490e71c3e175a3dbc1990f6d38962dd8af49c3f171429d4969891220fa48ec559272a37ac705429b92d20a6c48e488385fe268a2c4c8830b11164e2c98a549bfb0bf44654df991e20cb446f41e39e6a3b242c841b5836a078c00f918c9b0f11dc9024b3f8fce0c82393cb3f23a50c266c383091d5118de2cc87270c6d378621984712569372e2d283249b8f04449584dbb8a1a0e826dcc0b9015a0b2a6dbc01f1bd608d414890109b6b08d4143901099c7338c4754cf9815e10aa62ac6f10a5930b699988fd121633e448b498586f226124aec4b1083630b2366cc550bc51ab655e8a9f255a29d22b3c47526dd13361d08e72883b11d4639441188f612c4758895d22721cd435c86bb083a10449208f630d5a1b4c2b39079099a03fc3664d87a15a4af26bbc4b1185b132c83791d28a87150c1058211185931462de88d0985330a4107820b18a129be20a8a6e9aab105c5694d538b7616f44d54d438fe60fd2699c2051c79322e2198471191534862dc871c9a272a7c07f88ae9a1b03fc485486992b603fc4344bb5838e45ea57ac46f15e90b861c082e0877f11ec1df4863839245ea376c4b119361bb48ac46f78ac6218c37b857904162ed2682d13708d10ef62b18d0507790efe1be911908361a3c9c583be9a0b218c10592c299f7024406f4ceb8dea41b2674c4b125bd04762dc811c99cf26d48bd89a899c70df44714c338b720df408e4c299b8e08446194c2799c636ec6148c2699c7) (ReplayFast.packedGroup 6 0x1c3e38788c50bad1c3e47d870105be07240c285d30b4e23e475f8ab707321e444848d07122a2b4c11c8e731a8e12dc217870f14de39b248ac83f089e4f9a484cab708ea11c4569844f153123ee0e484e106ea20ea460c3df0a951c060e485630b7a1c023c8c7911ed1211e05588ee8e0306fc2f787008f5b38bc690466188e248a2278d1830bad072647c81850f5a0724330914d108e13c446048f38652213a460d1d112f113c647c87ad039213c4330914d030a211c46085bd08361fe48e88960918316f45578ad112de4024194870924021acc56191bf1ffe0ef2423c8470b5a2b42423c5bd0b5a2ad420e8ada8cc31eb40c288f90cc216b417f89288cc3198447c87431181198617f87ac89e3175c46e84f10cc204ea278c5d711ba04f20e4c1c91002113e47985d30b5211542df90390276109c1f485dc839323e40e4844f10022a72227c1c90f5a23e4278901923a2113a278c4f11003175c29a860e89e307243d6818511f22aec4bc8433079229cc56d81cb1211113e17f892e879323bc05585d30b4e23e42eb870f0c1e089442341c98392174c2d58e15100107262b9883f0f5a16f40c285d311f224540e48a0106623d2425588ee839316f40e48893059e10cc757844f0e1213c48ec41c98b7a113c2d681c907920b8447d43c98b4e0f24387896112862c244b348fb91f647444a64915952e16fc7fe85ad12ad1eb607587ac91e7174c2d48c891f8e065c47747ad91f21eb447c80eb13a203ac47985b919d208a2479c8f311f226e44148a7e91e723e447980eb137123ce07588f292130e04965886a91e70614479907d045123ce47c87ad8f5a2002477c8f90bae136c1ac8f29213d23767f483589043204454c870f09c23e3c5454185830a03f441048d5877a24142708c9d1f1e23cc3a08900919f04f4756882f826e422441748af993e22ba462c5350309208641085d6830b0d5484f835901b2061245acf6b1ec522ce17f85f0915f46641a948838b72314222dc0ab1e26116c08a8ebc90db007c5154863856625ca429ca1d145225245da8a40804304a40138021002a3e92428c08f01261ffa427c47518fd212620d84750662326a3fcc47526d91e46013802107063e6a3a5c41b22324452399c37b190d1c2e19885e28be31a5431188d50be224942de8ce912291a5631191cd11a9188e34a80fd022e24242f8892508f6188c49546958d2a24cc2f8892505da0ba40e085ab1e16242423d8c3312551a5618280eb11dd054670a81508c93279c324434399860d0a330c0e9223d171e2e388c4842308444ed465d808e457a32dc2070cb917c630789330be20c1447745f18be2183e24484dd09ae02ac75e8dc3002a45fa2f8c0eb109e24ca2eacc61041237ca114c2290baa273c04989c88bab1d0c2ea43d78be21a7c36f911b06f6137c1eb42298452272c231857d250211b424385e9139108a6231860f139a26348b489c909c2158c39787310e661b6c36e82288c1f4e442ea46098ac618222eac9c9038a273430789cb0baa273c4da83990cb6121c3c886fb06ea3ffc404465b8d160ef2317c1fd03b9071630789cb139213842ea89cf107637041be81c502320ef2307c5d5139e466c2e289c9038a3c2c6734609865e320a2f4d171077917562e489c90b2b024c231457d9c1e4b24467414d808e05347ac45778b7a1c222b6ca490f2a007c18189328a9f43ec17a872a8a033f0476c438b8a9e0e2c2ca89fe871715dc2be85bf0ada0e2c2e285d70a023b2a2bbc5770a9f007c2a7450193f6007c4c085bd0a6a27e44fe89f50a0221b22cac301130115f62be89810b2a153e2a788dc8afb15f42cac01f1302165418089fe8b2b14d42ca838b0bad165600f857793020bf44ef456d8716174a2a7c0eb0606277a1c5c9f5090e15b41de854f0aee27ec35886df071627e22b6c9f5090e0ef407589811be227ec2ca86ab0ad916564fa83bd086617a427089f88afb0bfc46e4577877a15b68df89f88a9f03ac4c083bd0a9e14cc46e454f90c627e2297c609112d12ce582847997a20ea45e144259b6236b41d48c24878f0f4c06240b58ac621b4957857680b7016c1d18e73096e10e401187411a4e02d423c439b9bd63c5c13443738ff2020c9d6435f85fe271a18ec88311f9022e0478399122d008e011808a82a31f9c18f40978ba24832045c55b079a0dcc317839b0a9e025c0a8856d06be10942974023879a156c2ee855b0b464104250802301160fd2011c5a309424104011808b884212f2011c5a3263617042e184a702a64fa40118873063a16fc03e855b0ae612341e98fbf07e2035404585910b2a3f74718823f005a0d6c29e81fd09660f1c2be8fdf16660eb4598457d95fe2bcc57b8afd15f601dc1fd80590cb10f1e2fa85fd0d0617ac1e38b9d0e162ec2259caeb23522d72011d1250046161a209c43321b90aae0878e2b1d0639e213dc15d0f35099e0b984b901ae09ea123c0c10186366a108c9d3011b02342e4879483e702d4202409b8b723aca002c10f013608441239339000a07cc62e4005813601241088247267237bc02b80051c5209d40648a851b461d5c4298d1f022e3fc46ba90b102f6099c2fa85fb0bfa1a5431a85eb034a0aac25984130e51099e03188651a1600d46e68e431a4a3d5c7034005848e084499c809b05be01246f78da3000a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3862161c32f1e5d000600082ef00e601d425887bb1b321f3a000c4fb0f0e07cc00082c30676177c03a8d9117120f2470c84c709290b0e038807519aa13f466585df0d52334a0f9c5451f5100061e8854707a21d0c039807100ea15142a48001197236041e48d7d080a0d2c6b685750fbe0c543df400187a21d0c3f5807300e207cc0009359050603741618017059214d465d80a387c6418a000c15f00e601c41e48cab195e32a40b78001161632dc262849480030004051807300e204c45f8834d040a37b20f9c3d10a9215143a1807300e207cc65a8405069635ac6ad8073069a0cec3dc83311ae510162c88ca30b1a14d47bd41f387a215242a287430fd607cc41285b9092907ce0398071098e07cc20285911946163429a8f7b19511016258881483e7130c20c849903e61f1c25784050fa112663be8405095e1e020f9c07100ea4074326864f1d4207cc8a183cf19fa310c451446780e601c403a849887a301cc03a8d6707a2119a24cc7d307161e0c41690490cf2407224ac07300ea1f4c1c584778be64122233c07500e635a42ef833b1ac50f4603980751ace1584656807300ea355c17784c71aca0f261f180d708550bbe03980750fa636641c5424f85fa08a20f9c07300ea3d540f987d120921ef20f9c6c100e601dc81741858e863ea40f98185091205dc1f684dc830b12241ca8817070e0bbc06985bf049e173c0c284dd27d638d2177c1f302ed093e9db84dc83e7043c1ca41c78f720c0c3a9406f83e601bc0a9c48900b501be037874502a61e3412787b3003e1dac3b987ef038e155442684e31081093e16f8789038f054c3c685dd00e201d42e185db0b821ecc4018841038e19548cf415380de1d14038807513ce156440181c70cf6093c3e1864904760bbc2ee85c31b962c543d9815327d203fc59542ef8fde1d14039807700e2207c7b086cb0c5a406c3d983d10d6a137c0e08841070248c2127c07300ea3d7a0e3c06f0e8a01cc038862b203640f43d9406f80de01cc03a8355038e03ac3d9824f05dd0c6640780ba849f156411d861e838f1e341aa806f00e201d442081c70ee6007c3d9919f0c9a3d5480787c3192e1f9a0e3c35910821e340e3807100ea0a5c12786510dae0c642aa8f092612200a18cc07500e21e340e38297049e19347aa86c10ca21b5c1aa828703fa0ca40f9806f00e601dc73582c708a2035427a84d902e6165c2cc84ab063212643e1814f103d07ce1e4881908ee07cc1e484f100ee01cc40f849b10063d8436286bb0d5e11bc8998495074a119a278c1f308ee0f24257881e893707cc23b83c910521ecc40f807300ee40bc364857688ef07cc418881b1016016c0398077209e1b143578487077a46fc41241f383e60f2607583958b7e0c5e3c485dc83e703ac3d981f30e8a20c418b80950fde1e241ca900d10990e560a7806f00e601dc03880750bba16945a58b4f161a2cfc2a380d501ae164218bc84101d61ecc3e1900f1eaa34820f9c1f301d61eca0f9c5bd062e1e342ec865703e50c5e2de839510061c9418b439580e601c48644317906201dc038849b109a401c3f7807300ea1fec177c3170f8507ce0388075233e21020ebd0cb0791067e16a8db682b3007c108411b8126056408d8093003e1f1423f82b11c56070408d8093003e075c3e2411b81260ac408d801f20160bbc74681c1033d046e15885c9012616545bd847709624a142e585610e2e1b54278928d1142046c1ca83e726ba07ca1cac4770b961c5c36a84b1251a1c3435b92850e560a042338d871dfe3b841ca856889e311dc25884310a9d104e2708412897f156c7b2444fa00a1cea1e4c07d00fe02cc8554397a3d246e20a0c14113050db67be826e864f23c442f819b124d09364b2809312bd088e21c84be83930e1c1c6804b064d061628d883480b707242eb836d01d6088c02d89b709c214d446581eb0ba6169c47c901903ba24e43e08ba90a161b6437186e50cae155496685610a9a08c474a824d1b7e0a5c1d38c2711ba36f202dc5d706da03ac29a82230392061447c83970ea223441cc8801045212c423a8c9d118e016c34388c8872f175c1b680eb0a6a088c0e488f9100208a445781eb073211d41d08e0086db03ac111836d03920e5c7b5880d136d0e5e1b681c90ac6088c4088229108e23bc22784ab23a61cc435d86dd09e2145428288c886db088c1b680eb13a50db6075822306da1a744d08397044608a464e81c886db072427083970446061422783c9135e2684219836c872f088c07589ba84471c043b188b30c361d8c380818503921a8c459822315022adc2708ab108f616b47e989630eb2296a111c6a30ec61c0447c8223121211c423a83970c3713c4423422391f20e843b187010d46175c1118a9903920e64167870f0b7a174c2d388f91cba186c41083972306211a111c1c90e021d8c2eb8399059e1a8c0c28f270ece315c3c88d07107220fc42388ef23a21974112822300d60d444ba87b7198d20e641c883d08222b4a3c8c8f907411d9e38788f907423972351c70f0d451d8e2eb87910ba616a438788010a6a16f40e485a705fe1d9c3b1891112420b3c22a841111a91e462e985a91002175c0e481850b4e0bfc29a9019059e1e4445f8cde8f2316f429a82cf0b5a1e4480c88ba8f2314d42709019193a3e3c45b87411179) (ReplayFast.packedGroup 6 0x38fc91f808e829b26440f58989074245020a0c8371e1504560ae827b1e6e4e52084c48700b5041e16181fd0212016c17f8307028e041c4d88115045212b4758873525c504560fe810900b6051c17f8307020e26c423882c3041621d421b88cf01fa431c35586b7096a11a4091813b06b201044f1806c820f04240fe820f0586042402d830705fe082c0fe8147045212b423a805b10ea0504756882f1d5a0454083806d015a3b040ab8cf48283016c43a80ab2122357409d813d06a2063c6bf8cf5029a0502105c1fd0212016c18382ff107e082c21e89b0841707f40a38229058612b414c89d52276082c108420fa6f2116c81c4109841e0bbc107848905fe08a424381090b9a11b416181fd0a760a8c25682fb135e1bf48ac8561053a247449b42fb841e121c17f848904520a8c16184ad086e11b417d89d321aa1aac75086b71c790bee25684370836132c36986bb08d20bd442742a3937626dc1df89a4841f0bfc0fe85c703fa083c0a38485021226c414cc53f13aa406471f917a841f042423682c303fa08a40a3848b086e12b42e3853f041e105493289a2841f051c0f4c2290e52132c17a8d04821307f42e38109203207a471f82ff13aa082c242832d1361082e0fe85c70e0a406471f81dd0586051c25684b71bb107a62448df127a20c540f44109858604242448df127a207a46ed82a90dee0c3a0f4c1fd115e07a2084c1fd0b8e11b40b582ff13aa0424382841b137a10dc2568f73251e132c8ac86fd0da21b4c10582990546101c36d86bb06ee13d427c846909ca0dfc2f3410983fa171c17f89d50f6a11b424289b1137a0df488b91bf0d1645ec336868f0e5e1ac44288e3f0402083c27386df077613cc1aa8359072616641948287057240ac17d810908ca3bac4c1432da2f6051a18bd2ad082e1d74358431585fe20220f4ce13040207a46ec42c385fe0c544e080eb05850c5618382ff058603ac1af805b090e122440489b3134e08a489d837d138a312c97042cb80021042161c303058628cc1838a3503fa28bc70f86f7145a28c41df85c51e162852161c30305960bfc4c58f1505850b2e1838303146a0b2c8738f0b142a28b41618a33077e28ba161c307060628d48738f0b142a28b477882c3060b28bc65f8a2085970c0c5178307060628d42e282c309c216ac0e0830305fe28844c58c990dce1b6c27b82e906fa045c50a41e983d2384c7648d3285870c0c51842bf815202cc165429b853628ca12ec8f5070224020e3d1d1038d07ce95f92b7128d06d612e81b4839f343446b41c786be247a0d3c3552419061617f892c82db260c17f88de82d722cc10841479c9e393209cc39706fa487a03bc01f0a6214d415f87fe80eb0cdc0a381cf02e205cc6a490a1064501ce27381ec80e316ec2ec406f934621d4041893e80030004182806f01d6000404983010f4901be000806f0f260c1c00f875680df0c04000c00100de01cc038875680e705ac000806f05fe1e4a038c16b000201d40f9806f00ee01cc08c86c30fbe0e442b180710fa217843e74071800205ac03a81f300ee121c0c2807300e2497c82a407580de00040b5879302721dec0388075034e18a20b5c00100de04e43bd807300e201d40b586290c4a194c7aa8f5b0f720c5c76c416b830a01bc000807300e205ac3e9925f038e01da0b5c06f000201dc0c2807300e201d40b680fd1df21ee416183110cfa1cdc7b187ce8003000409c82fd0eee007c18187488003061403b807300e201d40b5801f062a000480e86550cae18ac37f90050452406c1de86c30659000618a816b003e01dc00082fd07b208a43d7844f0a6a4534313846d245e1e7218ac2fd06290cb61c8856325650c560b58077003e1224940914d072218243d7416b830a0c0c0b5819b0ec2183c03b416b830a01cc038816b00e201d43148653062a0c5e0e08252862b0c0c03a86251eaa3a643a982fd1db21d3a0c2c06f00021cf40c2800100de0bf439e41f3800201bc03980710e7a1e4c80d87ca838f4c3c17441858e76007c1818738827315647d4807780ee16e44204077a04a01dc03787e500021d14039807102da401407e88312216200c80d818480ef00043a2806f0fca01cc038881f02724014418816d01fa01dc0e3880280ef01cc03b8f610d823484420413980e601dc31286c10271071e81c848525624df46928eb909ae3a7c6594139892e10dc40c400180de00043f28139030b1ecc00f83030ee504e6037800105fa1f92000c06f030a000409c81c7062a071c18b832f03e50c5e03980771e7e202a18ac2fd0f3d07ce0398077205e3d9c9bb40019df6000209cc00102720e520e3c0010b7e071c3e8831702730b5409c41c78e861dec0008efb00e601dc03880750f261e2478487cb1ec21b1c0d3c6530fad0006000874300ee01c403a833b038e07cc3bc832f1c2e338417787bf053e389c14181a685df16fc3f641f38002071c19d8077065a2ebc039807508ed071e03987b90fa63d6c33e87371dde1f3a000c073000212ac0e387b91eb63dc477541c7800212ac039807503e6007c18a81c683e70004255807300ea0bf418a878e800301d40f9800105de1ee419d832f1c390bbe00081f300ea0cec1988e1c800300041c881f30e860bbc90e846685df07cc0008391058601c403a8ef10676334c8358d91098e)) (q (ReplayFast.packedGroup 6 0x8a46f5831f0652213c0a340bd808207f4058c3592419010617f80730452010401b830303fa0424243804908ea2622039c1fd0c1e01040fe920d13e2041a020c0b103fa00dc45780b105fe041c0a681fd006e37ac0208211135e016c24489bb0452261403989a0808302c417f810703fa00dc6f583070082183c4d88147062e01cc18e4041829a02c417f82290836010402d846d0dda0a8a020c30705fe0102058c2ff060e0c0c4ca80b105fe0534181815c816317148738154808326c41df89d4806f05340fe803701620104084853e8083010401b814d03fa183c29f40418342010405e81fd0aae0f3434e81bb034e103c75683f4808302f417f8229024605ec0a682ff017a02c402d846d0452010419481d882470bfc114814d060e07f410881230375076664d82a283a73e8409941a785fe02f4114804106520c1c0fe81472546380c4d841a1816202f4083417b829a0bfc077c41b226902f607580b182f6010419d80b1052a111c72a40b1817a05ec02080b106763b64821804d020a13ac16a85c301de17143069202830f2844271894a82f7053401b81fd0a760bfc1818307132a17148738f0b02a905764c989910dee263a020c037029a07f429f814d03fa00dc02084870fa901060a6835503fa0c0c70f815500821f845208a1d14760df423d8a2910a62614403810106e2283a020c355029a07f470f8155060601041de8a131092055c4ee404186aa05340fe8e1f00820c0c0ae817b1a3e11c4511417b946e11b42f4415d86aa05340fe8e1f02aa0c0c1df8a251092055c4f04155829a0c0c17f8993130e263c1df82288247106418e40bd806e05340fe853a8083010407580410e2602f2080c0f3227a074c3fb40f383b2428a05ec0bd025a01042e18037029a07f476540bd83fa0104077814d058a0bb46fa8141017a03cc09e8489025221e4846839d02a903ce0fe80411fc20bb2077c0f3006d010607785ab024600dc0a6830305fe03cc0c3804081e705340fe853e81df0d5407740f19ca20bcc70440ef829a07f417f80ef04520c0c4c9898f077e261c18382ff06063c2c4ca40bd82460c1c18182ff01e603a405e82eb01e204041aa899512fe26248738f0b06620684114410185fe07f401b814d06060402078c0f108f9040602081a681df439c0d340bd81d203cc00a802703fa3f3a020c5cd0b8a016c4c9899112fe07ac8ae82d3066203ba01bc14d006e081410082f30082040405e85d51d9238b205ec14d006e0804179804102020bdc10281fd017a314c695812b02ba441c0ed415d817a00dc10282f71f4234aa05ec14d006e010417b820903fa0a1c73582e5058e505405e80d518222fec7e380370412309418182ff17fa394c0b3815d182e05ec5fb415d806e082417b9089182104060fe8dc90812373c1438f10808300dc17b82f30402053418382ff03fa01046e484091b9e3454143812b0c3a3614176812f00b63ab467f8cc902ce05dc43a4041848600dc17b82f3040a0bfc020825704b6314c7168d2b19ba04ac1238d03020235bc1ac9086808300dc17b82f303d60c0c17f81fd00820574906899121063b3c4c48229090e06869b0898682bb010401b82f7040a07f40ae80071ff2314c0958d2a82bb010401b82f3040a05340fe82f10baa38b4095861d05d20a242d781a080830d64130803704123b2458285dc806f00dc1aa8040806f010401b806318a634dc0a6830305fe07f41438d8f02ba07e40f48e0d01ba0b1c121820b04be334401781f6841700dc0318c53008205742e882ff03f207a470680dd0b561e1470a87e683d307a46c741f9a10603ac11441e98982131c7798e1282bb0104075803700c6314c0208d8f1a6e0c1c18182ff0f6a057412182b904be07a4668802f022a07de0bc81911f86058c6b0415d806e018c3178d36808300dc0318c53029a07f46dc8fe5006e018c69b8c5303fa05341628257060e0c0c17f85d5008226546da91ca808300dc03182f103fa314c0a68db9058a0afc69b830305fe420c0ae8989097a08a42588e12806f0c0c17f81fd188a00dc020920d2106262411484b11c2612dc77982f1025604bc708905508de261a020c037188a07f40209089006e31141838d6103ee04ac6c790431a020cec0b08df3239621dc097822a83ef00dc62281fd00830bc419d93190a0100de0758c4506060bfc0fe8ead19a2010402d812f0262348c6c78d0102fa038c0608167006e1852020cc451e4207f46228ead19a20bfc183806d0082363c0bb8d0102ce21d20f4c307011e053417f82110dee27520ddc1fd028e0c1c17f8229096226c4951843303d105760e981d90c2e1fda0a6c7690299001e19d9319000d055e2239010829b0bfc1838303029a263c4ca85bf1de226444c483990a16455c49a414d829a0bfc0fe810702ae14f402d810908da12246a98229203205740dd87070dbe24f20ddc2ff029a041c0ab81fd0a7a042402d846d091208a40ae9277031f0dec66b415d93a226ac4db84b11896261489c837507de26720abc1fd02ae40640ee4157860e07f477882ff13aa1ed40838157127e15ac7188fb707820c741bd93070dc21a84912887502921f620abc1fd202e0aec2ae8e5b07363ab4613414d83fa19cc0fe814d1bd607e40fb80af017206ec1a1414d8aaa0bfc183830303fa053480c81dd1f52) (ReplayFast.packedGroup 6 0x8ac07a93cd018a090c04380450456086c14c829d8b8216fc245846d018a090c043804501aa0a749388099002a294a14ec0c50486021c02280f501aa16842cf85bf0b82170c26c84ab03b23fbc90f839716f614b4219837d2296214214cc5bf0b86427c26e80ab16c2118a115c5db10e6034c1158f7904af4f841f8422b843208942d0859f0a522f4411285bf0b82176c2e183ab17c6122c09884d90cca076410f820587321ffa022c5c10bb62c841028b1b070e30541fa8b1d06ca0eb41c6804515c508161d98b25044a2b8a062c087048616fc2e0820504560a6406c8fe91d5a095c58d8b2102160ec4062888716450a661218087040a097c2df85c30507082c576425f8b82176c12f8b21075a0ecc58e8b1b182a0e1a12fc5bf0b86097c2df85c3075a03d41058b6c81eb03542ed8f7927c20fc407a809c84572f745928ead279a2c14107d3e10411081612182610409021e04382990b7e083c29f853d0b3e37ac020420f8486021c102c5c30b8e083a043c29904860814040808705560a0c5e8829d06ea08aa141c28300fa176c60a8f790de20e84718906684570a0c2df85db0436162c29b822b20ce30541fb854727ad0aae141807d0b42167c2ed822504322f4460a86f10742419c2b58524810f081404085bf0b82176c0438bdd17a230541c38bc30766042c1d88b05018a221c5f14087840a02042df85c10bb6170c10d8225010e0fe41558aff15f20ec41ea810b16023cb4062848b03b21362155c5a10bb645847bc82a79b76152a043c0810b82176c1c383d3182a0fd457d8b6d16fe0d9405f8f83009e17dc5988601010e2d6a102c1fd010217042ed8393054e018c05f83a9075a0a749e68bbd16e2086c1c38b8107ea3e0c2fa8f310a8e081214ec28300fa17042ed80dd05760a745e142a780b20e4c04085bf0b82176c15582a700720afc582829d04322f0c5c283a706ba06ac071cbe3091604c4269812f0cca2f9c5b18b490302038c0c3c465030d0afe06e828300fa17042ed82250577162c16493d7001a419c1aa85471faa0cdc1fb8133073e013a155c3930b82176c152822515fe0e9457c838707ea0d940278ae5043e0e642a3807727ad0a962e085db17ba2c141d28bc3070e3e6c86080451a850a7606e807d0b4217042ed838721820f7c9ac854b176e029214cc081053a0a62151c309243d0a7614e85db0b820e1c1ba85a10b7e27b42a883cd009e0e341e0925502ee011409e846d054633dc2df85c10b86494c4d842a38b7e170454d8acb1c764eac248429d8b820e1c4f6804f02ee0ac453e8f04853302042ed829905463054152829c854716842ed82a3053a3de42a842a5853202042ed83a905460fe4153824917260a9457842a796ee2bb4152c22504c10a8e1d383a9048616fc2e0810b018a0a8c1248b73110e2bb2151cb91110e2bc214ecb6d04922e3214ccb6b04922e2a03ec5db00fa168403f8550840b2e04102912d17bd09ee2df85c308c616fc2e184b116f509862df93c084bf171c71f8b7084af176c16b42479af2451c2d0859f01ba00349a582c8845717042ed80dd0456004c216422b8b42167c0068c54842b16842ed935a841f16fc2e18e468417171c71f420987662f0a102cb8117be13f45e5420195de2bec27e8b06831b42448bc41238ac61c8c0df92d321863b1436e86f5031a11142bc827d024507e6077822883ef030c12582a483e301f403f8fe683d70b6c89841e9806e24b20edca4b0b2507268e281c883b320ac1ac407980f20d1c1a48d94837706ec0ec8a27003e0bf44dc41d983d226e40ed81eb12c207c44498ab50b5a03fc0ec41f1956a07a44dc81db03e2296481982e114fd07c634e81da83d700dc8e8891283b7076c4dc81e9803e06ea0edc301011d07660848a7e837700dc48941a79432069c01b88e3003e487c7998a1d0376286c940846d0912284c63983bc8377069c50e803711c6007c90f898709c2158c44786f3039628243ac8944834f28640dd83bd034e286c2dc84e10236287c01b88e3003e4534913898708da16a42d382cf142612c47bf8c9d218a1d0450441bb8372287c01b80f711c506e68f5801f0f89069e0d3801f006e238a0d3cef1243d06862d093ce8003000432c418780023ec20bdc00114d905760008da082ab000459c414d80020852091c0011bc9044e000871e820f00042f6400f8002003a059c001054d010e00087188083139c24f4037808203ac02080370cde041c05981f1008616bc27486ac80870c1c1818107008607f401b8deb0082053452482930cde4e5408982ab10f9044e8479395030e290a083c041006e07f405ecd3b271d010e01b80410cde07c405c80af016617140fe85190b860534873842f017a0ba417381050e8e010c1b38feb0252041a05ec04105b2053401b866f0b8a439c057842f028207c405c81fd0a3217442898129017a010401b81fd01e644948458387020d02f605c8037008219bc2e290e7097a0b6409485d308da174428985b1029a0504057842f03e207f46f58519202202f409182ed1c5603f408987fd0262150c61483750fe61eac2548a7a824700dc0fe804310f2041e33882f5061502f6020803703fa240a039d393011d010605e81fd060e0bfc020814d042201cc114810702da21247274107806e07f47b681b905fe01040a6821100e6))) (q (q (ReplayFast.packedGroup 6 0x9dc02c83a715f20e1c1ef83eb07a62bf457184030072030c12585ff02fe2baa05fc00d0b820ed41d78bbb17360e1c1f5820d07a6199c58e40b795da2db41d78b72814b003403e803f014a16fc624853e81631704288939c814b2c145f180a39f5e029204cc00d019202fc58b407d810e2c1403e83a108f1021e2df853680fb16fc75f8537007e2ddc5dc8bd1160a00cc0068ba5041a09dc2e085db16c605fc03e840317ae41841b283df164a0e24070866480fb2c140068ba50192055202bc1e103b900fe0e0840f008a015c01f8af900fa0e4c01e85bf0b82170c1cb921f09f21b843498309077101f60068b990192170c01b85a10b3e16fc2e084791776085c29b89e9075e2df427d8561177e09d49c1835916b218d43ca8397243e0d348ea8463034a134c0c08bc0807f17042e18051273201f457d80870c42090c1c3803707a600fa03ec09900a201f457e836108060034579939900ae16842cf85bf0b82176c2e18387238a0f4c00983eb0c4209ac5718b05042e27a45778561007a0a3c3ca8397243e475423183c50fba19fc3f140998b820e1c2e18057010e18841218037001a16fc1e983eb0dde2c5c59282170a6e2c4c27d8b0f069a196a043c0510fd101f62e0836507be0e3a03bc051001a17042ed85c303ba1f347fb838f07d60db202bc5c3001a16fc05840458b7e17042e1803d027101062df85c10b8604e201ec00d06b1006e2df85c10b860e5c90f83811e59003601e85bf0036003410d93c2801b006c0068f911609006e00d85bf0b86011402083a100ae2f4403b82b3049a0e64428897280ef16fc2e1820516f5015e01e85bf0b0214da020c045007a003403e8041044a2bbc02b82bd05ee0bcc573864715ed015e00685bf0b82170c1cb921f06fa2be47cd800d05ee0bcc5738fa115ed010602285a10b3e16fc2e085c30a524a1c5c2802906c62f0c0208057056604e202bc00d160a036401e822d05ee0d547d08b488083167c0204045801a16842cf804500ae4a1c58280191f31015e01e85bf2785011601e800d0b7e0e8429e8bd1160a3ab415285831d8500f600685bf0b86011401e853d160a2fac06c806d002e006428e83a3170a2f4427e85c7011d00f60068057043600f202bc0450742015c1128045003616fc2e18bd117d62e1427e87ff10a2218a02bc045001a16842df85db0a963de41008b0500ee14da022c59f0bb6011402b821b1c15015e2cf85db1c1601142df853f12763e442e181dd001a16fc1414045801a16842cf8525248e011458280d902850116006803d84322c12006c00d0bb6011460a8f79007a0964043403d801a176c7bc8045182a4f841f8839d010200f42e1862100ad011600680451ef2176c2d082a6808b17041c3809920e6011204cc00d01133de471883a0807b00342d0859f007a0374130839d074200ac044842d0b063db42924089801a00f413085bf1ef217047d780a517c6122c74885db182a3a9c043c5a10aa100f60068f790bb600f412b8c14807b00f42e08387008b08245ee403d801a3de42df853f1c6214f2006c01b0b7e17042e1800d007a01145e59161076e0e1c5e88bcd07a614fc24585731276160426081dd17a62db412f840100660222022c03d001a006c2df85c10b860eb41d48bdd177a14fc1c3893b07a6077412f81bd16e100f60068261006e021a006c01b00fa16fc0fe80870442086c0228b6d16fe02642c5853727ae13ec006906707a62d6c3778d0b007a2c742fa82591e6206b45c6409983fa021c022821b16fe17048b08f9b05e62eb47d082f7168501160fe80870436088400d85bf0b82176c1d683af075202645b88bbd17022f6c1c38f9b09160f4c377804520c21e8c051812905ee2d12051c4c10b86018c2e0817916ba1364344934702be048204cc3a9075e0eb40fe80870442006c03e82970b7e17042e1858b27ae1584006906707a61bbc01e82b3072e1e5490f815b0af5021e031801b0b8211e41c383d3279a0fac3778b24807f0fac3778b1c803716842cf85c10b86090c00d862103ba3b248e2822104264a1c1d184b28037090c04380c503fa03d401f803d073a3de47d783a1003213ec02b8ae315da2be457e906307a62c1410d8dbb15de2c1c896801b0c79015e01e839d00320e847d780dd03fa16fc2e080a300ae02945f1848b09a62c945f38b63013238d40c0815f048e0d146f640a5876a2f0a02bc39d003203742ed821b0b163f647ed8c150132057c26080dd03fa01f405b80a5055e0d547ea8056814b037405240b781ba031c1a280a5842a0b22051c03500662daa02bcb5305ee2cda01ec03f01ba07f403e85c100ae086c2c593d705120034052865f20ce0d542608fd503321f9c0c88133016e013c01e8b1d15c60ea458d403d8b82419c05b804f271205e42d093bb1e3632f40af81a9007a2bec5b68b5b0c162d0a01ec0a315da2be45818ae715d20d7401e80e7030d028e1d48b7d16d61a245ac4057964a3cec259403f844a08641158057164a00fc05140578b7e17042ed8b77164a2e145e88bd71e76015c0d5836117860e9c01e80e28457086411280dd00fa16842cf85db073a3de41d0802b0a4a0a242c180a506aa3f343f3935881eb031411580f5044a2f7207ac22b010e0314022824301ea2bfc5e583af17ba2f6c10d829c8457021c06280450486) (ReplayFast.packedGroup 6 0x6c01f8003001202945f08089179e16fc2e0848b075210841c38bc0814b002400d83af179e3ebc1da8bc08013006c00480a501620ebc5a140b19f5e0ed45a040a58012006c01f80030b7e17040528b470162122c1d48421070e2d02004c03f000600342ed80a508c211940588bcd05ee2e0c0048f6f0b1d02c62df85c10916103c00685bf0b82170c21083591e5a3ee490f40a5801a0d642df85c316f5006e2df85c100362c0426b91c2803700fc001800d0b7e17042458421070e2be41ac801a810f135c13d407985624fba01fc03f000600342ed8591023e16fc2e08dbb00f2015c58040798b7e17049d8805789b2122a028cbbb177a0eb457c4043801a44440688af2807f11b426a939e8007010c02b800d044e170403c808715f23e6c1c38003007e2bfc068805715de010c0fe85bf0bb6170c8e2805100560d8c1b2862115f60fd407d825b07fa4fa45788b0515ca14dc27d821f033a05e4094934715ce11945814087807e01e457f8003001a16fc2e183a515f62c1429b850d016d01e601f85bf010e01e45de83a917962f7429b850d014716842ed8f790a9501e601f8057010e2e040069111008607f42df85c10bb6170c1c38f9b17ba14dc27d8079238a014401583650c420fd407d825b27ce2e3c5998f430c763f12043c003008607f402b85c107660eb40438b8516fa2dfc1c393e11eae3f741e98b1316ca2e1c13c85751e79021e1d683b30006010c0fe803f001a16fc2e18079276614dc27d808722c214340588bc4810f17042ed85c3070e3e6c8e280511eae00ac1b2862107ea03ec12d8121171a2cc47a1863b0d3501e6021805700f1000e02181fd00ae00fc00685bf0b822e7c5798b792222000c2fa8f3107660eb45cc8b9b174a3d5c7ee853716ce4efc72b4003801a0ecc5cc85c1075a2e6c1b193e1009e000a021c5bf007e010c04380a30a7e2f72051c5bf0a7e4eca043c5bf010d010e2df8043010f14fc58240438b7e00fc052853f17ba083c021407d80fa021c576820716c9021e10681fe80fb00345798b6704062de202bc00d0b7e176c2e1807d010e14e4854805716ee09a41054057801a176c2e181b300ad021e00680a300fa021c11740a380fa16842ed8e95113e153203ec03f001a16fc2e1807d01462c1457f850f016f2c1c058c57506b21e52051c0b10486028c03e803f001a16fc2e085db0b8602dc289850f042e09bc9da80bf17be2f2c13c840b07520ebc4428bbd28860d141c381c920c217d490f83d306b62f54341924d078502fe2df85c3075a2f4c13c8575110a0d143ca40b7807e028c03e8bdd016e2fac28f93cc816f07f42d0859f0ac202fc29140b1814607f403e803f016e02c4289851f17ba2fac05fc0bf27662dda05fc57504f217041d98bc3070e4f841e98f3d164902c601f80b7014601f49e6850f042e4ed40588bd3075a2f7a058c5a10b82176c0588bcb07522ef4a2183870bee0f4c300916d164241842a540b18b7e170c05840b7814601f401f85bf0b862c1457f850f042e2c1c57680b18aea2b7c046c08d2619029601f85bf0a7e4f32051c0a500fa00fc289851f17ba028c5f540a5807e029428793cc814b16842cf85bf2625028e2ba8097806e17c203ec03f001a2e945cf8af30a260eb45cd404396ee00342df85db0b8609bc105403f808600fc00685bf00fa025c29b853f09f607f40518b01014a2be41d38c4915f502965768b01001a2bcc2e085db070e0fac1e9801304de2b8c058916d0846180c9d2863f01764ef41488aee814716fc01f807d012e14fc0068537189207f400685c1016e02fc5d080c51799025e5828b7717c6028c05f407d808600fc00685bf0b82176c03e8053012e14fc5d28b7716c608340648033014a11e45e18521067a0e84009886509f600345d285f50bee3cc430093bd22da2e1459282910a3e035c9dd8beb01762f5c13c81791ff502960068ba5041a17041c383eb07a6199c5924097808601f40fe803f001a16fc2e085c3045e0d6411385370f2a0e5c90f850f0a260a4404b913b08c6134c5ba8ba3179e2fa4019834102f205ea04bc5bf0b86168c255834103222dec25184b507cd01f602185bf160a14dc8be84d3160601f4289829115f600342df85c306b22dec7f1846515cd01f62df8b050a7e00fc03cc00d044d010e052804308da00341ab85c115d64fc40d385bf0b8645c41cb4043801a167c2e1804300f20d4c04b4079808600fc006822e8087030c03e803f0b7e14fc03c8133001a3124006835703fa16fc2e085c303a204e40068043173603745dd4043801a03845cb8b55174e2cf420582810085038602994430bea03745d58b59178a102c0ae40dd8b82170c1c38f9b07d64f9c0af94430bee18040198f9d16323e8c58740798b7e01e429f4099801a2e6c5d68b5b0e362c7203cc1fd0186029403e803f001a16842ed812d1892074406e80792776152a03cc00d0132000c2fe85eb01c20ea45cd8bad00f22c7413b81f681c300345d58b99165e2d640708b1a81bb16842e085db018f23041c340c380fa00fc00685bf0b822d9c5bb8b690a7e09dc0fe80c316da0ea45b5838707be0fac5b78b1108061db40bf8b508187003462440a5814a00fc00685c1016e030c5808ba1179a0834062c3a9177e0e1c1f583d30cce2c8a061c00d0b8202fc5798af715f6)) (q (ReplayFast.packedGroup 6 0x36c79a8017005614dc2b9821d03fa003c00685c100860d640bb803100ee0e1a018c0450062010458d4045801a01045cc4031801e00340188279277e2e1a018cf3d07a60f1c01840438026000c2df80db1e6a005c01585370ae607f4007800d17ca2e845a38be1164609e42068055031631a200bc0031d5a01b49f180170bb6003413785bf0b8600dc2e3920d254e24b471f91e50e9900ae001800f0b42167c10e852d0012006e01e804116fa0bdc5a040138036004c007800d0bb616442d18be5174213545f08bdb179a15d41548f790941004e0098be3003716fc2e0805680270e4c007800d0bb61644008c0030b3e16fc29f821d0341003e2b0800300c600342df85c10b8600441ac8041243e003c23f85cb1d461c54255869126c61362007c0030b8616fc006801106b2483403585c1243e0104009800f005604c409584dd09ae1e6400d93af02e62dec40984710526347a015c011001e16fc2e185c1001a0d6490f801300064834035804102ee00ac097804309b24ebc00d82950631010e001802b025e003c0b885bf0b8617040068359243e004c906806b0f32064c05d8293167500ae94f800f8b82000c2e185bf001a00441ac920d243e004c035800f27de4f4c02184d70f3200ac5cb40438b7e170c2e0800d06b2487c020856108da2dec89986ab1d42459a007c5c10006170c2df800d00220d64906806900860e341ad8f9b27ce0da4018921f072e01042608b2d16522cc4066834d00b2265443e82cf008a11b4097841f16f62c9c0e681c3024a454c31a800e808b00342e185bf00220d642b085b509ba4c9420790c30f29010e00885bf0b8617040068359243e004c001920d00d601045cc8b59069a4fbc59781310256135c3cc801a8063000c2e08041070e3fcc58d8b59001a2e6400185c30b7e483403485c1069a4fbc43e8b2f02c646b45a640138b82176c00990af1f0e1fc2015c347069a2d5a00dcb4105ea2eaa008c5c10b7e170c01e8463072e307c90f4009800617049cd40038012000c02181970c2e0e72001c02b0022006c1d783b5076e000c01884211795010e008846d027500ae9cf801080370044001801b005610849cf402b8022000c2e0838715f20e9c0448afa80370044001800d0bb6047c2c88aff07560ec457d8fdd15f1004600485bf0b82006c580804f15f6004457c83a5007e2bfa008c01b001217047cd801122fe2b9a008c5c1070e006c580804f15f601640068af30006176c015804500a2014c1f5804b20c2164457f838d008601e4008827504e62bbc74a8af080232bf41fd800d15e616842ed80110aa200241e980030ae616941cf802319b212ec57584c102fa041a008c1fd000615cc00685db04860ad413480b302f2004203cc5c100960e34001800d0bb60e1c1f58591008a004c00485c30c42085c0488aef0f320be457b405380a2006c015804503fa17041c38b01001a000c2df805300ef12fc245405395c617041c383d3001a2bcc00185730bb615fc1fa8365238a2bb479e82730a8e2bc2028c01b160901162df853d160900ae00d8045006e00aa022c4fb0b820e1c0068af30006176c2e183eb0096418408f859115fe0e3457e85310a1e010c1fd87cd15de2bb4089817d15d500ae2e0838707a6006c001800d0b8600ac8e28a690f9900ae571800d15e6000c2b98aed1e7a09e42b58b06803700342e0802b008a013c5d08bbf070e4f841b18ebf07a62c8c8e2801b0cce2dca027c009000600342ed917d09a6013a022c02b001200342df85c100a2011401f8ba0808b00ac0228051800600342ed804f823e36ec2c84045806a002401580030ae6013c5f18b5f0afe01145f2404f8b463de426986688057000c2b9800d0b8200ac1c3847900620ecc01a83a917962e6c2bf8b5b17a6011613c8516806317041c3803108f200240018573001a01445cc84d3085615fc5ac80d7178a2c6c13c81de805700ac022800d07522e6c001847907662f2c2bf8bd304f215cc01b800d07522e6c01a80a5068a0102022c0310b8200242df8051007f134c245402b87a600342e085c300562f345cd803f07d62c7402286ef0486092c4308b6c808b00345cd81fd041a01dc5b6403f8b8216fc2458003001a176c2c88b9b0b82004c0048b5b007e2f1c1b29061009e471406f8b1d16624ed43cc8167041a026201fc00916b613045e58003001a176c5cd80c90b820f4c029857307820fec76687a30d4e1a941ad869702ba0f0c5d6848d106500ae2e085db0026014c001800d075a00fc21084bf008a1e8c5ea835b080600ac03c8b70805700ac5ae800d173e002400185730b861f3443d81fd19f600043cc8bb280f300345cf83d3288617d434183c4808b2d740068b9f001217041b29061009e471459080df16662dc43cc81670a0e2eca01fc5c1075a00fc2df848a807f002400185a317b610841ef866880630a341da93b88037083403e851316ed002600683590b82006c0048045007e0e1c0068b99178216fc2e085c316b206041a68031165e04b426b8d97177d00c62e185bf072e00dc2e080311bda057c03c403f800600fc00685bf0b82170c2108d970162122c5d040b18b8216fc2e1803f000610846cb801b0012011401b80b101d204b45df8be116be0fac9f38181069a2c8c0af872c816300fc001842127b102960648f808013) (ReplayFast.packedGroup 6 0x210c3d4807c810700dc91b407d810e290c55c8a9b0c0e1c8c07586af13aa1984041807d00f7014c03d80990292028c3c2407b90862b540448a03029e01ec0f58103005b12e401640a3a582275400d8184813300dc8e8892c8127007c0f4408980fa0224048c607105247ea044cc911571021e1a2807c810722ac07e80ff22162a6a03ed097003e0e5a03cce23069a367203bc079145201dc0dd87ad144901de01b88e5233601da03cc077006e239408c81a7144a3bc40dd84e1229a11b4913801f13120b3c1be859d218a03dc2d385a906d61d04505407790da2dea001c0031bc501ce00183e080d7000c84c406980061832031c0030b09016600187ec80af000c8ab405580061a62028c00304c9012e00185b2808b08f40a8403d80061772009c045007a004c81181b8808b00f41588111007a046c15884851b8e2fb4733403d802617248f4801f212d00c69bc8197090a04da00dd029192e076421684d880270c0407580931e0a1e9c240847f04521ea44d5400f806e4ce2004c0030036003c0048013081e1c84516841b146610547e48a0c8027003c0048a2f002628cc004800f0062006c007800901ee04645168a210f16069a009c00f001228bc5108013146200f400d800f001214cc3619083034e1e2c516403d8012003c0184013801e002405a8a20801f00f4009800f008a2b2454383171549011600780372052246a007c013006e003c01e80452052246420a8050808b011400d803d07a6003c214837b070e012c02d93d106b2398c14b82a90e9629ea028c03712021e2c486404b808a006c01e837b006e003c1de8919158a466c18b81e503750116007803d082a105c562400f803625a4007403d8036003c4b480030026006c68e8a5f149a00f4530837d14ae312c7788a62807b000c68e8a650006347452f8a57005723cc1aa4013803640cc00740098012004c00482fd1381002600d85b905fa0cbc0048f49095641644044009806e0d14025833b0056010c00f803d058a0114197800f0e220022025c01b1df6003a022c5571f52006a021c0031ff900ae001832f0b7200ac2ae80371e123a94021825d008a236c2f7871d0e5e3d5431b883a808b003c00d803700860bf477d88cc8087006c015832f0b723d4c309402b803616e417e800f005600dc819890d00862bd448040438036003c466891924ee1224527402b80360bf400f80f70232071403489a68037006c022802b003e024c980402b806e0c0407588cc803700ac00d81c707cd006e01589c7159625ac0298a3d14cd00462b0856300e5003e007801100360f9c87384890b8a010c8a68051009628cc3d68a308097004400d83e7001e010c244914d21060bf402540518022006c02a89c08097271429989c100ae270a007c04b00a2006c0318059134e046400740598036018c114805900d338944d9406385fa0166025801100a2006c4c5805902320bfc47340598022069c008804b00a23bc4518830514590146008801b00a2093c516405180a2010e02182fd002200c2028c011003601444c589c5065e213c4d940578b724c2a028c01100a2015617e8a2e80a3012c17e80111466468436f85bd0e121acc0088a21210a28c43618449034d012e008804580360f9a01fc0031d49004600889e700890046008803f00962b2c4b5805100a7000c68e40518036271c0e5889d14ce0dec04183dc808b012c01f801b138e2b2c546837d1dae072c022404f8ac6438a025c2b100364c02008c03f00222b3c1588ac8808b071c4b54011808a0c04022803f1596406401f896b0396006c63780110e0e1b7c555907b011d011600d803f138e0ac44e040438036003a01fc05b0912006c084803f0086269c4d98045138a106c3c589c0808b269c77889c1197e270a021c03f008601145528eb10aed01160848a86808716f401f8109008629e4022841d151501167788a8918c640644a94043807e0df401b80410e7e223442c82cb2336226a020c05b08da03fc3d5403f8212006c1148899077a2a8c2de82cf01fe00dc48c919b15862b041be8412806300dc473402b803e004200dc01b003e004400f802b006211c401b890c80630504018402b8282007c01591710027007c009403d83e60a6a018c01f005700dc4804017803e005a00dc0eb003e00dc9784017806e188a009c0371235004601b891e801f00dc466400d89de009c11f82db03d607b49034009870e14847114003800616fc2e085c3007a0a8a001c003002604bc007800d0bb600242c885c10b420d6402080c7177d00260098003001a005c0088009025e0d640208bbe802f004c9ea80028027004c5f1801700262d1c00185bf003614fa00bc00f002600345a380030bb6163c2c881e301b6005c00dc21d0055004e009800f000600342ed801b0062163c01f800f001a16fc2e08beb16922e945ee8bd104f2100402a857501a20e945e1838707a62d8c0be93e5020d00fe06d84d3085d00c600d8013001e00342df85c10bb6004401f85908023003c008401b801e028a009c01b0026003c00685db0b1e103c00185a10b3e16fc2e085c306b21e549068041072e01a40f28bc310a20da4291401b8006004c06d8f35002e0874018801b278d00c6001800d02620d640438be080570bdc5c1401b8026000c06d8f35002e00ac9d7821d003500ae00980030b7e)))) (q (q (q (ReplayFast.packedGroup 6 0xdc1059221016505e61be807a8063054c0e2801f035205e407d8215038a007c01890a706624b74037417982f208540e2801f006247440d5932700f506a60e2801f006208541ac829706aa0cd419b8329205206a40bc90a71e9206fc25585610ac601bc04780ff1e1a43e4996811282f300c40e2817906b20af45db8031042a071400f91d101f202841ac91a10ca60a5c063821f02ca086210fc1c5003e00c485390ba843306ac0f98254838b00c410a80eb02a600dc0e28118842b03f40bb821509b200e401e83ed0c8108560ec80fd00b207b40bb4031a6f203f49be8031044507b61ac803d01aa098c3b8416988ca01da0b1c65711ed049e98c842e8177024c22b408786f601ea037c4d900f6015c029806f0272103c1bd910c810b024c043408380ae020c03d808500de04e41bd910d081e1362042c083010a46bc108408580ae02ec14f8085016a176438e86811d42459c2ab8011046209440b18168810b0214093871d1d4205ee108916722d2158404782090015049e2ec867d024e3ce407d4127810605ec09380f9001a07b2093c127096a055a0b4c32f069d02168d78083868a02d4114819b010a087c2f785d90e3a05a4368862d0d8203f401b9003010208640418215095e415c859903f08da238407c42158ab608a4104808707ea0854268421980ae086405d421f816a08a402b80bb24ba04e2042c13f010a087c109c2090425087e96b8228843341a41144085816a08a40cd85ef0da204fc09c8085082a133a042c0850452055c9518efc842b024c951400989460022109c4a50011083e2538008841b12a40044209879a0022102c3cf0011053e0a78008840710fc00441ef88820022002c01f000906de0db81ee800f007c0034045815e01120ebc55903ad06ce12181b2826b4d9409a40578406015c1084203a3f61c1c101807b02f615641eb81390412161c87180fa840747ec38e8f550ab2080c008823104760c4407d420393ce00248fd807b01f210d42f78205040508262b085631f6e023a101c72f0405081e11482070962055a103c2110452106c771808f09ce081c00484390e81081e20d91fb0c22055a102c559047600449698d210e5e1b0410283c1092e04fc19183290bc50816119852b09ce0ca48d8808e84071c2c07d42018b7a01bc58f41ff859e16f43918eed03ef0b8c0f9c1cb00f507b62428382816300dc05841e9806e030a0f1c331018d07860dd88bb1222318c46541df865e01da0e3c1c70175074617e8150818b0bf4062413d8272072c09e41cf8186324405f41cd806e028a0e4c32f1935004e00993a080fb004c03e41c780264bd203dc01300f50046009801080df004c037416d802605b20e2c013039d070e0098326837b004c29741b9802615b20d9c01306e506b600987048357004c434408b8026022a0d4c0130559023e009808e834b004c6fc41a180264d320cec0131859066600988228327004c3cb410b8026042a0c8c0130541062e00993ee830f004c8e54185802649ba0bdc0130f6905e6009880482e3004c425416780262a0a0aec013157d056e00989f682b3004c5594157802626f20a8c01313c905260098a488287004c52a413d8026253a09cc013134504960098a5c8243004c508411f802629da08dc01314d50466009885e8227004c440411180262292083c0131161040e009899481f7004c4c140f9802626c207ac013124d03a6009877481cf004c3b740e38026256a070c01312f9037e009897081bb004c4a540d780262b62068c01313d503360098a06818f004c4f940c5802621f2061c01311bd03060098964817f004c48b40bb802624fa05bc013118502d600988748167004c46b40b1802623c2052c013112d028e009890a8143004c445409980262a8204ac6c11d42476c2f2409388720022011c0230add024644a88888113412c004408789420022042d18b0011020e0ac869480a326ac00f8904807342d48e8803f007200dc2904039a16a00fc1c391d112d21304121815f068a015c29f8dad014200f431986310bf218040288ced0182021401c802f1ba642e463640519d5a01441318c6d1ba6510c719407d808601f416f807b010611b42428059011201ec01b8359010e014c14b931511fa1ccc2f84089a43e2dec1be8de1249a3cb404a8008810f014c00d408385be020c0bb813d00a6034a041c83f0222487c041800916f6378404a8f2c810720fc088921f01fa16e439186af0ec901f616f807d01f2487c03d91cb0106014c5bd843308da4944796408380fa0cec07c84dd007a01f490f8b7b08e20df476f8e4280fb1e141aa8199032200f413384d880f7021c521807b012201f404183550f0a0ce401e407d80fa0024455808900f6280c2de90d080fb024c03e8090812702440438a4310861ea2048cab915aa01ec50180890b7a3242044c09313a901ee55c8087148601ec2198437153600241b78829014901ee0488ab900f600240448ad509621c8c7628f490ac20ca40ab89d5014a1d7c374407b80f622ac55c84b5013225dc0438a430e3a3acc7628f490d820f042b08329092604fc1918321046216bc2a5855714e2304c120407b810e290c03d92c123f602c402980a2816300240438a4315aa3dac9044091810e02445214099810e026452140a5a3f629c40448ad50ace2ae2044c0871486) (ReplayFast.packedGroup 6 0x1ec00d80750106064c045801b002247ec03a8ce900320572041c5ef0e5e030445a80de803300448fd801b011e020c00c408f802247ec03d80df011707340884083802247ec04380830ff20292043c7f90181020e00891fb010d012e3bf87c90095006e029801a80ff073c07a4071824a046c64880d0809f013c0ab401b802240a400d4019824a1fe408d40138026023c1d180190aae155403d80e70a6e10a40c98e71073204940ae837b03c9013e1148c9101f500667848008802f024c104866904120212009c01309da002421d917300f60dd404791490dbe00448fd87068027002421d836503aa013c1e582051c920614009901903261fd2009c365001210ec93481d5009e0f2c1028e49030a1e1c00c808f013e004c0c98e6f002e33c2009d0290025013e1e5800908521554784401b806e02cc05f80f5034216f43fc4017873206f2009c01301ce0044047807b006e05ac0a381ad01163162009c08f0022002480c820b00f6138427a86d9006e051c05980b7059e453c049925a802320a4004400b817212f2004c017001203e40ab843300f6014c09c847124a10026021800b001216f406f905b00fd002e0f98009003616f40088013077a02840b385770e4617bc3648eed0e5e4214920808f0ac2139c16782e3009e002c1e08e930411013e00d91a10d3e194c00482df002206cc08990072246094a009c01b0026029421980090b1204442de85770bde1afc3978029896238f2009c5bd01fe488a004c00900524744009804f00124744008857301ce00dc1ac835501d20ae419b8114809f0b7c0b64029801200c40278009006207fa009c0090052004c16f808323a201c2041c5bd05a21764335802900260b8c0f9804f81c6322c0604013803600240188012805300a400d85bd0bb219ac38486b305a201fc0418c91014a03fc0fb40298b7a004438e8f550bde1cbc027870b00520c42041c0111092059a03fc01b05be038c0d590790181006e021801a80e300dc0a38c8b0145006e03a807100fa01ec6ff808f0b7a1c1c36f84f509f216641be810b018e078c080801a80e301f403d81cb01c6307c06f4011806e0044004902900e200240089019002e028c03d820b02f20472038c0170012004480c896d0062053c059401781d60022008c053012e00248e880990b76047c38486b30bb219ac004801704220de400880cd00f6023408e867700622ffa008c075020e048c0ae400981e606e403f800900e2069c16f801080ff0bf4038c1a9001201c405a801f212501c6038807f020501c60388083006e007c64580be810701c400f85bb01e6020c2ec867d006e061c06190e326163a6479c8561011e08c40b0939503223e2a041c0fd208601c62dd8009010612ac0b140118316322c03b400980ea002416f8011243d00a611885b7011d00460798009005201c40c382fd0b7a052406e80b1024200440ba81be816343c403d4071830e03cc01480090b7a02c40a48071037e19f42b085631f6a3d7404740b185fa0022014c1d10013002403a80b101f5004638e81bf1eaa158400883108037155c10484e7001615442b082310d990026004830d0676061c079801b003e00dc05185590051006e00f8191058a2e5433a813f0eb5004611888448013040c0798211214e1c747aa8e99046217bc397832b01f200247a4870b0956004400d85571e59002608180f304520844853810d02f6002409c40f381e6487c0ce80f302a232940ab415185fa01ec0798103033205440ce90a70bde1c743978f55030e48347da823103d230d42a041e980f607040e582b701b906660798103008601ec03a8198829f082c0a7419d82f203cc90f4101821a0ef2079c01f006e18e40ce4029803e03a4080802901e616ec038867d037e0c442b0823123cd048e07f812283b73bdc8994143a2661ec474441138286076c0898686839b046c0c9912a810f021c77341c58abe0fd20d4c0f9003e07320ccc2cf05be16f417e872301ba062c77690e482e716642a0414f8b7a488a089c14301fe044a09ec22908360842022c103008a4b74041406f80f602349108210805b234417e88ea803701ec108871d1d4246c4047806f09ce00b407d80710cfa110c1e9803701663d6c188870b003604fc11885610206154c00483c102e50026853871d1eaa01d407d8f39027e04f4195843125ba002209ec0f9214e1c747aa807501f63ce409f8e9904621c8c35787070d3e3a848b391690ac2023c273855300f60f040a740b1803e07a203fc01f016101d60298059005a010c4a88198807b03ac103402da58200f4016807b0b7201fc03e8045865e040a01ec03d0aae00b403a81a9008a04f434684d8827b010c2698355063612e409e4045805a01d485780450d1a1364228835883531a3426b41758ac6023a0b9c5b9086a1c2435086b31e5a053e1c0886b02ea0f6a09ec17320c6136203fd20116f500b60a7803d027a07ac03f8e15064a151410781ef005901fe0a781eb027a16c416e820f00fe00b2070c0df083603820b1c5bb24d504f61018205041d048e219844c81cf014c07391d1003e023c03d8031024604f40708211011a41ec03e83590dc6041c14b8162827b023c3d6807a824704f409c82cf19bd039e03d81a9006e17c407382430b72023c1a28122835303ac047807b0062082c83d86e30cd6)) (q (ReplayFast.packedGroup 6 0x18e49ab4005800e0064002800f0742007c2398d170a75001e004800f0032004c00f800d0046065c0a0908901d600dc00b8f7700420e8400f80070a41008e0048141001a008c7cd8128804700240a080230c720e1a003c005000d008e00c8ebf000a003c00b801f211a14ec239401980120504006908901d600dc0078017003e3bc40028013032e42346dc801900423ebc1c380078426001c189402181d600dc0078017003e367403c8e411c8a131c47440198012003400981971de2050484480eb002e007c6dc803719c614844f780070425004e010800d803e00dc00980051bd6404400c800f002e04cc60d810f001a343c05c827100160a1414987fd1b4a364c6d381831ab2032420681af02aa367c01a8faf1b39006e4878c8b0779004e0098019803211b4002813a8033002400b801f006e0504075800f000a04cc07e810f0032243c34383bc8033007c00c905f1a6201da00cc1a703362152009c00f00c1003600f80bc800703ac001833a800f007c25a84af121d001600f800501b6001a002c01f1d5a336c00f8005000f3f0462d806c800b002400f80050c1e351a002c009000e050400f80eb09b6003400983bd006e0014238890e802703ac001833b003e004a006c00700ce02b405481370252009c7d24007801202b405780070282173409884891a8e00341748009091204c400f812f02823ab40758003067616c47f68055001e32c44138755006e215c42a885b08ca4d82007c00301d6007c007400d8012351c00f812f0b9a3ab405681f51ef201a47d785b11fda08341f980eb00060cec00f88270c96123c01b93390a4235c2003d3a90011000e004801f05aa000c003801905ce410c0068ead1f820504082813101b612748609129038a21e2006c00d0012410c00185d7025a008a006c0090032001c001801b0ba201cc14582d505ce410c02680192582414c00687f6803700641f4903c8033002400d80032086006401181310bad0066821812d0031008e003800301d6067c0118e0505ee352c1d68d508047000c075819f1e55006e00480032106002416a82e7208601340758cf9046a06d47d4400780120b5403485c50741000e004801f006e000c00d800702823bec29080231a71006e0018019a08604ac844818c800f001c00bc009003e183a003c009000e410c0758003000a0b54173804d033e007c00b8ebd1d8e02b498c85d3001203ac2e284bd0742209c8a8845f0756077c7204017800604ea003c00902820b54173801f236e21e2001c00905aa0b9c82185cd002e03ac0cf90e7090e04c409680190036000c87a83ad000e0bdc0348d3c800f01a46fb4003801203ac0cf82d505ce410c2e68017025a439c24380190006009468c8d891bee0bd46f480071de637746fd834d02d1009607582f705e634b403181268037302417b8c3a80330024821812d0262173416a82e7006e03ac0cf801f0032009417b82f5007a0ea460c8c39000e006c61b403d801217348218131025a03ac16a819f0032009417b82e7006e007c01e800700d2377c00d8d8a807b000c8a8402585aa0b9c075819f004a00d41d4803d00d2454201ec2d505ce03ac0cf800700d234446948d451a3609d428b8573024d009601b80eb003e300460182f3180e001c602801b869a338a00cc0090b9a0e941d9801900d2302a00cc0090b9a0bdc0348c3c802f114c0354013801e1322008cecf0013004c03a807b0b72002400b801100ae207402740118012004401b807500f616e400f81351456030c64880f4802f004c0088075030e01ec16f807d0031004e004801300f6004402181c7004a006c04981cb16f616e43918eed007a118c258803f05c603f405d801708da43a4796403f80f616e400980250e4616642cd86e8807b16e43918eed090a4df422a80fd06ea05cc1714025802201ec2dc8044803700440098b7b096a10dc02181c700f6031416781cb0b721c1c391809b1d8a40fc75786531dda0f042b084df05c6154c0b2826c80332dec2dc923b08c5004e0048011006e007c77a81171456030c0d28013012602ec9bf846d038641c407a4013817e0cfc08c40118012004402c836f14a1004600880190026006c0ab81590b7a043200dc0130032061400d8011004a16f46474025845204f423a93de802700640c280130036004406680fb0716056c20d847509961b542bb40198012005c01e8011004a0024049801b0852064c1f282010032012a01ec009002e00244a8802580f6004402b85bd0026006c012807103260dec8868ed7006e02040e0818900fd00967c68008802700f401f803d0026139c119879b0ac2075c0048075004a004402b85bd00123b140df81850652024c102901324b21f2201ec03d0105012e0ae87f901ad00f600d8009009616f401e404b8022012c047807a8097012c2d5801100360d142f7872f00f601bc7b1924108ea3bf43fc832902fe038420d831f02d605c4046823103fa0534754406f802201ec0ab80c103963b5c045837501fa0222025c011003601ec8fd8083011e1764335804b01fa01bc045841b010d012e008801323f6020c00480751e3a02241c284e7001a07c4025408b8036002403d85ad0079022638e800908b20224218808a811f002411480df0396494c2d68dc10e3a0dd407e859708b20224045c5b1030a0252041c01123f6) (ReplayFast.packedGroup 6 0x6403b401b8012001400a8487034e122423680030b8a006c941857c8037001403b84330035005600488f90012005400e80211c12007c2eb402185e60bdc7288d4d032a321200ec005003a069a00fc01f002a3a5410e82170436388463c8dd7048a38e200ec005003e005400e800300ee0e84736839913220b3c0108e7f0ae23e9c14980f0804300145228077086615940108e510046382417b936125f228e425584d48047001419d81b70cc500865ec85df06660bd41798331247239ec6a68e090d7242240cb8fc71d2a1c0c6bd868d1a1238840d880e5046d007e0028015003a00dc47685f10092158c7048e7f05ee0bcc6a68e51032a3e2200ac009000a000c00a85c52502439c2be847500ed005600a800500ee11c40d38475073240e451c4015800a01dc23881a7002a00740018bc909ba001423a8229147628dc51c86fb0ac60b3c270845d09fd00760028009006e000c77880770032453400e847508e215f481c81a6803b001403b88ed073239b475f801519c6398200cc009000a11b42438489034e10cc00c8a370037008425886ce803310cc1be91330d621aac3488e89000a008451c40178ba2002200acebf21d9004e1b780150026005c00c899903762a9c4db40198452006420a8037118d006611487f9006e220a00bc0090c1e004e00480130906005407b90e70b5211549be83751dba005c2078ca10956006400d899d0e4e268200dc417154e274a00cc99f082e275a00bc005002a006400b899113a20cbc2dc8f49240212ac0424017800a44bc4c7801713a5004e0048015090e45340fc84290452004c00cc00500ee26ec0dd8017865e323200ac0090d86002477880090b8a121c8738229085207e400c801388ea2f649b64007801a001c01b80031191001e0048007003e03dc2449281000a069c17e89af135a26ac1cc916909c21baa007c2fd00a1003600282fd034d001e00281a700064aea002c025002a004c003837d003a0024002800f00b611b44548ab700464702003c015002e001c006802523a2006c013800e802700348e88025000e006c0078013003a009e54e895918c62a6200ec015002f006c00785bd0836005c0158014802f31340dd4013802a005c004800f00b611b400982cf083d004e0048025000e006c002805b08da004c456801d0121004e004801b000a016c236841b0026229c6bb8890802f002400a800d23a2006c002800f00b611b4001801710ce052c00ec6b10d561b7c35b88d92292224200bc0090082003a00ac009001a005c0fe8007077a005402d846d00390096814800c804710cc01086aa803b322c3d5837d15590036004801b001e16f40a98037001a243c0dd801d18be17c200ec037001a006c001901903c100360048037000e006c007805b08da0074006890712ba17c480c890518c622e2006c01d006e001400680090d5610cc00e805b08da008635b8ea1005100760048037000e054c00d800f00b611b44918015077a10cc22586ab13362482006c009001e016c236800c803700248cd8ef1012e00248cd800f0b7a001c01b801d0036106c00987f911fd006e0048037002a466c003815300350076004800f2336001401b885d000e241407f8c8b122100560188005001e001c1a283bd01fe079a006d13323820df442e400580b2014c00b8429002a0d6402982cd002e3b2402c8037003a17c40028f0f0012016c001812d03ba1be401b815f048600344388ccd05ee329a00ec00906b200547648053059a000c01b815f000e016c1a2919b056608840ec827f025a0e8443f842518ea31f4010801d19dd00861d68cf3003b00bc01d401580b200541ac82b303da002402d8015004205dc096805900a600e41ac82b302be00dc003838708520d1400e402180120d6400a82b300410056004805306aa0d64143805b002a034c06c813102de029c8d54015801201641aa835900a600540a9802320e60a1c1638007070e057c1a28f1900be3e8401b801d8be21484002801c80470164029801708520d541ac8015000e0e1c00481d9002e466c0fe829702be003c2de805b068a09fc0968023004a009c01a803b198236cc6c188710396419411c403b9bda18640c08d4e804f31ec5fc8c2f181a30840c0803b1f8609246238e9505ee30fa012c345076600947d98bfb17e62fba012c6050c6a00943d08c24804b068c792817d181d008e0078345003a008c5fa8c2b18d6307401d8181098e3f0c0a281cb1aa9008e0118033005e3312011c0cb075a01942fd863500460e846d440238c323dd46a0401d98ce36ac69f801d1ba1005606a809d002a011c0e9402180b63ab40988176801f0024001800702a608a40119029001e26944dd8013136d003e004800302a608a40298023205203bc8cd800700b611b4010800f132e050c4cf400f8012000c0a982290042008c8cd800700b611b4012800f135d00960048153000608a420a80090006054c11480210046466c003805b08da12c46bb84cb03b626b2011c03700120084003805300b611b400188c71196232446891330d621b7c0118ef10c86234a011c009000e000c46481530452004c2f8402180a6000c003818f137d006601b88ca802f054c00440138012106c02d846d06fa4144675400f9926275a006c2c1187d001e0848008800b106c34240038006005c0098005211a))) (q (q (ReplayFast.packedGroup 4 0xec1ba840f09ba3afc00180491b5e0004848800b9fd239d2000ce37069a000473b800b1ce6131c0178023002a452471786d88017002c2b840019c6e103c20090d7002a009c26380011ce63bcc7254049809200aa026c3a5073200aa025c2290836275a024c4750452011417e802f008f1eb4011404585fa0052015c02b037600b4437803980560bf44db402d80560bf44dd40118022006c01c8d38803b00740154005800a00b2021c00501d90106002857c8013183c004403f800a012201ed14d001100ee94080088073173c004403589120022018c5c5001100be0028a388057001403b4029800a069a013c0050fb500960028a408047001451b4021800a28fa00fc0051489006e2998008802b001451d4013890e0022003c003002a006c17e8013065e007c0038228803f26949528c9a8027005417e80030025007601b8dfc803700140048015006e000c17e801b065e232c2388c9b0afa122487385c511a60e8400e401b802a0bf4001801f0042008c4dd84710035008e00a82fd00060cbc010802308e206ec4db837d0c89008e001801505fa0cbc0109171191a2742010d19b0011007e004801505fa000c77885350bae03dc2368229065e326c4db81fb037500761cc8e6c8037274c4eb89bb06fa050a00cc0370a4d0056002801b002a) (ReplayFast.packedGroup 3 0x40044015803a00541cc83a1008211d4258803f0066392c1798e00802b00dc0214007803200a2002c037000900060008007007a00548468f9f1ab9005626b803d0002001c0558053084d0006207803b007a000c00084dd002a007c114804505fa011a00fc015081e106c016839908ea12c40138033003e0d2401282f305ea138428186bd08d500ce77984cc804f0e846d7401f87420172000c40f007600f400184dd0002013400ac04b05fa002e00f841b005d0006001803d081e137401d837500923afc0fe8daf019e000400a8e4b02fe002c2848c710156088410d8e731baa38041ff803304fa055200ac1fd007a)) (q (ReplayFast.packedGroup 2 0xbf4025400b800211b40078011001600841be9034802312c44ae8399192a0092007c02f0d16008a006d2751db631da002c009002200140fe83bd0052003c0148003001a269496a92748023004c00040078062001400d8016800b0004009800108da000c003800525b20072004c035000300440008003002a) (q (ReplayFast.packedGroup 1 0xe4001837d005500060048059000a001c001800b049e002c000846d0962003c1cc800c801f0004236800f15b6106c0e4400f800211b4001837d206a) (ReplayFast.packedGroup 0 0xe001402c80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27563 : (runProg 6 (evenMask 217) (s27563,get4 s27563 0) p27563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h110 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z972 28),(R Z5572 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1987 7),(R Z6749 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩,⟨⟨Z247,Z5010,Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5758 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2259 36),(R Z6879 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3619,(R Z7846 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R Z461 u12 12),Z5149,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z6014,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z7105 u52 52),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3833⟩,⟨⟨(R u7 Z714 7),Z5333,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z6430,Z1729,Z1729⟩,⟨Z2911,Z7396,Z2911,Z2911⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R Z5617 u107 107),Z1009,Z1009⟩,⟨Z2070,(R Z6788 u80 80),Z2070,Z2070⟩,⟨Z3446,Z7678,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z304 7),Z5037,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1200,Z5786,Z1200,Z1200⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6899 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3677⟩,⟨⟨Z491,(R Z5172 u114 114),Z491,Z491⟩,⟨(R (R Z1496 u94 94) u125 125),Z6082,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2659,Z7224,Z2659,Z2659⟩,Z3875⟩,⟨⟨(R Z781 u12 12),Z5370,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6518,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),(R Z7456 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4687 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z5640 u114 114),Z1070,Z1070⟩,⟨(R u121 Z2128 121),Z6814,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3503,Z7771,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z336 7),Z5068,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1228,(R Z5817 u114 114),Z1228,Z1228⟩,⟨Z2454,(R Z6941 u80 80),Z2454,Z2454⟩,Z3733⟩,⟨⟨Z609,Z5222,Z609,Z609⟩,⟨(R (R Z1604 u91 91) u127 127),Z6202,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u117 Z2748 117),Z7269,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4096⟩,⟨⟨Z864,(R Z5391 u114 114),Z864,Z864⟩,⟨Z1871,Z6618,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7499 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4414⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R Z5726 u114 114),Z1115,Z1115⟩,⟨Z2196,(R Z6854 u52 52),Z2196,Z2196⟩,⟨Z3550,Z7808,Z3550,Z3550⟩⟩,⟨⟨Z387,Z5116,Z387,Z387⟩,⟨(R u28 Z1302 28),Z5866,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u57 Z2509 57),Z7003,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨Z653,(R Z5280 u107 107),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z6338 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z7330 u52 52),Z2825,Z2825⟩,Z4163⟩,⟨⟨(R Z914 u114 114),(R Z5515 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1953,Z6690,Z1953,Z1953⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7583,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4594 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z978 28),Z5598,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1995 7),Z6756,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3382,Z7623,Z3382,Z3382⟩⟩,⟨⟨Z270,Z5018,Z270,Z270⟩,⟨(R u71 Z1165 71),Z5763,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),(R Z6886 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3647⟩,⟨⟨Z472,Z5154,Z472,Z472⟩,⟨(R u28 Z1407 28),Z6030,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2642,Z7163,Z2642,Z2642⟩,Z3840⟩,⟨⟨(R u7 Z722 7),(R Z5343 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),Z6457,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2920,(R Z7415 u80 80),Z2920,Z2920⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4655,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1018 u92 92),(R Z5622 u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6795,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3455,Z7701,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z318 71),(R Z5044 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,(R Z5793 u107 107),Z1206,Z1206⟩,⟨(R Z2347 u125 125),(R Z6917 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3696⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5178 u114 114),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1553,(R Z6110 u80 80),Z1553,Z1553⟩,⟨Z2663,Z7241,Z2663,Z2663⟩,Z3879⟩,⟨⟨Z811,Z5375,Z811,Z811⟩,⟨(R u36 Z1822 36),Z6569,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2956 121),(R Z7461 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5650,Z1082,Z1082⟩,⟨(R Z2157 u46 46),Z6831,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3519,Z7777,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z340 7),Z5078,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,(R Z5825 u114 114),Z1232,Z1232⟩,⟨Z2472,(R Z6957 u52 52),Z2472,Z2472⟩,Z3739⟩,⟨⟨Z629,Z5244,Z629,Z629⟩,⟨(R u28 Z1612 28),(R Z6226 u52 52),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u117 Z2764 117),Z7275,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4123⟩,⟨⟨Z879,(R Z5397 u114 114),Z879,Z879⟩,⟨(R Z1897 u53 53),Z6633,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3071,(R Z7520 u52 52),Z3071,Z3071⟩,Z4430⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4935,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1124 u94 94),(R Z5732 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2212 u59 59),Z6859,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3569,Z7818,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z415 65),Z5120,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5966,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),(R Z7007 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3787⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5289,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6366,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2848 u53 53),Z7342,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4170⟩,⟨⟨(R u27 Z922 27),(R Z5533 u107 107),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1962,Z6706,Z1962,Z1962⟩,⟨Z3323,Z7597,Z3323,Z3323⟩,(R Z4530 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4603 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z987 28),Z5606,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z2035 36),(R Z6762 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3388,(R Z7628 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z289,(R (R Z5023 u107 107) u114 114),Z289,Z289⟩,⟨(R u71 Z1172 71),Z5769,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6890,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3656⟩,⟨⟨(R u76 Z479 76),(R (R Z5159 u107 107) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6046,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2647,(R Z7195 u80 80),Z2647,Z2647⟩,Z3860⟩,⟨⟨(R u71 Z745 71),Z5347,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6478,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2928 u128 128),(R Z7425 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4667,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5627,Z1023,Z1023⟩,⟨Z2083,Z6802,Z2083,Z2083⟩,⟨Z3470,Z7707,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z324 71),Z5054,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,(R Z5799 u107 107),Z1217,Z1217⟩,⟨(R u63 Z2407 63),Z6923,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3712⟩,⟨⟨(R u76 Z587 76),Z5185,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6142,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2699,Z7259,Z2699,Z2699⟩,Z3883⟩,⟨⟨(R u1 Z830 1),Z5380,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1829 36),Z6578,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2963 121),(R (R Z7472 u52 52) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4905,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5712,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2164,Z6836,Z2164,Z2164⟩,⟨Z3530,Z7787,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z344 7),(R Z5082 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z5838 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6969 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z641,(R Z5268 u107 107),Z641,Z641⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z6294 u80 80),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7285 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4128⟩,⟨⟨Z892,(R Z5403 u114 114),Z892,Z892⟩,⟨(R Z1919 u103 103),(R Z6646 u52 52),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7541,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5741 u114 114),Z1129,Z1129⟩,⟨(R u36 Z2244 36),Z6865,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3583,(R Z7825 u52 52),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z424 65),Z5125,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5982,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2570,Z7028,Z2570,Z2570⟩,Z3824⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5296,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z6382,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7362,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4182⟩,⟨⟨Z956,(R Z5545 u114 114),Z956,Z956⟩,⟨(R Z1971 u110 110),Z6715,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3335,Z7602,Z3335,Z3335⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4615 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z5611 u114 114),Z1002,Z1002⟩,⟨Z2044,(R Z6780 u80 80),Z2044,Z2044⟩,⟨Z3422,Z7655,Z3422,Z3422⟩⟩,⟨⟨Z294,Z5029,Z294,Z294⟩,⟨Z1189,(R Z5776 u114 114),Z1189,Z1189⟩,⟨(R Z2321 u61 61),Z6895,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3668⟩,⟨⟨Z483,Z5165,Z483,Z483⟩,⟨(R Z1473 u61 61),Z6066,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2655,Z7219,Z2655,Z2655⟩,Z3866⟩,⟨⟨(R u71 Z751 71),(R Z5364 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1773 36),Z6502,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2946 57),(R Z7441 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4681 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1056 117),Z5633,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2115 121),Z6809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3495,Z7723,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z330 71),Z5063,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R (R Z5805 u107 107) u114 114),Z1222,Z1222⟩,⟨(R (R Z2449 u103 103) u107 107),Z6929,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3718⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5199 u107 107),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1600 u91 91),Z6178,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2714 u114 114),(R Z7263 u52 52),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z4051⟩,⟨⟨(R u65 Z851 65),(R Z5385 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z6594 u52 52),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7484 u52 52) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5720 u107 107),Z1105,Z1105⟩,⟨(R Z2187 u110 110),Z6849,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3545,(R Z7794 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z366 71),Z5102,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5850,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6978,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3775⟩,⟨⟨Z649,Z5274,Z649,Z649⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z6318 u80 80),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7298 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4146⟩,⟨⟨Z907,Z5410,Z907,Z907⟩,⟨(R (R Z1948 u46 46) u54 54),Z6673,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7564 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4450⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4972,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5753 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2250 36),Z6874,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3594,Z7834,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z431 65),(R Z5142 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1358 27),Z5998,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7064,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3829⟩,⟨⟨Z705,Z5304,Z705,Z705⟩,⟨(R u36 Z1723 36),Z6406,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7375 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4199⟩,⟨⟨(R Z968 u91 91),(R Z5566 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1976 u110 110),Z6726,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3353,Z7607,Z3353,Z3353⟩,(R Z4568 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4583,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R Z5575 u114 114),Z973,Z973⟩,⟨(R u7 Z1990 7),Z6751,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3375,Z7615,Z3375,Z3375⟩⟩,⟨⟨Z267,(R Z5012 u107 107),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5759 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2280,(R Z6881 u52 52),Z2280,Z2280⟩,⟨Z3620,Z7847,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z467 76),Z5150,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z6018,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R Z2637 u52 52) u59 59),(R Z7126 u52 52),(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,Z3835⟩,⟨⟨(R u7 Z716 7),Z5338,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z6434,Z1743,Z1743⟩,⟨Z2914,(R Z7406 u80 80),Z2914,Z2914⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4650 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1012,(R Z5618 u107 107),Z1012,Z1012⟩,⟨Z2071,(R Z6789 u80 80),Z2071,Z2071⟩,⟨Z3449,Z7697,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z308 7),Z5039,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1201,(R Z5789 u107 107),Z1201,Z1201⟩,⟨(R (R Z2344 u110 110) u125 125),Z6900,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3679⟩,⟨⟨Z493,Z5173,Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),Z6086,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2660,(R Z7225 u52 52),Z2660,Z2660⟩,Z3876⟩,⟨⟨Z782,Z5371,Z782,Z782⟩,⟨(R (R Z1817 u103 103) u107 107),Z6522,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2952 121),(R Z7457 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4688 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5641 u114 114),Z1076,Z1076⟩,⟨Z2136,Z6815,Z2136,Z2136⟩,⟨Z3505,Z7772,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z337 7),Z5071,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1229,Z5818,Z1229,Z1229⟩,⟨Z2459,(R Z6942 u80 80),Z2459,Z2459⟩,Z3735⟩,⟨⟨Z625,Z5230,Z625,Z625⟩,⟨(R (R Z1605 u91 91) u127 127),Z6206,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u117 Z2751 117),(R Z7270 u52 52),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4103⟩,⟨⟨Z873,Z5392,Z873,Z873⟩,⟨Z1893,(R Z6622 u52 52),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7508,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4415⟩⟩,⟨⟨⟨Z141,Z4930,Z141,Z141⟩,⟨Z1118,Z5727,Z1118,Z1118⟩,⟨Z2198,Z6856,Z2198,Z2198⟩,⟨Z3564,Z7809,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z389 1),Z5117,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1313 u30 30),Z5954,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u57 Z2515 57),Z7004,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3783⟩,⟨⟨Z654,(R Z5282 u107 107),Z654,Z654⟩,⟨(R u65 Z1689 65),(R (R Z6342 u52 52) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2830 63),Z7334,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4165 u114 114)⟩,⟨⟨(R Z915 u114 114),Z5516,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1954,(R Z6694 u52 52),Z1954,Z1954⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7584,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4595 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z981 28),(R Z5599 u107 107),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),Z6757,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3384,Z7624,Z3384,Z3384⟩⟩,⟨⟨Z286,Z5019,Z286,Z286⟩,⟨(R u71 Z1167 71),Z5765,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6887,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3649⟩,⟨⟨Z476,Z5155,Z476,Z476⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6037,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2644,(R Z7173 u80 80),Z2644,Z2644⟩,Z3854⟩,⟨⟨(R u7 Z723 7),Z5344,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6462,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2923,(R Z7416 u80 80),Z2923,Z2923⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4662,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1020 u92 92),(R Z5623 u107 107),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6798,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3456,Z7702,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z319 71),(R Z5045 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1207,(R Z5794 u107 107),Z1207,Z1207⟩,⟨Z2401,Z6919,Z2401,Z2401⟩,Z3707⟩,⟨⟨(R u76 Z574 76),(R Z5180 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u27 Z1554 27),Z6122,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2664,(R Z7246 u52 52),Z2664,Z2664⟩,Z3880⟩,⟨⟨(R u1 Z814 1),(R Z5376 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1823 36),Z6570,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2957 121),(R Z7463 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4295⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5708 u107 107),Z1088,Z1088⟩,⟨(R Z2159 u46 46),Z6832,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3522,Z7778,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z341 7),(R Z5079 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1233,(R Z5826 u114 114),Z1233,Z1233⟩,⟨(R (R Z2475 u46 46) u64 64),Z6959,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3741⟩,⟨⟨Z631,Z5245,Z631,Z631⟩,⟨Z1614,Z6246,Z1614,Z1614⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7276 u52 52),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4124⟩,⟨⟨Z882,Z5398,Z882,Z882⟩,⟨(R u117 Z1903 117),Z6634,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),Z7534,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩,Z4431⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4939,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1126 u94 94),Z5736,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2214 u59 59),Z6860,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3570,Z7820,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z418 65),(R Z5121 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R Z5970 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2548 121),Z7011,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5290,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2852 117),Z7348,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4178⟩,⟨⟨(R u27 Z926 27),Z5540,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1963,(R Z6710 u52 52),Z1963,Z1963⟩,⟨Z3326,Z7598,Z3326,Z3326⟩,(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4610 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R Z5608 u107 107),Z997,Z997⟩,⟨Z2038,Z6763,Z2038,Z2038⟩,⟨Z3390,(R Z7630 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z290,(R Z5024 u107 107),Z290,Z290⟩,⟨(R u71 Z1174 71),Z5771,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6892,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3658⟩,⟨⟨(R u76 Z480 76),(R Z5160 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6050,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2649,Z7207,Z2649,Z2649⟩,Z3861⟩,⟨⟨(R u71 Z746 71),Z5349,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z6486 u52 52),Z1765,Z1765⟩,⟨(R Z2929 u128 128),(R Z7435 u80 80),(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,Z5629,Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z6803,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3471,(R Z7710 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z325 71),Z5057,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1219,(R Z5800 u107 107),Z1219,Z1219⟩,⟨(R u63 Z2409 63),Z6926,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3713⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5190,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6150,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2701,Z7260,Z2701,Z2701⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R Z5382 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1831 36),Z6582,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7480 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5714,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2177,(R Z6837 u52 52),Z2177,Z2177⟩,⟨Z3531,Z7788,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z361 71),Z5083,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5840 u114 114),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2485,Z6973,Z2485,Z2485⟩,Z3760⟩,⟨⟨Z644,Z5269,Z644,Z644⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6298 u80 80),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7287,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4135⟩,⟨⟨Z895,(R Z5405 u114 114),Z895,Z895⟩,⟨Z1924,Z6650,Z1924,Z1924⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7544 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4947,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5744,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6866,Z2245,Z2245⟩,⟨Z3585,Z7827,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z427 65),Z5138,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5986,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7029 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3826⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5298 u114 114),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1706,Z6386,Z1706,Z1706⟩,⟨Z2878,Z7365,Z2878,Z2878⟩,Z4183⟩,⟨⟨(R Z964 u91 91),Z5549,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1972 u110 110),Z6718,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3341,(R Z7603 u52 52),Z3341,Z3341⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4623,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z5612,Z1003,Z1003⟩,⟨(R u36 Z2047 36),(R Z6784 u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3425,Z7656,Z3425,Z3425⟩⟩,⟨⟨Z295,Z5031,Z295,Z295⟩,⟨Z1193,(R Z5777 u114 114),Z1193,Z1193⟩,⟨Z2334,Z6896,Z2334,Z2334⟩,Z3670⟩,⟨⟨Z484,(R Z5166 u114 114),Z484,Z484⟩,⟨Z1485,Z6070,Z1485,Z1485⟩,⟨Z2656,Z7220,Z2656,Z2656⟩,Z3868⟩,⟨⟨Z774,Z5366,Z774,Z774⟩,⟨Z1791,Z6506,Z1791,Z1791⟩,⟨(R u57 Z2947 57),(R (R Z7442 u52 52) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4682 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1058 117),Z5635,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2117 121),Z6810,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7728 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5064 u107 107),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1223,(R Z5808 u107 107),Z1223,Z1223⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6930 u52 52),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3719⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5201,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6182,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7264,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4059⟩,⟨⟨(R u65 Z853 65),(R Z5387 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6602,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7490,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z5722 u107 107),Z1108,Z1108⟩,⟨(R Z2188 u110 110),Z6851,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3546,Z7798,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z367 71),Z5107,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5854 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6988,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3776⟩,⟨⟨Z650,Z5275,Z650,Z650⟩,⟨Z1659,(R Z6322 u80 80),Z1659,Z1659⟩,⟨(R u126 Z2812 126),(R Z7302 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4150⟩,⟨⟨Z911,Z5415,Z911,Z911⟩,⟨(R (R Z1949 u46 46) u54 54),Z6674,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),Z7579,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4457⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4984,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5754 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2253 36),Z6875,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3595,Z7843,Z3595,Z3595⟩⟩,⟨⟨Z436,Z5143,Z436,Z436⟩,⟨(R (R u27 Z1367 27) u59 59),Z6002,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2613,(R Z7073 u80 80),Z2613,Z2613⟩,Z3830⟩,⟨⟨(R u7 Z707 7),Z5305,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1724 36),Z6414,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7388,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4203⟩,⟨⟨(R Z969 u91 91),Z5567,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1981 7),(R Z6729 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3355,Z7609,Z3355,Z3355⟩,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4584,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z975 28),Z5579,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1992 7),Z6753,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3376,(R Z7616 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z268,Z5014,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5761,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2281 76),Z6884,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3644,(R Z7849 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z469 76),(R Z5151 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z6022 u52 52),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R Z2638 u52 52) u59 59),Z7142,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,Z3837⟩,⟨⟨(R u7 Z719 7),Z5341,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z6442 u52 52),Z1756,Z1756⟩,⟨Z2916,(R (R Z7409 u52 52) u80 80),Z2916,Z2916⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4651 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1015,(R (R Z5619 u107 107) u114 114),Z1015,Z1015⟩,⟨Z2072,(R (R Z6791 u52 52) u80 80),Z2072,Z2072⟩,⟨Z3451,Z7698,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z316 7),Z5040,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R (R Z5790 u107 107) u114 114),Z1203,Z1203⟩,⟨(R (R Z2345 u110 110) u125 125),Z6909,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3689⟩,⟨⟨(R u27 Z509 27),Z5175,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6094 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2661,Z7226,Z2661,Z2661⟩,Z3877⟩,⟨⟨(R Z783 u12 12),(R Z5373 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1819 36),(R Z6526 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2953 121),(R Z7458 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4698,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5644,Z1077,Z1077⟩,⟨Z2145,(R Z6816 u52 52),Z2145,Z2145⟩,⟨Z3506,Z7773,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z338 7),Z5075,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1230,Z5820,Z1230,Z1230⟩,⟨Z2461,Z6951,Z2461,Z2461⟩,Z3737⟩,⟨⟨Z626,Z5237,Z626,Z626⟩,⟨Z1606,Z6214,Z1606,Z1606⟩,⟨(R u117 Z2755 117),Z7273,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4115⟩,⟨⟨Z875,Z5394,Z875,Z875⟩,⟨(R Z1894 u53 53),Z6626,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z3046 121),Z7518,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4416⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4931 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1121,Z5729,Z1121,Z1121⟩,⟨Z2207,Z6857,Z2207,Z2207⟩,⟨Z3566,(R Z7810 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z392 1),(R Z5118 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5958,Z1322,Z1322⟩,⟨(R u57 Z2516 57),Z7005,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3784⟩,⟨⟨Z657,(R Z5283 u107 107),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2834 63),Z7338,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4166 u114 114)⟩,⟨⟨(R Z916 u114 114),Z5519,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1956,Z6698,Z1956,Z1956⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7585,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4598 u107 107) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z5600,Z982,Z982⟩,⟨(R u7 Z1997 7),Z6759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3385,(R Z7625 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z287,(R Z5021 u107 107),Z287,Z287⟩,⟨(R u71 Z1169 71),Z5766,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,Z3651⟩,⟨⟨(R u76 Z477 76),(R Z5157 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1447,Z6038,Z1447,Z1447⟩,⟨Z2645,Z7179,Z2645,Z2645⟩,Z3858⟩,⟨⟨(R u7 Z725 7),Z5345,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6466,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2925 u128 128),(R Z7419 u80 80),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1021 u92 92),Z5625,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2079 u100 100) u103 103),Z6799,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3458,(R Z7703 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z320 71),Z5048,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R (R Z5796 u107 107) u114 114),Z1210,Z1210⟩,⟨Z2402,Z6920,Z2402,Z2402⟩,Z3708⟩,⟨⟨(R u76 Z576 76),(R Z5181 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1557 63),Z6126,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2665,Z7257,Z2665,Z2665⟩,Z3881⟩,⟨⟨(R u1 Z817 1),Z5377,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1825 36),Z6574,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2961 121),(R (R Z7466 u52 52) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4723,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5709,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2161 u46 46),Z6834,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3527,Z7779,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z342 7),Z5080,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1234,Z5830,Z1234,Z1234⟩,⟨(R (R Z2477 u46 46) u64 64),Z6966,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z632,Z5263,Z632,Z632⟩,⟨(R u28 Z1623 28),Z6262,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7283,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4126⟩,⟨⟨Z884,Z5400,Z884,Z884⟩,⟨(R u117 Z1905 117),Z6638,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3105,Z7535,Z3105,Z3105⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4942,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1127 u94 94),(R Z5738 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,(R Z6861 u52 52),Z2242,Z2242⟩,⟨Z3574,Z7823,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z421 65),Z5122,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5974,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7014 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3791⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5292 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2855 117),Z7350,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4179⟩,⟨⟨Z940,(R Z5542 u107 107),Z940,Z940⟩,⟨Z1966,Z6713,Z1966,Z1966⟩,⟨Z3328,Z7599,Z3328,Z3328⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4611 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5609,Z999,Z999⟩,⟨(R u36 Z2041 36),(R Z6764 u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3413,Z7639,Z3413,Z3413⟩⟩,⟨⟨Z291,(R Z5026 u107 107),Z291,Z291⟩,⟨(R u71 Z1175 71),Z5772,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6893,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R u76 Z481 76),(R Z5162 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6054,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2651,(R Z7213 u52 52),Z2651,Z2651⟩,Z3862⟩,⟨⟨(R u71 Z748 71),Z5350,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1767 36),Z6497,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2930 u128 128),(R Z7437 u80 80),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4271⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4674 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),Z5630,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2089 57),(R Z6804 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3472,Z7713,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z327 71),Z5060,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1220,(R (R Z5802 u107 107) u114 114),Z1220,Z1220⟩,⟨(R u63 Z2413 63),Z6927,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3715⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5195,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1581,(R Z6162 u52 52),Z1581,Z1581⟩,⟨Z2710,Z7261,Z2710,Z2710⟩,Z3885⟩,⟨⟨(R u65 Z843 65),(R Z5383 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1833 36),Z6585,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2965,(R (R Z7481 u52 52) u80 80),Z2965,Z2965⟩,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5715,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2183 u110 110),Z6838,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3533,(R Z7789 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z363 71),Z5085,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),(R Z5841 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6975,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3762⟩,⟨⟨Z646,Z5270,Z646,Z646⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z6306 u80 80),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7288 u52 52),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4138⟩,⟨⟨Z901,(R Z5406 u114 114),Z901,Z901⟩,⟨Z1937,Z6654,Z1937,Z1937⟩,⟨(R Z3121 u92 92),Z7548,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4950,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5745,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2247 36),(R Z6867 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3589,(R Z7828 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z428 65),Z5140,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5993,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7031,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3827⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5300 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨Z2888,Z7366,Z2888,Z2888⟩,Z4184⟩,⟨⟨Z966,(R Z5552 u107 107),Z966,Z966⟩,⟨(R Z1974 u110 110),Z6723,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3351,Z7604,Z3351,Z3351⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4631,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,Z5614,Z1006,Z1006⟩,⟨(R u36 Z2048 36),(R Z6785 u80 80),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3427,Z7657,Z3427,Z3427⟩⟩,⟨⟨Z296,Z5034,Z296,Z296⟩,⟨Z1195,Z5780,Z1195,Z1195⟩,⟨Z2336,Z6897,Z2336,Z2336⟩,Z3674⟩,⟨⟨Z485,Z5169,Z485,Z485⟩,⟨Z1487,Z6074,Z1487,Z1487⟩,⟨Z2657,Z7221,Z2657,Z2657⟩,Z3873⟩,⟨⟨(R Z779 u12 12),(R Z5367 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6510,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7453 u80 80),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4683 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1064 117),Z5636,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2119 121),Z6811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,(R Z7730 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z334,Z5065,Z334,Z334⟩,⟨Z1225,(R Z5809 u107 107),Z1225,Z1225⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6937 u80 80),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,Z3721⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5203,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6190,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7265,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4071⟩,⟨⟨(R u65 Z854 65),(R Z5388 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u36 Z1843 36) u52 52),Z6610,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7493,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4915 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R Z5723 u107 107),Z1109,Z1109⟩,⟨Z2190,Z6852,Z2190,Z2190⟩,⟨Z3547,Z7799,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z370 71),Z5108,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R Z5855 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z6990 u52 52),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3778⟩,⟨⟨Z651,(R Z5278 u107 107),Z651,Z651⟩,⟨(R u1 Z1663 1),(R Z6330 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2813 126),(R Z7303 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4154 u107 107)⟩,⟨⟨(R Z912 u114 114),Z5511,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6682 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7580,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,Z4458⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4989,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5755 u107 107) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R Z6876 u52 52),Z2254,Z2254⟩,⟨Z3596,(R Z7844 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z440,Z5146,Z440,Z440⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6006,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2632,(R Z7078 u80 80),Z2632,Z2632⟩,Z3831⟩,⟨⟨(R u7 Z710 7),Z5310,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1726 36),Z6418,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7389,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4211⟩,⟨⟨Z970,Z5569,Z970,Z970⟩,⟨(R u7 Z1984 7),(R Z6746 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3357,(R Z7610 u52 52),Z3357,Z3357⟩,Z4571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4590 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,Z5584,Z976,Z976⟩,⟨(R u7 Z1993 7),Z6755,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3380,Z7617,Z3380,Z3380⟩⟩,⟨⟨Z269,(R Z5015 u114 114),Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5762 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2284 76),Z6885,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3645,(R Z7851 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z470 76),Z5152,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6026,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R Z2639 u59 59),Z7154,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3839⟩,⟨⟨(R u7 Z720 7),Z5342,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6446,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2917,(R Z7414 u80 80),Z2917,Z2917⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1017 u92 92),(R Z5620 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2076,Z6793,Z2076,Z2076⟩,⟨Z3452,Z7699,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z317 7),(R Z5042 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,(R Z5791 u107 107),Z1205,Z1205⟩,⟨(R (R Z2346 u110 110) u125 125),Z6912,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3690⟩,⟨⟨(R Z515 u12 12),Z5176,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1499 u125 125),Z6102,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2662,Z7239,Z2662,Z2662⟩,Z3878⟩,⟨⟨(R Z784 u12 12),Z5374,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1820 36),Z6530,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2955 121),(R Z7460 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5645,Z1079,Z1079⟩,⟨Z2151,Z6824,Z2151,Z2151⟩,⟨Z3517,(R Z7774 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z339 7),Z5077,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1231,Z5821,Z1231,Z1231⟩,⟨Z2463,Z6955,Z2463,Z2463⟩,Z3738⟩,⟨⟨Z628,Z5239,Z628,Z628⟩,⟨(R u28 Z1611 28),Z6218,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u117 Z2761 117),Z7274,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4116⟩,⟨⟨Z877,Z5395,Z877,Z877⟩,⟨(R Z1896 u53 53),Z6630,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7519,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,Z4427⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4932,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1123 u94 94),Z5730,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2210 u59 59),Z6858,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3568,(R Z7813 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z398 1),Z5119,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5962,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7006,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3786⟩,⟨⟨Z663,Z5287,Z663,Z663⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2843 63),Z7340,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4167 u114 114)⟩,⟨⟨Z917,Z5532,Z917,Z917⟩,⟨Z1957,(R Z6702 u52 52),Z1957,Z1957⟩,⟨Z3319,(R Z7586 u52 52),Z3319,Z3319⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4602 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z984 28),Z5605,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,Z6761,Z2030,Z2030⟩,⟨Z3386,Z7627,Z3386,Z3386⟩⟩,⟨⟨Z288,(R Z5022 u107 107),Z288,Z288⟩,⟨(R u71 Z1171 71),(R Z5768 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,Z3653⟩,⟨⟨(R u76 Z478 76),(R Z5158 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1461,(R Z6042 u80 80),Z1461,Z1461⟩,⟨Z2646,(R Z7193 u80 80),Z2646,Z2646⟩,Z3859⟩,⟨⟨(R u71 Z742 71),(R Z5346 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u114 114),Z6474,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2926 u128 128),(R (R Z7421 u52 52) u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4259⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1022 u92 92),(R Z5626 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6801,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3469,Z7705,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z321 71),Z5049,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1213,(R Z5797 u107 107),Z1213,Z1213⟩,⟨(R u63 Z2404 63),Z6921,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3710⟩,⟨⟨(R u76 Z581 76),Z5184,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6138,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2697,Z7258,Z2697,Z2697⟩,Z3882⟩,⟨⟨(R u1 Z823 1),Z5379,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1827 36),Z6577,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2962 121),(R Z7470 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4904,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1099 u54 54),Z5710,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2162 u46 46),Z6835,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3528,(R Z7780 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z343 7),Z5081,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5835,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6967,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3758⟩,⟨⟨Z635,Z5266,Z635,Z635⟩,⟨(R (R Z1630 u30 30) u64 64),Z6270,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7284,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4127⟩,⟨⟨Z885,Z5401,Z885,Z885⟩,⟨(R u117 Z1914 117),Z6642,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z3118 u128 128),(R Z7537 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨Z194,Z4945,Z194,Z194⟩,⟨(R Z1128 u94 94),(R Z5740 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,Z6864,Z2243,Z2243⟩,⟨Z3575,Z7824,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z422 65),Z5124,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5978,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7017,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3823⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5293,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),Z6378,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2864 117),(R Z7351 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4181⟩,⟨⟨Z944,Z5543,Z944,Z944⟩,⟨Z1969,Z6714,Z1969,Z1969⟩,⟨Z3331,Z7601,Z3331,Z3331⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4614 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,Z5610,Z1000,Z1000⟩,⟨(R u36 Z2042 36),(R Z6777 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3415,Z7654,Z3415,Z3415⟩⟩,⟨⟨Z293,(R Z5027 u107 107),Z293,Z293⟩,⟨Z1182,(R Z5774 u114 114),Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),Z6894,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R u76 Z482 76),(R Z5163 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6058,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2652,Z7218,Z2652,Z2652⟩,Z3863⟩,⟨⟨(R u71 Z749 71),Z5363,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1771 36),Z6498,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z2945 57),(R Z7440 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4675 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R Z5632 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2095 57),Z6807,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3473,Z7714,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z328 71),Z5062,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1221,(R (R Z5804 u107 107) u114 114),Z1221,Z1221⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6928,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,Z3716⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5198,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1582,(R Z6174 u80 80),Z1582,Z1582⟩,⟨(R (R Z2713 u100 100) u114 114),Z7262,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3886⟩,⟨⟨(R u65 Z849 65),(R (R Z5384 u107 107) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1836 36),Z6589,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7483 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4370⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4912 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5717 u107 107),Z1103,Z1103⟩,⟨(R Z2185 u110 110),Z6848,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3534,Z7791,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z364 71),Z5086,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z5845,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6976,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3763⟩,⟨⟨Z647,Z5272,Z647,Z647⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6314 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7295 u80 80),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4139⟩,⟨⟨Z904,Z5409,Z904,Z904⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6666 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7557,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4966,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5750,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z6868,Z2248,Z2248⟩,⟨Z3591,Z7829,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z430 65),Z5141,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5994,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R Z2585 u54 54),Z7059,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3828⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5301 u114 114),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u36 Z1715 36),(R Z6394 u52 52),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7367,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4191⟩,⟨⟨(R Z967 u91 91),(R Z5557 u107 107),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1975 u110 110),Z6724,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3352,Z7605,Z3352,Z3352⟩,(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4643,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,Z5615,Z1008,Z1008⟩,⟨Z2054,(R Z6786 u80 80),Z2054,Z2054⟩,⟨Z3443,(R Z7658 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z298,(R Z5036 u114 114),Z298,Z298⟩,⟨Z1197,Z5781,Z1197,Z1197⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,Z3675⟩,⟨⟨Z486,Z5170,Z486,Z486⟩,⟨(R (R Z1495 u94 94) u125 125),Z6081,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2658,Z7223,Z2658,Z2658⟩,Z3874⟩,⟨⟨(R Z780 u12 12),Z5368,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6514,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2949 121),(R Z7454 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4686 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1067 117),(R Z5638 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),Z6813,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3501,Z7769,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z335 7),Z5066,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1226,(R Z5814 u107 107),Z1226,Z1226⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6939 u80 80),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3722⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨(R Z1603 u127 127),Z6198,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7267,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4089⟩,⟨⟨(R u65 Z856 65),Z5390,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6614,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7497,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4411⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5725,Z1114,Z1114⟩,⟨Z2194,Z6853,Z2194,Z2194⟩,⟨Z3548,(R Z7801 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R Z386 u80 80),Z5113,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1288,(R Z5860 u114 114),Z1288,Z1288⟩,⟨Z2507,Z7001,Z2507,Z2507⟩,Z3780⟩,⟨⟨Z652,(R (R Z5279 u107 107) u114 114),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z6334 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2818 126),Z7328,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4162⟩,⟨⟨(R Z913 u114 114),Z5514,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1951,Z6686,Z1951,Z1951⟩,⟨(R u63 Z3231 63),Z7581,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4459⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5005,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5756 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2256 36),Z6878,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3613,Z7845,Z3613,Z3613⟩⟩,⟨⟨Z459,(R Z5148 u107 107),Z459,Z459⟩,⟨(R u28 (R u27 Z1396 27) 28),Z6010,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R (R Z2634 u52 52) u59 59),(R Z7093 u52 52),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z3832⟩,⟨⟨(R u7 Z713 7),Z5327,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1728 36),Z6422,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2910,Z7392,Z2910,Z2910⟩,Z4214⟩,⟨⟨Z971,Z5570,Z971,Z971⟩,⟨(R u7 Z1986 7),Z6748,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3372,Z7613,Z3372,Z3372⟩,Z4578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27563 ok27563)
