import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105557411561496) (lf 909828290939273254) (lf 90117)) (node (lf 24741897609229) (lf 864785690750517292) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 8486511192379956658252) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 84664543035400) (lf 3293449) (lf 3293449))) (node (node (lf 112160656171140) (lf 704536) (lf 127557308121156) (lf 112160656171140)) (node (lf 1499191) (lf 1116987273641803820) (lf 1499191) (lf 1499191)) (node (lf 53332555800609) (lf 137998641561608) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522869) (lf 675616916227932172) (lf 3522869) (lf 3522869))) (node (node (lf 48929945329673) (lf 864776896133988380) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 7527109351664846848054) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108541542600) (lf 1130494776270176282) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539297) (lf 738672804677025814) (lf 3539297) (lf 3539297))) (node (node (lf 2886000675) (lf 136347495333928) (lf 2886000675) (lf 2886000675)) (node (lf 127557309112518) (lf 8412724206189379584058) (lf 127557309112518) (lf 127557309112518)) (node (lf 8121147495) (lf 1130517867491098672) (lf 8121147495) (lf 8121147495)) (node (lf 102258474024971) (lf 909817289648668704) (lf 102258474024971) (lf 102258474024971)))) (node (node (node (lf 1597603) (lf 11543085080) (lf 891813893100847152) (lf 1597603)) (node (lf 130304007577741) (lf 819749697295401004) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 1026943867054456918) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 90166262005768) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 15435874328) (lf 1044949476315889738) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 1116994970222805044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778806339) (lf 138003205521416) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 747674510265991180) (lf 3440961) (lf 3440961))) (node (node (lf 102265051635858) (lf 112160655638556) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161600707) (lf 8265060179407863906358) (lf 14161600707) (lf 14161600707)) (node (lf 893029) (lf 138000520839200) (lf 893029) (lf 893029)) (node (lf 3375473) (lf 6494001593950499291158) (lf 3375473) (lf 3375473))) (node (node (lf 55528894275619) (lf 1035930175722176552) (lf 55528894275619) (lf 55528894275619)) (node (lf 13691871426) (lf 12885606464) (lf 13691871426) (lf 13691871426)) (node (lf 136905775325369) (lf 138002668585028) (lf 136905775325369) (lf 136905775325369)) (node (lf 109955995041803) (lf 15569813536) (lf 109955995041803) (lf 109955995041803)))) (node (node (node (lf 90169886736517) (lf 1008906378532012056) (lf 104465953439806) (lf 90169886736517)) (node (lf 1564839) (lf 7527172396562072010796) (lf 1564839) (lf 1564839)) (node (lf 15101272265) (lf 1117015860944044122) (lf 15101272265) (lf 15101272265)) (node (lf 3522845) (lf 12348588040) (lf 3522845) (lf 3522845))) (node (node (lf 12013756563) (lf 6715389547731715719196) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 13422362676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 130307766132901) (lf 1130534357749841932) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 909804096851623948) (lf 3342663) (lf 3342663))) (node (node (lf 10478164982626875768844) (lf 1008892085552283676) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 47833655337027) (lf 9150593966940080570422) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958118) (lf 127554355683364) (lf 1958118) (lf 1958118)) (node (lf 3473785) (lf 1071957876451164182) (lf 3473785) (lf 3473785))) (node (node (lf 1368103) (lf 112156226453544) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 8486421118188385828936) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007709) (lf 138004682096734) (lf 1007709) (lf 1007709)) (node (lf 13690830855) (lf 828759099465662500) (lf 13690830855) (lf 13690830855)))) (node (node (node (lf 221195) (lf 1026930672914726936) (lf 127556906319946) (lf 221195)) (node (lf 3959857203) (lf 1116987273641639980) (lf 3959857203) (lf 3959857203)) (node (lf 6241869901) (lf 1117015860944126048) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 127556636950536) (lf 3162411) (lf 3162411))) (node (node (lf 84022336846697872777953286) (lf 10469408796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 123151745499188) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608643239) (lf 137998775877654) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 6125057704176870785044) (lf 3490135) (lf 3490135))) (node (node (lf 6375858207) (lf 1008900880973791272) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 8486403096093294919738) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 138001058709546) (lf 679987) (lf 679987)) (node (lf 2684551179) (lf 127553415921686) (lf 2684551179) (lf 2684551179))) (node (node (lf 1333091880732508168) (lf 737320) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1712209) (lf 125357748158536) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 747678904554258440) (lf 3195139) (lf 3195139)) (node (lf 868359) (lf 891802892481642532) (lf 868359) (lf 868359))))) (node (node (node (node (lf 155659) (lf 7113867288) (lf 127555698212902) (lf 155659)) (node (lf 11068532859376786292772) (lf 94564040212524) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728659) (lf 1026932872340865100) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 96760244731912) (lf 3244301) (lf 3244301))) (node (node (lf 139275) (lf 7114276888) (lf 130857453862980) (lf 139275)) (node (lf 65425170161703) (lf 918834384642424884) (lf 65425170161703) (lf 65425170161703)) (node (lf 12986944728738600517664) (lf 16844587016) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 693631314737446924) (lf 3359035) (lf 3359035))) (node (node (lf 10330573015638421454856) (lf 7527172387765978988572) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9445602264933595545776) (lf 7379562420672666271798) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076801099) (lf 1130507970409906202) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457381) (lf 891795194289324054) (lf 3457381) (lf 3457381))) (node (node (lf 11476967587) (lf 900819985864507432) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 126456320278586) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798647) (lf 138001461477438) (lf 7986798647) (lf 7986798647)) (node (lf 125351036780555) (lf 792724797103849504) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1409359877) (lf 112155286732824) (lf 1071957878195994672) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 8264979109117012951084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 15033172054) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 891803990382395400) (lf 3408153) (lf 3408153))) (node (node (lf 1812111379) (lf 85765396955164) (lf 972891875030270032) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 105558888153140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181459523) (lf 1130484879725854732) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 7969786150348663422988) (lf 3547567) (lf 3547567))) (node (node (lf 12483518610) (lf 1035913683047989276) (lf 12483518610) (lf 12483518610)) (node (lf 1017928978064261315) (lf 100061598629942) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7315693613) (lf 138001997414432) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 7969759134248457289750) (lf 3482023) (lf 3482023))) (node (node (lf 55528894341157) (lf 900825483422728232) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140427) (lf 8412724209487914467392) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835801273) (lf 1130517868967493702) (lf 136904835801273) (lf 136904835801273)) (node (lf 425991) (lf 111056983244832) (lf 425991) (lf 425991)))) (node (node (node (lf 581639) (lf 12214255640) (lf 114361557975108) (lf 581639)) (node (lf 35737416605737) (lf 900814490588217388) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007624) (lf 126450951569498) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277089) (lf 12348801032) (lf 3277089) (lf 3277089))) (node (node (lf 29139004465171) (lf 774704903854850076) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911211163) (lf 1026932871938015284) (lf 105015911211163) (lf 105015911211163)) (node (lf 129757741858980) (lf 1130493676355878932) (lf 129757741858980) (lf 129757741858980)) (node (lf 3195211) (lf 828744804740546580) (lf 3195211) (lf 3195211))) (node (node (lf 103364630364300) (lf 125354795368476) (lf 103364630364300) (lf 103364630364300)) (node (lf 56630687948871) (lf 125356540198966) (lf 56630687948871) (lf 56630687948871)) (node (lf 202317522370608) (lf 1130500274633703462) (lf 202317522370608) (lf 202317522370608)) (node (lf 3219847) (lf 972859988790247446) (lf 3219847) (lf 3219847))) (node (node (lf 10847144904496058220550) (lf 112157300195368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 129756131049612) (lf 109957203279944) (lf 129756131049612) (lf 129756131049612)) (node (lf 2056429) (lf 693631310173929480) (lf 2056429) (lf 2056429)) (node (lf 123151745466379) (lf 792723700679311396) (lf 123151745466379) (lf 123151745466379)))) (node (node (node (lf 42333143965709) (lf 112156226453528) (lf 118759604600920) (lf 42333143965709)) (node (lf 3691405347) (lf 94565114265644) (lf 3691405347) (lf 3691405347)) (node (lf 6241755165) (lf 126459138850916) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 114355518177288) (lf 3375405) (lf 3375405))) (node (node (lf 1237138) (lf 819740900128636956) (lf 1237138) (lf 1237138)) (node (lf 1432179870104207390) (lf 1026943867054456884) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 128108608413863) (lf 1130500273559961622) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 828753600833699860) (lf 3391835) (lf 3391835))) (node (node (lf 53328528777241) (lf 1116987273641295912) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964745) (lf 918836585679126586) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 1130514568553513002) (lf 2023635) (lf 2023635)) (node (lf 6039994379) (lf 855768595756744730) (lf 6039994379) (lf 6039994379))) (node (node (lf 58827831877675) (lf 1117015860944044072) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223437) (lf 136352864600136) (lf 6510223437) (lf 6510223437)) (node (lf 3260675) (lf 972858889278226440) (lf 3260675) (lf 3260675)) (node (lf 85764591550488) (lf 8781587017975575740452) (lf 85764591550488) (lf 85764591550488))))) (node (node (node (node (lf 548883) (lf 864785690750451736) (lf 7969885243834116915238) (lf 548883)) (node (lf 97318390292645) (lf 1116987273641361452) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497235092) (lf 1117004865827848268) (lf 14497235092) (lf 14497235092)) (node (lf 3162383) (lf 15569518600) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 1035951066443415576) (lf 936857580453101638) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 1035927976698888244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589619408) (lf 138000520839176) (lf 140752589619408) (lf 140752589619408)) (node (lf 3506491) (lf 891789696731185164) (lf 3506491) (lf 3506491))) (node (node (lf 50031738724379) (lf 8486403079600620503068) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 105565330604086) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609002) (lf 1130517866014703642) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457383) (lf 6125057705276382412822) (lf 3457383) (lf 3457383))) (node (node (lf 15235080355) (lf 1026920777309929512) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 900825485704495168) (lf 58829979607107) (lf 58829979607107)) (node (lf 16577781943) (lf 16845832286) (lf 16577781943) (lf 16577781943)) (node (lf 94561490010123) (lf 101166881308704) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 2483134469) (lf 125351036878872) (lf 7674737344151785357360) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 102266124582956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882121) (lf 15301640278) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 93464796938248) (lf 3195163) (lf 3195163))) (node (node (lf 3422773267) (lf 918820090991149084) (lf 127557845106776) (lf 3422773267)) (node (lf 136352328261814) (lf 12885426228) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 1130493675819008012) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 891813890684928012) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 1008892084881145884) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 100062672371766) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906480301) (lf 138003205521440) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 7969786155846221561878) (lf 3424627) (lf 3424627))) (node (node (lf 125905692565667) (lf 1008911876090232872) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928820162629) (lf 125357211287616) (lf 59928820162629) (lf 59928820162629)) (node (lf 1121531562716496056) (lf 138002266046538) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 100062672109579) (lf 6272640672762163413028) (lf 100062672109579) (lf 100062672109579)))) (node (node (node (lf 40133852274697) (lf 12482723864) (lf 130854232637508) (lf 40133852274697)) (node (lf 4362477609) (lf 8412634126500250615852) (lf 4362477609) (lf 4362477609)) (node (lf 52232909905947) (lf 16643981402) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211559) (lf 108856349327368) (lf 3211559) (lf 3211559))) (node (node (lf 10182836931262867980292) (lf 819740897712701468) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224218816401005428890) (lf 13690830900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 56631493189671) (lf 138001058529300) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 6051225691885624573972) (lf 3490125) (lf 3490125))) (node (node (lf 2214846487) (lf 94561490010152) (lf 2214846487) (lf 2214846487)) (node (lf 127007083520195) (lf 136351656640566) (lf 127007083520195) (lf 127007083520195)) (node (lf 1007735) (lf 1130512369261789222) (lf 1007735) (lf 1007735)) (node (lf 3441021) (lf 7969885235038023893014) (lf 3441021) (lf 3441021))) (node (node (lf 15503646887) (lf 123151745466408) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1035937872303833160) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 792710503452475400) (lf 1941693) (lf 1941693)) (node (lf 125351037190155) (lf 972878685588357156) (lf 125351037190155) (lf 125351037190155)))) (node (node (node (lf 81000833945388945089052676) (lf 112157300195352) (lf 130854232637534) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 1008900881645305900) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 15435907174) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522861) (lf 15570026504) (lf 3522861) (lf 3522861))) (node (node (lf 18143619768341) (lf 100066027552796) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325111) (lf 15033172020) (lf 12819325111) (lf 12819325111)) (node (lf 9076843046387410583718) (lf 1130514567211335702) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 972878684514615316) (lf 3539291) (lf 3539291))) (node (node (lf 87045020344130017658339344) (lf 105557411659816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852041) (lf 1026922976333447226) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056371) (lf 1130534359763107882) (lf 2056371) (lf 2056371)) (node (lf 819740897712504843) (lf 936849887898239002) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 10994736881380117200906) (lf 1117018059967332392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329734856) (lf 1035940071327055948) (lf 123159329734856) (lf 123159329734856)) (node (lf 3482023) (lf 747680004065902600) (lf 3482023) (lf 3482023)) (node (lf 85767678558232) (lf 1071946878650400804) (lf 85767678558232) (lf 85767678558232))))) (node (node (node (node (lf 1335429) (lf 1008900880973791256) (lf 7969786166841337839658) (lf 1335429)) (node (lf 130303739125901) (lf 7527091331768779194412) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 125351037190230) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 90164517175304) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 1035953265466703896) (lf 8781623065464292442182) (lf 2214731785)) (node (lf 105015777091751) (lf 900822184887795764) (lf 105015777091751) (lf 105015777091751)) (node (lf 140752589619408) (lf 16844881928) (lf 140752589619408) (lf 140752589619408)) (node (lf 3277119) (lf 7969732107153134878732) (lf 3277119) (lf 3277119))) (node (node (lf 85232590831888008332066826) (lf 918820091930968092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 8265042165009354391606) (lf 5033746499) (lf 5033746499)) (node (lf 893035) (lf 1130534358689366042) (lf 893035) (lf 893035)) (node (lf 3457387) (lf 7969732112650693017622) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 12214255656) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 112163071557696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 206716307161204) (lf 1130514569895690302) (lf 206716307161204) (lf 206716307161204)) (node (lf 94565113888779) (lf 118759604551712) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 4630814725) (lf 900819985864507416) (lf 972874282844225584) (lf 4630814725)) (node (lf 1958065) (lf 8412580083304722071596) (lf 1958065) (lf 1958065)) (node (lf 53332287234073) (lf 868438) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375389) (lf 936845484885409800) (lf 3375389) (lf 3375389))) (node (node (lf 14161191059) (lf 1026906483658653724) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 1008916274136809524) (lf 16644571321) (lf 16644571321)) (node (lf 13134604257418382426180) (lf 1130507969470382092) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211591) (lf 1071933684510654476) (lf 3211591) (lf 3211591))) (node (node (lf 51129237020685) (lf 1116978477548650524) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940559313576148996) (lf 12214550582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960527) (lf 1130494776941264932) (lf 7449960527) (lf 7449960527)) (node (lf 3375481) (lf 936849887629803542) (lf 3375481) (lf 3375481))) (node (node (lf 1026915284114751620) (lf 1116998268757737512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 918844280918343752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007707) (lf 972891876976427088) (lf 1007707) (lf 1007707)) (node (lf 12482723851) (lf 747687704405524516) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 79791760533807327459983364) (lf 12885426200) (lf 127556637884486) (lf 79791760533807327459983364)) (node (lf 12953460909) (lf 1008900880974135340) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961242) (lf 125359358771296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408169) (lf 15569813512) (lf 3408169) (lf 3408169))) (node (node (lf 47830433718291) (lf 85767947190300) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559213) (lf 126450683002932) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219110) (lf 137998642167828) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277139) (lf 101165002129428) (lf 3277139) (lf 3277139))) (node (node (lf 4228112411) (lf 900814488306286632) (lf 4228112411) (lf 4228112411)) (node (lf 15436677319) (lf 864793390150582330) (lf 15436677319) (lf 15436677319)) (node (lf 1007699) (lf 137999850127398) (lf 1007699) (lf 1007699)) (node (lf 3383707) (lf 1044949472826228758) (lf 3383707) (lf 3383707))) (node (node (lf 26940786663433) (lf 123151745499176) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 8486511190180933402696) (lf 7449731147) (lf 7449731147)) (node (lf 17248821441) (lf 675621309442588680) (lf 17248821441) (lf 17248821441)) (node (lf 15033171979) (lf 90166262267940) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 112710479093893) (lf 125351037157400) (lf 108857959956548) (lf 112710479093893)) (node (lf 1387172460461703204) (lf 1026915280154820652) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690018385) (lf 138000118751274) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 6051207673089068548108) (lf 3391797) (lf 3391797))) (node (node (lf 48930482233367) (lf 837755298638151708) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926223028272) (lf 15435874356) (lf 175926223028272) (lf 175926223028272)) (node (lf 136904835915977) (lf 138004279771158) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 127553281703956) (lf 3408225) (lf 3408225))) (node (node (lf 1335331) (lf 6040223784) (lf 1335331) (lf 1335331)) (node (lf 128107132035271) (lf 1026922976333479994) (lf 128107132035271) (lf 128107132035271)) (node (lf 1126035161941164210) (lf 138000521003056) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 85769020735499) (lf 1044949473094664218) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 102266125508770) (lf 868392) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 1035940071327088716) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 891795194289242120) (lf 3178761) (lf 3178761)) (node (lf 10469212184) (lf 7969786164642314584102) (lf 10469212184) (lf 10469212184)))))) (node (node (node (node (node (lf 155653) (lf 5771690008) (lf 936849888703545382) (lf 155653)) (node (lf 26941055082509) (lf 900814488306352172) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1008918473831350348) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 127553683800072) (lf 3326217) (lf 3326217))) (node (node (lf 112161729912964) (lf 123151745499160) (lf 118753564753988) (lf 112161729912964)) (node (lf 34638307680295) (lf 11543593004) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332555735073) (lf 82471626653704) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359031) (lf 8781325796003048243212) (lf 3359031) (lf 3359031))) (node (node (lf 48930482233353) (lf 864776896402423836) (lf 48930482233353) (lf 48930482233353)) (node (lf 141300197744825) (lf 837769592020877366) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093896) (lf 1130496975293464602) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375461) (lf 747680004065984534) (lf 3375461) (lf 3375461))) (node (node (lf 3422871587) (lf 426024) (lf 3422871587) (lf 3422871587)) (node (lf 127557845983430) (lf 123157785346106) (lf 127557845983430) (lf 127557845983430)) (node (lf 8121147479) (lf 138000521216048) (lf 8121147479) (lf 8121147479)) (node (lf 105557411561483) (lf 972867685371379744) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 106663500726404) (lf 102258474123288) (lf 936849889374634032) (lf 106663500726404)) (node (lf 103915460010125) (lf 9150404810258172526636) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151174) (lf 1035951066443415638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 127554354970632) (lf 3227927) (lf 3227927))) (node (node (lf 5436219409) (lf 868376) (lf 972888576495386698) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 12482723892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806307) (lf 16845094920) (lf 6778806307) (lf 6778806307)) (node (lf 3473729) (lf 828755799320117260) (lf 3473729) (lf 3473729))) (node (node (lf 10470252690) (lf 85767947468828) (lf 10470252690) (lf 10470252690)) (node (lf 15235342531) (lf 918834386655871030) (lf 15235342531) (lf 15235342531)) (node (lf 893005) (lf 16845832224) (lf 893005) (lf 893005)) (node (lf 3408241) (lf 828753600967917590) (lf 3408241) (lf 3408241))) (node (node (lf 29140078370853) (lf 102261695397928) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663170) (lf 1008911876090445888) (lf 1663170) (lf 1663170)) (node (lf 141303956185305) (lf 16845094980) (lf 141303956185305) (lf 141303956185305)) (node (lf 5771788295) (lf 972886377069330464) (lf 5771788295) (lf 5771788295)))) (node (node (node (lf 73735) (lf 1026920777309929496) (lf 127556101013566) (lf 73735)) (node (lf 1958055) (lf 900814489246040108) (lf 1958055) (lf 1958055)) (node (lf 16711950553) (lf 15033172058) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 108863999754248) (lf 3178785) (lf 3178785))) (node (node (lf 14161240211) (lf 7379472334386467536924) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 112155958018100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 129757943210210) (lf 1130485979774369812) (lf 129757943210210) (lf 129757943210210)) (node (lf 3457353) (lf 1071933684510867468) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 9150593952646429409308) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 123157516910646) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976881) (lf 1071946879120293924) (lf 7449976881) (lf 7449976881)) (node (lf 3506553) (lf 7969849206241004863510) (lf 3506553) (lf 3506553))) (node (node (lf 56628540153895) (lf 1008918473160097832) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323533) (lf 918844282260521032) (lf 130306155323533) (lf 130306155323533)) (node (lf 893021) (lf 130857453920366) (lf 893021) (lf 893021)) (node (lf 13690830859) (lf 7305703376888051138596) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 352267) (lf 1117002666804314136) (lf 972891881070067792) (lf 352267)) (node (lf 3557187619) (lf 11543429164) (lf 3557187619) (lf 3557187619)) (node (lf 6241869853) (lf 15033253984) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 972888576092618760) (lf 3195179) (lf 3195179))) (node (node (lf 84023517438318590189256710) (lf 7084369465202851627036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211743) (lf 7114276916) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407277777095) (lf 1130493676490096662) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539287) (lf 6493992585651732906004) (lf 3539287) (lf 3539287))) (node (node (lf 18144022470681) (lf 1026915279751708712) (lf 18144022470681) (lf 18144022470681)) (node (lf 40136939708425) (lf 109963645616186) (lf 40136939708425) (lf 40136939708425)) (node (lf 111830139851395718072385586) (lf 1130507971483648042) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 102258473893899) (lf 1071939182069006358) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 1333091880732491784) (lf 1026943867054456872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465225) (lf 1035937872572366920) (lf 5436465225) (lf 5436465225)) (node (lf 3219847) (lf 792714901499052040) (lf 3219847) (lf 3219847)) (node (lf 868363) (lf 8781541981979301953572) (lf 868363) (lf 868363))))) (node (node (node (node (lf 286731) (lf 136347495235608) (lf 891803990382641190) (lf 286731)) (node (lf 11068532859376786292748) (lf 1008900880973856812) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14564352149) (lf 9150611993433217990732) (lf 14564352149) (lf 14564352149)) (node (lf 3260685) (lf 12348293128) (lf 3260685) (lf 3260685))) (node (node (lf 253969) (lf 136347495645208) (lf 7674755370644922777670) (lf 253969)) (node (lf 65425170161687) (lf 100061329932340) (lf 65425170161687) (lf 65425170161687)) (node (lf 12986944728738600452128) (lf 137999715434504) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391803) (lf 738667307118886924) (lf 3391803) (lf 3391803))) (node (node (lf 10330573015638421438472) (lf 900805693153017884) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1153027620231151800) (lf 7527136373262611120182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61030076801067) (lf 137999044608026) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539301) (lf 936831191234117654) (lf 3539301) (lf 3539301))) (node (node (lf 12013838499) (lf 918834384642424872) (lf 12013838499) (lf 12013838499)) (node (lf 58829174317131) (lf 12483117114) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986667575) (lf 114361558327376) (lf 7986667575) (lf 7986667575)) (node (lf 7113867275) (lf 101166210138144) (lf 7113867275) (lf 7113867275)))) (node (node (node (lf 2483101701) (lf 5771788312) (lf 891809487940780080) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 8412553061706957799468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348809) (lf 1035953265466703958) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424537) (lf 972868784883023880) (lf 3424537) (lf 3424537))) (node (node (lf 3422724115) (lf 819740897712603164) (lf 1044953874765119568) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1008911876090232884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 1130485979237498892) (lf 15504023779) (lf 15504023779)) (node (lf 3359043) (lf 792710506539778060) (lf 3359043) (lf 3359043))) (node (node (lf 1286173) (lf 85769021210652) (lf 1286173) (lf 1286173)) (node (lf 42336097181763) (lf 1008906378532274230) (lf 42336097181763) (lf 42336097181763)) (node (lf 7315497005) (lf 138002265882656) (lf 7315497005) (lf 7315497005)) (node (lf 3539313) (lf 8781415873493153955862) (lf 3539313) (lf 3539313))) (node (node (lf 55528894275589) (lf 918839882200645672) (lf 55528894275589) (lf 55528894275589)) (node (lf 51132458688581) (lf 1008911876761583680) (lf 51132458688581) (lf 51132458688581)) (node (lf 1153058410315186392) (lf 138001997611078) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 425995) (lf 127557308121120) (lf 425995) (lf 425995)))) (node (node (node (lf 22541666164741) (lf 918836583665713176) (lf 118759604551748) (lf 22541666164741)) (node (lf 3288703017) (lf 109962706092076) (lf 3288703017) (lf 3288703017)) (node (lf 52233044189259) (lf 15435874394) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195173) (lf 15570763784) (lf 3195173) (lf 3195173))) (node (node (lf 29139004497941) (lf 8264916049926136627228) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 1035940071326974004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 129757943210148) (lf 1130494775867523092) (lf 129757943210148) (lf 129757943210148)) (node (lf 3244363) (lf 7674521155976508391444) (lf 3244363) (lf 3244363))) (node (node (lf 846763051944411276) (lf 126454307012636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98530627489893313900199942) (lf 9150620988537844842550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657385143260282928) (lf 138001058676774) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 3375485) (lf 82469680873494) (lf 3375485) (lf 3375485))) (node (node (lf 10847144912192706764806) (lf 1117004865827602472) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129756332400780) (lf 1008916274136924232) (lf 129756332400780) (lf 129756332400780)) (node (lf 2056381) (lf 76967961526280) (lf 2056381) (lf 2056381)) (node (lf 126450683002891) (lf 1044931881579446308) (lf 126450683002891) (lf 126450683002891)))) (node (node (node (lf 42333143932933) (lf 1008918473160097816) (lf 127557845844056) (lf 42333143932933)) (node (lf 3691405331) (lf 1116987273641672748) (lf 3691405331) (lf 3691405331)) (node (lf 53332690034775) (lf 1117018059967381604) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 127557308121096) (lf 3391789) (lf 3391789))) (node (node (lf 12215050386) (lf 8264961085922410414108) (lf 12215050386) (lf 12215050386)) (node (lf 1432179320012849182) (lf 1035951066443415604) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 131407143297191) (lf 138001058545686) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 101165002424340) (lf 3440987) (lf 3440987))) (node (node (lf 53330676293661) (lf 11543085096) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 9150503897146556252218) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023603) (lf 1130517867088445482) (lf 2023603) (lf 2023603)) (node (lf 125351036649479) (lf 828753601236353050) (lf 125351036649479) (lf 125351036649479))) (node (node (lf 58827831861283) (lf 15033172008) (lf 58827831861283) (lf 58827831861283)) (node (lf 6510223433) (lf 112156226535500) (lf 6510223433) (lf 6510223433)) (node (lf 3318163) (lf 127553281097736) (lf 3318163) (lf 3318163)) (node (lf 85765396856856) (lf 972867685774458916) (lf 85765396856856) (lf 85765396856856))))) (node (node (node (node (lf 548899) (lf 900814488306286616) (lf 7969930279830390702118) (lf 548899)) (node (lf 97318390292621) (lf 11543150636) (lf 97318390292621) (lf 97318390292621)) (node (lf 1720468) (lf 13691076684) (lf 1720468) (lf 1720468)) (node (lf 3211535) (lf 765702099425329160) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 123152416636952) (lf 1044949476047454278) (lf 2214731789)) (node (lf 105015777091763) (lf 100062672109620) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101264080) (lf 12349038600) (lf 15101264080) (lf 15101264080)) (node (lf 3522875) (lf 972854491231813644) (lf 3522875) (lf 3522875))) (node (node (lf 50031738740763) (lf 900805694495195164) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 7527172402059630149686) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261412394) (lf 1130522264061280282) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359083) (lf 6272631657866327261206) (lf 3359083) (lf 3359083))) (node (node (lf 12013887651) (lf 1035927976698888232) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 109964048269376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136356019617974) (lf 138004682702958) (lf 136356019617974) (lf 136356019617974)) (node (lf 819749693805658123) (lf 12348588064) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 4630618117) (lf 7113965592) (lf 891809489551409200) (lf 4630618117)) (node (lf 1450155) (lf 7379562415175108132908) (lf 1450155) (lf 1450155)) (node (lf 48934106505241) (lf 126450951569494) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 101166881308680) (lf 3244315) (lf 3244315))) (node (node (lf 10134659219) (lf 85767678656540) (lf 1071975465952723032) (lf 10134659219)) (node (lf 136352328261814) (lf 918844280247222324) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 1130494775330652172) (lf 15504007331) (lf 15504007331)) (node (lf 3293509) (lf 936849886958714892) (lf 3293509) (lf 3293509))) (node (node (lf 18143888187405) (lf 1026906483659063324) (lf 18143888187405) (lf 18143888187405)) (node (lf 42336097181701) (lf 1116992771199778870) (lf 42336097181701) (lf 42336097181701)) (node (lf 130307430383788) (lf 16845094944) (lf 130307430383788) (lf 130307430383788)) (node (lf 3506547) (lf 792716004097916950) (lf 3506547) (lf 3506547))) (node (node (lf 125905692565637) (lf 1026926274868150312) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 126456722931776) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153058409375531192) (lf 138004280197194) (lf 1153058409375531192) (lf 1153058409375531192)) (node (lf 864793387331960843) (lf 828753601907441700) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 40134926016521) (lf 918839882200645656) (lf 936857586492899398) (lf 40134926016521)) (node (lf 3288670225) (lf 918828889097732140) (lf 3288670225) (lf 3288670225)) (node (lf 52232909840411) (lf 8486529217773582450784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 114354578554888) (lf 3227943) (lf 3227943))) (node (node (lf 10537312403) (lf 864776894657495068) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 6040502324) (lf 12953559227) (lf 12953559227)) (node (lf 65428391780391) (lf 1130507970007253012) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178833) (lf 6125012668180596998164) (lf 3178833) (lf 3178833))) (node (node (lf 4228128799) (lf 819749693805658152) (lf 4228128799) (lf 4228128799)) (node (lf 13423403202) (lf 7379562422871689527354) (lf 13423403202) (lf 13423403202)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 1044943975268007958) (lf 3473789) (lf 3473789))) (node (node (lf 126456052375714) (lf 125351037157416) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 109958277054536) (lf 7449747535) (lf 7449747535)) (node (lf 140754267504828) (lf 101164465094664) (lf 140754267504828) (lf 140754267504828)) (node (lf 7114276875) (lf 127555698196516) (lf 7114276875) (lf 7114276875)))) (node (node (node (lf 81000834017446539126980612) (lf 13690830872) (lf 130857454469230) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 9150593961442522431532) (lf 12550824099) (lf 12550824099)) (node (lf 12913148743045081579550) (lf 136354877866086) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178801) (lf 6051198665889813790732) (lf 3178801) (lf 3178801))) (node (node (lf 13745439023113) (lf 7379535384781250838556) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935583414) (lf 125351439925300) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076870067985174806694) (lf 972859991139221526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 7969885233938512265236) (lf 3277151) (lf 3277151))) (node (node (lf 87046200935750735069642768) (lf 109955995041832) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12101460473106039095364) (lf 1116994970223034426) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1859795) (lf 101166881923120) (lf 1859795) (lf 1859795)) (node (lf 837755296490422283) (lf 101165405290522) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 12550774955) (lf 15301640232) (lf 12550774955) (lf 12550774955)) (node (lf 14027423944) (lf 112157300277324) (lf 14027423944) (lf 14027423944)) (node (lf 3514795) (lf 792716001010696200) (lf 3514795) (lf 3514795)) (node (lf 1026906483658555416) (lf 1071984265669754916) (lf 1026906483658555416) (lf 1026906483658555416))))) (node (node (node (node (lf 1597573) (lf 1026915279751708696) (lf 127555698245674) (lf 1597573)) (node (lf 97318390243469) (lf 819749695953223724) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 7114276950) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 891802890870751240) (lf 3178773) (lf 3178773))) (node (node (lf 3288473609) (lf 125351439925272) (lf 127556637147206) (lf 3288473609)) (node (lf 105015777091735) (lf 102260353220660) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 138001997414408) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 738667311011233804) (lf 3309887) (lf 3309887))) (node (node (lf 85232590957989897477251082) (lf 8265060165114212745244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644359235) (lf 109963377180726) (lf 6644359235) (lf 6644359235)) (node (lf 7315742821) (lf 137999715434528) (lf 7315742821) (lf 7315742821)) (node (lf 3539307) (lf 738672808569372694) (lf 3539307) (lf 3539307))) (node (node (lf 55528088969251) (lf 102260353220648) (lf 55528088969251) (lf 55528088969251)) (node (lf 13691871426) (lf 1008911876090413120) (lf 13691871426) (lf 13691871426)) (node (lf 1693419988264583256) (lf 1130517868430622782) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 11543085067) (lf 12348801056) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 10000375941) (lf 918834384642424856) (lf 1071984266475061296) (lf 10000375941)) (node (lf 1400999) (lf 864785693569187884) (lf 1400999) (lf 1400999)) (node (lf 66526963769369) (lf 16643981398) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391773) (lf 972874282441244680) (lf 3391773) (lf 3391773))) (node (node (lf 10403111059) (lf 85769020833820) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1026930672914726964) (lf 1531963) (lf 1531963)) (node (lf 13134604257418382426148) (lf 1130512367516958732) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227975) (lf 7969885229540465754124) (lf 3227975) (lf 3227975))) (node (node (lf 10478164982626875818004) (lf 10469720092) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11953940561512599404548) (lf 8412724203990356328502) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927759) (lf 1130496975964553252) (lf 7449927759) (lf 7449927759)) (node (lf 3408249) (lf 972878684648833046) (lf 3408249) (lf 3408249))) (node (node (lf 125355399856260) (lf 12885426216) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947084) (lf 918844281186779208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007675) (lf 138002668699728) (lf 1007675) (lf 1007675)) (node (lf 12885426187) (lf 1044926384021225508) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 79791760605864921497911300) (lf 918844280247222296) (lf 1071965575314260038) (lf 79791760605864921497911300)) (node (lf 12886352044) (lf 1026915279752052780) (lf 12886352044) (lf 12886352044)) (node (lf 104576584825608357357895706) (lf 1035951066711900256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424553) (lf 936857579513495560) (lf 3424553) (lf 3424553))) (node (node (lf 47832447000599) (lf 1008892084880834588) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 7114244148) (lf 12953559197) (lf 12953559197)) (node (lf 13208400238163494748198) (lf 1130534358286712852) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 936830091722489876) (lf 3359063) (lf 3359063))) (node (node (lf 6375596059) (lf 918828887084204072) (lf 6375596059) (lf 6375596059)) (node (lf 15436669122) (lf 7527172404258653405242) (lf 15436669122) (lf 15436669122)) (node (lf 1007667) (lf 138004279902246) (lf 1007667) (lf 1007667)) (node (lf 85763786211335) (lf 972859989193064470) (lf 85763786211335) (lf 85763786211335))) (node (node (lf 26940786647049) (lf 125351037190184) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 1008916274808094792) (lf 6375989319) (lf 6375989319)) (node (lf 141303889002688) (lf 693635708220506120) (lf 141303889002688) (lf 141303889002688)) (node (lf 125351439925259) (lf 1071946878650187812) (lf 125351439925259) (lf 125351439925259)))) (node (node (node (lf 112711552835717) (lf 126450683002904) (lf 127556636950596) (lf 112711552835717)) (node (lf 1387172460461703188) (lf 9150611975841031946284) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690018337) (lf 138002266234954) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 6272568601973985820684) (lf 3424565) (lf 3424565))) (node (node (lf 48929945346057) (lf 8264979100320919928860) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028256) (lf 868404) (lf 175926223028256) (lf 175926223028256)) (node (lf 136904835899593) (lf 1130534358420930582) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440993) (lf 693636808134836246) (lf 3440993) (lf 3440993))) (node (node (lf 2617548835) (lf 123151745187880) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906183) (lf 1035930175722438714) (lf 128107668906183) (lf 128107668906183)) (node (lf 991349) (lf 1130512369932877872) (lf 991349) (lf 991349)) (node (lf 10469212171) (lf 1071941381092261914) (lf 10469212171) (lf 10469212171))) (node (node (lf 1417261) (lf 16643981352) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 112157300310092) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 936831191234035720) (lf 3211529) (lf 3211529)) (node (lf 94560953106456) (lf 1044931881713664038) (lf 94560953106456) (lf 94560953106456)))))) (node (node (node (node (node (lf 286725) (lf 123151745089560) (lf 972878685722574886) (lf 286725)) (node (lf 59926672416805) (lf 918828887084269612) (lf 59926672416805) (lf 59926672416805)) (node (lf 12470404365078690807826) (lf 9150593979034708475980) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3178765) (lf 90162369658888) (lf 3178765) (lf 3178765))) (node (node (lf 112161730035853) (lf 125351037190168) (lf 127557845057604) (lf 112161730035853)) (node (lf 34638307680279) (lf 136350985551916) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287299617) (lf 137998775795720) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 6051225687487578062860) (lf 3408183) (lf 3408183))) (node (node (lf 10330573015638421454868) (lf 8412580074508629049372) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115557171377) (lf 837769592289312822) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080077512) (lf 1130500273828397082) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391845) (lf 101165136347158) (lf 3391845) (lf 3391845))) (node (node (lf 6644097059) (lf 837769590141796392) (lf 6644097059) (lf 6644097059)) (node (lf 127557846040777) (lf 9150611983537613340730) (lf 127557846040777) (lf 127557846040777)) (node (lf 8121147447) (lf 138004279984176) (lf 8121147447) (lf 8121147447)) (node (lf 112155286634507) (lf 90166262005792) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 1089541) (lf 105557411659800) (lf 972878686393663536) (lf 1089541)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 123152416637014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 101166210138120) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 16643981336) (lf 1071967769371328586) (lf 1204243)) (node (lf 9076653869361651925142) (lf 900825483422728244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 16846225416) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7969759128750899150860) (lf 3506497) (lf 3506497))) (node (node (lf 12483526811) (lf 1008892084881113116) (lf 12483526811) (lf 12483526811)) (node (lf 14161633475) (lf 9150503894947532996662) (lf 14161633475) (lf 14161633475)) (node (lf 892973) (lf 138001460477984) (lf 892973) (lf 892973)) (node (lf 3441009) (lf 7969741119849947774998) (lf 3441009) (lf 3441009))) (node (node (lf 55528357437477) (lf 1116994970222805032) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 1026926274868363328) (lf 1679437) (lf 1679437)) (node (lf 141303956185273) (lf 138004682096708) (lf 141303956185273) (lf 141303956185273)) (node (lf 5771788299) (lf 127556636950560) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 188423) (lf 1035927976698888216) (lf 108863999754308) (lf 188423)) (node (lf 1958079) (lf 900814489514475564) (lf 1958079) (lf 1958079)) (node (lf 16711885001) (lf 125351439925338) (lf 16711885001) (lf 16711885001)) (node (lf 3211553) (lf 114361557975048) (lf 3211553) (lf 3211553))) (node (node (lf 1220629) (lf 7527046286976412385308) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 112156226453556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1062977070778040484) (lf 1130488178797658132) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490121) (lf 1071984264059142156) (lf 3490121) (lf 3490121))) (node (node (lf 103914386137229) (lf 123155772080156) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 1026920777712959542) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449747505) (lf 1130534359360454692) (lf 7449747505) (lf 7449747505)) (node (lf 3539321) (lf 891795194289618966) (lf 3539321) (lf 3539321))) (node (node (lf 56628540137507) (lf 1026932871938015272) (lf 56628540137507) (lf 56628540137507)) (node (lf 129756332400842) (lf 9150503904843137646664) (lf 129756332400842) (lf 129756332400842)) (node (lf 1711434936395595868) (lf 138004683096174) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 6040502279) (lf 7674638258362913259556) (lf 6040502279) (lf 6040502279)))) (node (node (node (lf 614411) (lf 13422362648) (lf 114361558089808) (lf 614411)) (node (lf 3557187603) (lf 1008900880974168108) (lf 3557187603) (lf 3557187603)) (node (lf 6510321741) (lf 136354475212896) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 127556905418760) (lf 3244331) (lf 3244331))) (node (node (lf 84023517546408279781031942) (lf 7527091322972686172188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417495893935570974) (lf 136347495645236) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 131407277777063) (lf 1130494776001740822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178841) (lf 7969732111551181389844) (lf 3178841) (lf 3178841))) (node (node (lf 35736342749209) (lf 1035922479140667432) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852103) (lf 918836584605384762) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056439) (lf 138000118349866) (lf 2056439) (lf 2056439)) (node (lf 5771558923) (lf 738675003700281370) (lf 5771558923) (lf 5771558923))) (node (node (lf 1400875) (lf 1035951066443415592) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 126457259802696) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 101165002031112) (lf 3227907) (lf 3227907)) (node (lf 16643981319) (lf 7969930278730879074340) (lf 16643981319) (lf 16643981319))))) (node (node (node (node (lf 548875) (lf 327704) (lf 972868784883269670) (lf 548875)) (node (lf 11068532857727317475340) (lf 1026915279751774252) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1769682) (lf 125358016593996) (lf 1769682) (lf 1769682)) (node (lf 3293453) (lf 114354578259976) (lf 3293453) (lf 3293453))) (node (node (lf 647199) (lf 737304) (lf 909835982688829510) (lf 647199)) (node (lf 11437512784544503578662) (lf 1008906378532012084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12986944727638820388896) (lf 137999849668616) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440955) (lf 747674506507845644) (lf 3440955) (lf 3440955))) (node (node (lf 1269787) (lf 900805693421453340) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151792) (lf 8412580088802280210486) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61030076604459) (lf 1130512368456482842) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 972859988789952534) (lf 3359079) (lf 3359079))) (node (node (lf 15235063971) (lf 100061598367784) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 136351925076026) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130791) (lf 118759604838488) (lf 16712130791) (lf 16712130791)) (node (lf 327687) (lf 972868784883023904) (lf 327687) (lf 327687)))) (node (node (node (lf 4630585349) (lf 6040223768) (lf 936845484885573680) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 837764095804915756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769431) (lf 125351439925334) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 127554489204744) (lf 3490073) (lf 3490073))) (node (node (lf 5570207763) (lf 837755296490520604) (lf 127557308235856) (lf 5570207763)) (node (lf 136902151184567) (lf 1026926274868150324) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 1130488178260787212) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 8781442889593360089100) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236565) (lf 1116978477548617756) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530236715075) (lf 1026920777310191670) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676941) (lf 138002668584992) (lf 15906676941) (lf 15906676941)) (node (lf 3359091) (lf 828759098526138390) (lf 3359091) (lf 3359091))) (node (node (lf 88253503491431971867082756) (lf 105558888153128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 123158187999296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153058410315186360) (lf 1130534361642156102) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 837769590141796363) (lf 118753564753952) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 40134925950981) (lf 1026922976333217816) (lf 12348801092) (lf 40134925950981)) (node (lf 4362477613) (lf 918828888023990316) (lf 4362477613) (lf 4362477613)) (node (lf 52233044189211) (lf 136347495776346) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227941) (lf 130854232637448) (lf 3227941) (lf 3227941))) (node (node (lf 29138736029701) (lf 8412490002516081475612) (lf 29138736029701) (lf 29138736029701)) (node (lf 9224227824150620029082) (lf 112157300195380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 1130496974890811412) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 7969669061156398088212) (lf 3391821) (lf 3391821))) (node (node (lf 103364630315148) (lf 10469851164) (lf 103364630315148) (lf 103364630315148)) (node (lf 98531217785703672605851654) (lf 126456051843126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 202317522141232) (lf 1130507971215212582) (lf 202317522141232) (lf 202317522141232)) (node (lf 3391869) (lf 127553415708694) (lf 3391869) (lf 3391869))) (node (node (lf 10847144912192639614982) (lf 13690830888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 1117002666804428872) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 738667307118723080) (lf 2105581) (lf 2105581)) (node (lf 704519) (lf 855785095276511268) (lf 704519) (lf 704519)))) (node (node (node (lf 42334217805837) (lf 1026932871938015256) (lf 1071975470918910040) (lf 42334217805837)) (node (lf 12550856883) (lf 11543461932) (lf 12550856883) (lf 12550856883)) (node (lf 53332690001999) (lf 15301689444) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440941) (lf 118753564753928) (lf 3440941) (lf 3440941))) (node (node (lf 1491095) (lf 8412535038512355262492) (lf 1491095) (lf 1491095)) (node (lf 106115691405495) (lf 123152416636980) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870068535266394310) (lf 1130507970141470742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 891813891221798932) (lf 3473755) (lf 3473755))) (node (node (lf 53328528744465) (lf 100059182432296) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535120437257) (lf 112162668904506) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056419) (lf 138000118562858) (lf 2056419) (lf 2056419)) (node (lf 125351036649483) (lf 828759098794573850) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 10994520700901422022666) (lf 1035953265466703912) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 101553310987325458780586000) (lf 1008918473160179788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326211) (lf 82465519747080) (lf 3326211) (lf 3326211)) (node (lf 864776894657298456) (lf 8781623046772594769956) (lf 864776894657298456) (lf 864776894657298456))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204056) (lf 936839988267057190) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 7084369473998944649260) (lf 130304007577771) (lf 130304007577771)) (node (lf 1769620) (lf 136353133035596) (lf 1769620) (lf 1769620)) (node (lf 3244303) (lf 792723697592205320) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 1117015860944044056) (lf 972886377472131142) (lf 3288473613)) (node (lf 101717107957927) (lf 1116992771199516724) (lf 101717107957927) (lf 101717107957927)) (node (lf 17181712600) (lf 16845832200) (lf 17181712600) (lf 17181712600)) (node (lf 3211583) (lf 76972122439692) (lf 3211583) (lf 3211583))) (node (node (lf 50031738707987) (lf 109961632350236) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 900819986804178998) (lf 5033730115) (lf 5033730115)) (node (lf 109412288167125515646877738) (lf 137999044821018) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391851) (lf 6493992586751244533782) (lf 3391851) (lf 3391851))) (node (node (lf 15235113123) (lf 100062672109608) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 918839883140268096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2039929) (lf 138001460527166) (lf 2039929) (lf 2039929)) (node (lf 837764092583575563) (lf 108863999754272) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 2483200005) (lf 136347495333912) (lf 7969930285327948841008) (lf 2483200005)) (node (lf 1450151) (lf 7527136367765052981292) (lf 1450151) (lf 1450151)) (node (lf 66526426882073) (lf 1117019159478976598) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 96761587040264) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 85767947091996) (lf 130857453863006) (lf 10403094675)) (node (lf 16644513974) (lf 109956934729780) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 1130496974353940492) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 101164465766412) (lf 3342661) (lf 3342661))) (node (node (lf 51129505521685) (lf 1035913683048022044) (lf 51129505521685) (lf 51129505521685)) (node (lf 11953832472922519257092) (lf 12214517814) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1957999) (lf 16846225440) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 101165136642070) (lf 3539315) (lf 3539315))) (node (node (lf 94569074278532) (lf 1035933474257109032) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132727140365) (lf 12885770304) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056315) (lf 1130534361910591562) (lf 2056315) (lf 2056315)) (node (lf 102260353220619) (lf 7305658340891777351716) (lf 102260353220619) (lf 102260353220619)))) (node (node (node (lf 40134926082057) (lf 105558888153112) (lf 972886383511928902) (lf 40134926082057)) (node (lf 4362477585) (lf 9150503889449974857772) (lf 4362477585) (lf 4362477585)) (node (lf 50033349713947) (lf 1026943867457142880) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260711) (lf 118753161936904) (lf 3260711) (lf 3260711))) (node (node (lf 10537312389) (lf 918820090991247388) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 123151745466420) (lf 12685107373) (lf 12685107373)) (node (lf 61029808136231) (lf 1130512368053829652) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 738671705165398036) (lf 3244369) (lf 3244369))) (node (node (lf 6375612447) (lf 837764092583575592) (lf 6375612447) (lf 6375612447)) (node (lf 126457260597442) (lf 7527136375461634375738) (lf 126457260597442) (lf 126457260597442)) (node (lf 974899) (lf 1130517866820010022) (lf 974899) (lf 974899)) (node (lf 3506557) (lf 7969903249436533407766) (lf 3506557) (lf 3506557))) (node (node (lf 26940786663461) (lf 136347495612456) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 13422510152) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 972854491231649800) (lf 17249018081) (lf 17249018081)) (node (lf 737291) (lf 1071957877390688292) (lf 737291) (lf 737291)))) (node (node (node (lf 81000834017453136398098442) (lf 6040502296) (lf 936857579513495620) (lf 81000834017453136398098442)) (node (lf 12550824083) (lf 123156845821996) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 16643981418) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 6124985642184786214924) (lf 3211569) (lf 3211569))) (node (node (lf 48929945346069) (lf 7527109337371195686940) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 1117018059967332404) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 1130522263792844822) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 1044943975133790228) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919820304) (lf 112155286732840) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101460473106039095304) (lf 12482953274) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1859763) (lf 138001058758704) (lf 1859763) (lf 1859763)) (node (lf 85767678558219) (lf 127553684144154) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 102815948431523) (lf 126450951569448) (lf 102815948431523) (lf 102815948431523)) (node (lf 15034097868) (lf 13690912844) (lf 15034097868) (lf 15034097868)) (node (lf 3547567) (lf 101165136265224) (lf 3547567) (lf 3547567)) (node (lf 1035913683047514136) (lf 828759099599880230) (lf 1035913683047514136) (lf 1035913683047514136))))) (node (node (node (node (lf 1335443) (lf 94565113888792) (lf 855785096081817648) (lf 1335443)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 136347495645270) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 936838887815544840) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 15301640216) (lf 1071984267951456326) (lf 5435957257)) (node (lf 101717107859607) (lf 1008908577555300404) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 138002265882632) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 8781388846397831544844) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 8486421093999130017820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97322144410151951708749891) (lf 918834385313693750) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7315742797) (lf 137999849668640) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 1044925283570057238) (lf 3285391) (lf 3285391))) (node (node (lf 29140078338083) (lf 102260621656104) (lf 29140078338083) (lf 29140078338083)) (node (lf 13691871426) (lf 1026926274868330560) (lf 13691871426) (lf 13691871426)) (node (lf 206716307144792) (lf 138001460740158) (lf 206716307144792) (lf 206716307144792)) (node (lf 102258474123275) (lf 15570763808) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 11074117765) (lf 100061329932312) (lf 936853188446388286) (lf 11074117765)) (node (lf 1564843) (lf 9150449846254446313516) (lf 1564843) (lf 1564843)) (node (lf 66526426767385) (lf 1026943867054456922) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440925) (lf 127555160375304) (lf 3440925) (lf 3440925))) (node (node (lf 12013723795) (lf 10469310492) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 109958276907060) (lf 34638576115739) (lf 34638576115739)) (node (lf 13134604257418382180388) (lf 1130514566540247052) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260743) (lf 891789698342109196) (lf 3260743) (lf 3260743))) (node (node (lf 10478164982626875817996) (lf 8412724189696705167388) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953940561512800755716) (lf 8486511180285328752694) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 61030076833871) (lf 1130507971080994852) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424633) (lf 101165136855062) (lf 3424633) (lf 3424633))) (node (node (lf 1026915284114751620) (lf 13422362664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323595) (lf 8265060189303468556360) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056379) (lf 1130534362313244752) (lf 2056379) (lf 2056379)) (node (lf 112156226453515) (lf 7010528450110397169700) (lf 112156226453515) (lf 112156226453515)))) (node (node (node (lf 79791760605869320014209030) (lf 109957203165208) (lf 936859785516154954) (lf 79791760605869320014209030)) (node (lf 1466419) (lf 1035922479141011500) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 9150621011627589025888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3457321) (lf 972886377069330440) (lf 3457321) (lf 3457321))) (node (node (lf 47832446984211) (lf 1026906483658752028) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992669) (lf 136347495612468) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777123) (lf 1130488178931875862) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408215) (lf 972858889278324756) (lf 3408215) (lf 3408215))) (node (node (lf 4228112407) (lf 94563771711528) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 900822186095870010) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 1130534359494672422) (lf 811091) (lf 811091)) (node (lf 85763786211339) (lf 1044953870872805398) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 1333091880732508196) (lf 126450683035688) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731143) (lf 9150593976835685220424) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 81366008102920) (lf 3162371) (lf 3162371)) (node (lf 15301640203) (lf 7674737337554715590692) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 112711552966797) (lf 7114244120) (lf 127556905418820) (lf 112711552966797)) (node (lf 11363716796102272647188) (lf 125355869110316) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332689952801) (lf 16845283422) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 6493929530858903093260) (lf 3473717) (lf 3473717))) (node (node (lf 18143619751945) (lf 102265050841116) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 16643981364) (lf 175926222913568) (lf 175926222913568)) (node (lf 1117020816129425608) (lf 137999044313114) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490145) (lf 7010456384819777716246) (lf 3490145) (lf 3490145))) (node (node (lf 2885984291) (lf 125351036878888) (lf 2885984291) (lf 2885984291)) (node (lf 128107668971721) (lf 102261695660090) (lf 128107668971721) (lf 128107668971721)) (node (lf 958565) (lf 1130514568956166192) (lf 958565) (lf 958565)) (node (lf 94560953106443) (lf 747687700647411744) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 26941055131685) (lf 819749693805723692) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 13690945612) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 972859988789870600) (lf 3227913) (lf 3227913)) (node (lf 3489988632) (lf 101166210383910) (lf 3489988632) (lf 3489988632)))))) (node (node (node (node (node (lf 548869) (lf 125351036780568) (lf 101166210596902) (lf 548869)) (node (lf 11068262641749675245580) (lf 94563771777068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 91262015504392) (lf 3195149) (lf 3195149))) (node (node (lf 918828892453707908) (lf 126450683035672) (lf 15570026564) (lf 918828892453707908)) (node (lf 34638307581975) (lf 864791188308672564) (lf 34638307581975) (lf 34638307581975)) (node (lf 12986944728738600517712) (lf 137999044263944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 6125012663782550487052) (lf 3522871) (lf 3522871))) (node (node (lf 10330573011789929414664) (lf 105563585773596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197695665) (lf 8412553067204515938358) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030211084331) (lf 138001058578458) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424613) (lf 855766396733489174) (lf 3424613) (lf 3424613))) (node (node (lf 11208532131) (lf 864791188308672552) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 125356808634426) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 1130534360165761072) (lf 7986798679) (lf 7986798679)) (node (lf 6040125451) (lf 127554354970656) (lf 6040125451) (lf 6040125451)))) (node (node (node (lf 872488965) (lf 109955995041816) (lf 127555698294832) (lf 872488965)) (node (lf 6936768500368374268044) (lf 7527109346167288709164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511405016791359471638) (lf 1117015860944044118) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 91264028819464) (lf 3293463) (lf 3293463))) (node (node (lf 1543675923) (lf 774704900767809564) (lf 1071984268219891786) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 918839882200645684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024067) (lf 138004682096648) (lf 6913024067) (lf 6913024067)) (node (lf 3522881) (lf 765688908775505932) (lf 3522881) (lf 3522881))) (node (node (lf 102265051635858) (lf 1026906483659030556) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235375299) (lf 112162400469046) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 16844881952) (lf 7315693645) (lf 7315693645)) (node (lf 3457393) (lf 6494019608349008805910) (lf 3457393) (lf 3457393))) (node (node (lf 55528894308389) (lf 12482723880) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 12885639232) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303956054201) (lf 1130514570432561222) (lf 141303956054201) (lf 141303956054201)) (node (lf 6040223755) (lf 972888576092618784) (lf 6040223755) (lf 6040223755)))) (node (node (node (lf 319495) (lf 100062672109592) (lf 111063023042628) (lf 319495)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 15301640282) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244321) (lf 118759604551688) (lf 3244321) (lf 3244321))) (node (node (lf 29138736029715) (lf 774704903586414620) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015911276699) (lf 1008918473160097844) (lf 105015911276699) (lf 105015911276699)) (node (lf 127558718603428) (lf 137998641659924) (lf 127558718603428) (lf 127558718603428)) (node (lf 3162443) (lf 675621310113693716) (lf 3162443) (lf 3162443))) (node (node (lf 103364630364308) (lf 9150611967044938924060) (lf 103364630364308) (lf 103364630364308)) (node (lf 56630687883331) (lf 9150611981338590085174) (lf 56630687883331) (lf 56630687883331)) (node (lf 202317522370640) (lf 1130496976098770982) (lf 202317522370640) (lf 202317522370640)) (node (lf 3187075) (lf 936831191234412566) (lf 3187075) (lf 3187075))) (node (node (lf 10846928731713944436742) (lf 1035940071326973992) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114362968260748) (lf 112163608428616) (lf 114362968260748) (lf 114362968260748)) (node (lf 2105595) (lf 666609712007053320) (lf 2105595) (lf 2105595)) (node (lf 6040502283) (lf 7969786163542802956324) (lf 6040502283) (lf 6040502283)))) (node (node (node (lf 1155085) (lf 112155958018072) (lf 127557308973136) (lf 1155085)) (node (lf 3959873587) (lf 1035922479141044268) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 1035953265735155812) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 972891874627551240) (lf 3309867) (lf 3309867))) (node (node (lf 12215050386) (lf 819740899860201500) (lf 12215050386) (lf 12215050386)) (node (lf 1432179870104240158) (lf 737332) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 135805324288199) (lf 1130496975025029142) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 6494001592850987663380) (lf 3359067) (lf 3359067))) (node (node (lf 35736342732825) (lf 94565113888808) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453641) (lf 8265060181606887161914) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023651) (lf 1130512369530224682) (lf 2023651) (lf 2023651)) (node (lf 6039994375) (lf 747682203089240090) (lf 6039994375) (lf 6039994375))) (node (node (lf 58826892337187) (lf 123152416636968) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436448841) (lf 13422641224) (lf 5436448841) (lf 5436448841)) (node (lf 3252619) (lf 936830091722391560) (lf 3252619) (lf 3252619)) (node (lf 16643981323) (lf 936838888755429412) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 286739) (lf 94561490010136) (lf 91265773895718) (lf 286739)) (node (lf 11068532859376786243596) (lf 94565113954348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14497235092) (lf 126457528238156) (lf 14497235092) (lf 14497235092)) (node (lf 3326221) (lf 118753161641992) (lf 3326221) (lf 3326221))) (node (node (lf 9961593097067841011718) (lf 1026943867054456856) (lf 7969930297422576746566) (lf 9961593097067841011718)) (node (lf 11437512784544503578646) (lf 1026920777309929524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345441489) (lf 138000118136840) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473723) (lf 765688905285763084) (lf 3473723) (lf 3473723))) (node (node (lf 32437539397651) (lf 8265042150715703230492) (lf 32437539397651) (lf 32437539397651)) (node (lf 1153027620096901296) (lf 8486367065097252634678) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 109412288176133265261609034) (lf 1130514567479771162) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424615) (lf 127553415413782) (lf 3424615) (lf 3424615))) (node (node (lf 12013854883) (lf 1008906378532012072) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 900825484362317888) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130743) (lf 12349038686) (lf 16712130743) (lf 16712130743)) (node (lf 327691) (lf 93464796938272) (lf 327691) (lf 327691)))) (node (node (node (lf 1409392645) (lf 123151745187864) (lf 96763332034608) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 9150422824656682041388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348761) (lf 1117018059967332438) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522841) (lf 792726996127137800) (lf 3522841) (lf 3522841))) (node (node (lf 1812127763) (lf 864776894657396764) (lf 1071971067906211920) (lf 1812127763)) (node (lf 12886417590) (lf 105560230330420) (lf 12886417590) (lf 12886417590)) (node (lf 15369789603) (lf 137998104789004) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 101164465553420) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236557) (lf 10469687324) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 1035927976699150390) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 118755510911008) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 7305703369191469744150) (lf 3391859) (lf 3391859))) (node (node (lf 88255274378863047984037892) (lf 105559156588584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140421) (lf 1026926275271098432) (lf 51132727140421) (lf 51132727140421)) (node (lf 1153058410315055288) (lf 1130517869235929162) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 100061598367755) (lf 15570026528) (lf 100061598367755) (lf 100061598367755)))) (node (node (node (lf 22541666230281) (lf 1035930175722176536) (lf 15570763844) (lf 22541666230281)) (node (lf 3288702993) (lf 8265060173910305767468) (lf 3288702993) (lf 3288702993)) (node (lf 51133398212635) (lf 868442) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 127556100014088) (lf 3162407) (lf 3162407))) (node (node (lf 10182728842672787832836) (lf 9150359765465805717532) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150619963546) (lf 1117004865827602484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 61029808365607) (lf 1130500273425743892) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457357) (lf 1044917586854330388) (lf 3457357) (lf 3457357))) (node (node (lf 2214846491) (lf 136349911810076) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 12214681654) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317387923504) (lf 137999849914406) (lf 202317387923504) (lf 202317387923504)) (node (lf 3416479) (lf 7674737329858134196246) (lf 3416479) (lf 3416479))) (node (node (lf 127005875298467) (lf 6040502312) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 13422477384) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 765688905285599240) (lf 2105533) (lf 2105533)) (node (lf 704523) (lf 936849888569327652) (lf 704523) (lf 704523)))) (node (node (node (lf 80999653353768227677749252) (lf 1035940071326973976) (lf 15570763870) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 8412724198492798189612) (lf 12282388643) (lf 12282388643)) (node (lf 53332690001951) (lf 136354743648356) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457325) (lf 127557845057544) (lf 3457325) (lf 3457325))) (node (node (lf 12215050386) (lf 9150404801462079504412) (lf 12215050386) (lf 12215050386)) (node (lf 12953575607) (lf 1117015860944044084) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266394278) (lf 1130512368188047382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 936849887495585812) (lf 3490139) (lf 3490139))) (node (node (lf 53330676293657) (lf 102258474123304) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 1008908577555529786) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056403) (lf 138004279935018) (lf 2056403) (lf 2056403)) (node (lf 196619) (lf 101165405077530) (lf 196619) (lf 196619))) (node (node (lf 10994736873683535806474) (lf 125351439925288) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123709085556937) (lf 1026932871938097228) (lf 123709085556937) (lf 123709085556937)) (node (lf 3449251) (lf 738672804676943880) (lf 3449251) (lf 3449251)) (node (lf 918820090991050776) (lf 127554355445796) (lf 918820090991050776) (lf 918820090991050776))))) (node (node (node (node (lf 1204357) (lf 94563771711512) (lf 972868785286086694) (lf 1204357)) (node (lf 95119232770189) (lf 7379517379178834346028) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106587159) (lf 123151745499222) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260687) (lf 101166075904008) (lf 3260687) (lf 3260687))) (node (node (lf 5435957261) (lf 15033171992) (lf 1044953874094030918) (lf 5435957261)) (node (lf 101717107957911) (lf 12214255668) (lf 101717107957911) (lf 101717107957911)) (node (lf 17181712592) (lf 138001460477960) (lf 17181712592) (lf 17181712592)) (node (lf 3244351) (lf 7674584201973245181964) (lf 3244351) (lf 3244351))) (node (node (lf 85231410240267290920763402) (lf 918820091662532636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570601027) (lf 900819987072614454) (lf 5570601027) (lf 5570601027)) (node (lf 1941613) (lf 138004279803930) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 828752501456273430) (lf 3441003) (lf 3441003))) (node (node (lf 8338730055520019054755) (lf 1116992771199516712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 8265060184905422045248) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1693419988264583256) (lf 1130512370872401982) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 864785690750451723) (lf 114361557975072) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 4630683653) (lf 426008) (lf 936845485825196080) (lf 4630683653)) (node (lf 1564849) (lf 864785692227010604) (lf 1564849) (lf 1564849)) (node (lf 66526963769417) (lf 15435874390) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293467) (lf 891809487940616200) (lf 3293467) (lf 3293467))) (node (node (lf 12013707411) (lf 1008892084880736284) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 109957203165236) (lf 136352328261814) (lf 136352328261814)) (node (lf 55531981545509) (lf 1130500272888872972) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 127555697999884) (lf 3162439) (lf 3162439))) (node (node (lf 51129505521677) (lf 85769021243420) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 100062672404534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960551) (lf 138004682096672) (lf 7449960551) (lf 7449960551)) (node (lf 3252619) (lf 909828289865531414) (lf 3252619) (lf 3252619))) (node (node (lf 125355869642914) (lf 105560230330408) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132458639373) (lf 136352327729216) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007723) (lf 972891876573773904) (lf 1007723) (lf 1007723)) (node (lf 102260621656075) (lf 7969741127546529169444) (lf 102260621656075) (lf 102260621656075)))) (node (node (node (lf 79790579942186610048679940) (lf 1026926274868150296) (lf 108863999950918) (lf 79790579942186610048679940)) (node (lf 11215908654132547092496) (lf 112161729380396) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 104576584825608357357961290) (lf 9150612004428334268512) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3309863) (lf 6308790280) (lf 3309863) (lf 3309863))) (node (node (lf 85771907383428) (lf 85767678754844) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 125351037157428) (lf 12685107357) (lf 12685107357)) (node (lf 13208400242012121219142) (lf 1130514567077117972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 747678904554356756) (lf 3342673) (lf 3342673))) (node (node (lf 2080595991) (lf 864785690750451752) (lf 2080595991) (lf 2080595991)) (node (lf 126457260597442) (lf 864793389076840506) (lf 126457260597442) (lf 126457260597442)) (node (lf 1007715) (lf 1130522264866586662) (lf 1007715) (lf 1007715)) (node (lf 3539325) (lf 7969930271034297679894) (lf 3539325) (lf 3539325))) (node (node (lf 22542605918217) (lf 704552) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 8412724213885960978504) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 76972122275848) (lf 17249018049) (lf 17249018049)) (node (lf 123152416636939) (lf 972867685371641892) (lf 123152416636939) (lf 123152416636939)))) (node (node (node (lf 95118293049477) (lf 123151745466392) (lf 972886377069330500) (lf 95118293049477)) (node (lf 837769598262853778) (lf 8486529189186280128556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332690051153) (lf 137998105485324) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375413) (lf 675616912067182604) (lf 3375413) (lf 3375413))) (node (node (lf 18143619768329) (lf 837755298369716252) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 15301640244) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608659657) (lf 137998776385558) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375457) (lf 1044953870738587668) (lf 3375457) (lf 3375457))) (node (node (lf 87046201075363972919787536) (lf 5771788328) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119311039013063) (lf 1008908577555562554) (lf 119311039013063) (lf 119311039013063)) (node (lf 1728691) (lf 1130507971886301232) (lf 1728691) (lf 1728691)) (node (lf 85767946993675) (lf 8781559990880253329434) (lf 85767946993675) (lf 85767946993675))) (node (node (lf 12550758563) (lf 15435874344) (lf 12550758563) (lf 12550758563)) (node (lf 15034097864) (lf 1008918473160212556) (lf 15034097864) (lf 15034097864)) (node (lf 3383707) (lf 82467935666184) (lf 3383707) (lf 3383707)) (node (lf 85769020735512) (lf 7305703377987562766374) (lf 85769020735512) (lf 85769020735512))))) (node (node (node (node (lf 1597587) (lf 1116987273641295896) (lf 101166881472560) (lf 1597587)) (node (lf 103915728511117) (lf 8412535047308448284716) (lf 103915728511117) (lf 103915728511117)) (node (lf 65427317907527) (lf 737366) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277077) (lf 972867685371379720) (lf 3277077) (lf 3277077))) (node (node (lf 3288604689) (lf 126450951569432) (lf 936859779476357194) (lf 3288604689)) (node (lf 135802102669463) (lf 102261695397940) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181475939) (lf 138002668584968) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193))) (node (node (lf 102814874558611) (lf 918820093004709916) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 918834385582129206) (lf 13624729795) (lf 13624729795)) (node (lf 7315742765) (lf 138000118136864) (lf 7315742765) (lf 7315742765)) (node (lf 3342703) (lf 8781388851895389683734) (lf 3342703) (lf 3342703))) (node (node (lf 55528357404707) (lf 1026922976333217832) (lf 55528357404707) (lf 55528357404707)) (node (lf 1671371) (lf 1035933474257289280) (lf 1671371) (lf 1671371)) (node (lf 136905775456441) (lf 1130534361105285182) (lf 136905775456441) (lf 136905775456441)) (node (lf 105557411659787) (lf 130854232637472) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 11074183301) (lf 100061598367768) (lf 972881985465417790) (lf 11074183301)) (node (lf 1958059) (lf 105564659515436) (lf 1958059) (lf 1958059)) (node (lf 12691792317210438467608) (lf 1035951066443415642) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3490077) (lf 104465953177608) (lf 3490077) (lf 3490077))) (node (node (lf 14161207443) (lf 774704901304713244) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1117002666804314164) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425509) (lf 137998105296908) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 8781541968785162420236) (lf 3293511) (lf 3293511))) (node (node (lf 10478164980977407000588) (lf 8486511165991677591580) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 1008906379203444790) (lf 1630279) (lf 1630279)) (node (lf 1648378493627318350) (lf 137999715909668) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3449251) (lf 127555698081814) (lf 3449251) (lf 3449251))) (node (node (lf 125355869642884) (lf 112155958018088) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082829) (lf 8412634141893413404744) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007725) (lf 138003205570648) (lf 1007725) (lf 1007725)) (node (lf 112157300195339) (lf 7969759141945038684196) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 106507) (lf 1008916274136809496) (lf 972888582535184458) (lf 106507)) (node (lf 3691421747) (lf 94565114232876) (lf 3691421747) (lf 3691421747)) (node (lf 6510321755) (lf 126458870415456) (lf 6510321755) (lf 6510321755)) (node (lf 3522857) (lf 108857959956488) (lf 3522857) (lf 3522857))) (node (node (lf 47832447049751) (lf 1116978477548339228) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 704564) (lf 1564735) (lf 1564735)) (node (lf 128108608643271) (lf 82471626735638) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 127553281196052) (lf 3424599) (lf 3424599))) (node (node (lf 6375596055) (lf 94564040146984) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 8265042167208377647162) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 1130500274902138922) (lf 811059) (lf 811059)) (node (lf 2684551175) (lf 8781623039076013375510) (lf 2684551175) (lf 2684551175))) (node (node (lf 1333088032240467976) (lf 7114276904) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449862223) (lf 123158724870216) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 738671705165299720) (lf 3187075) (lf 3187075)) (node (lf 15435874315) (lf 7969885242734605287460) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 94568470126724) (lf 136347495612440) (lf 972891874627551300) (lf 94568470126724)) (node (lf 1387172460461588500) (lf 126455380754476) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332555800657) (lf 137998104625160) (lf 53332555800657) (lf 53332555800657)) (node (lf 3506485) (lf 7969669056758351577100) (lf 3506485) (lf 3506485))) (node (node (lf 48930482233365) (lf 7527136358968959959068) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691421881) (lf 7084387493895012302902) (lf 106115691421881) (lf 106115691421881)) (node (lf 136355080093924) (lf 1130493676758532122) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 7969687076654419230742) (lf 3514795) (lf 3514795))) (node (node (lf 3422855203) (lf 126450682724392) (lf 3422855203) (lf 3422855203)) (node (lf 118761216090310) (lf 12482986042) (lf 118761216090310) (lf 118761216090310)) (node (lf 958517) (lf 936845487771353136) (lf 958517) (lf 958517)) (node (lf 3489988619) (lf 792723697592205344) (lf 3489988619) (lf 3489988619))) (node (node (lf 26941055131661) (lf 837764092583641132) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 8412724216084984234060) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 127553415331848) (lf 3260681) (lf 3260681)) (node (lf 102258474024984) (lf 891813892429758502) (lf 102258474024984) (lf 102258474024984)))))))
set_option maxRecDepth 524288 in
private def p31069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2032330c1810cc235144fc468781ce043c120856d0aca32240ec86871a5643ec2798d2909aa27da343c687047a347a8dbc39f19760e940138070a36b03cc07051b383aa07646454d3b840607fc69d51ab853603b28d2c6470bfb1cdc2fe519d808e1844327808f07b20f7432181d922f614f44fc4643993a43ec64d45e7808e07648ce40e7821e09042f3829b047a351c07381bf1a0234742e5801f01660e8c66581471aa604b4286893708a635622f3c2410c8646ac67285e702a23472321c0632369179e1208ce5008a043c8d8808f0c2218542ef85e70c86188c11e8d471a3a46cc8d280450b7a0384071828105e60bd40bb8d59084211ac6a88c4f21f614346a951b5847a351a8d9c0f7191946c61ec83dd235f354c87d8d50a35b0114047916901c946ae04d8c8ca34b029405791a4a35310846ac51a78eb21a22051c09b012a028c8a88c7ea34b44b46804cbba1f60e7c65d83bf1b51468e04f809b191146862bf8279224216628cfc15102ae33f2658c1fd196146760148056a337354c26a8da68c0f1d2430351999aaa454465951979a02343c26a90fb1a19435e2b185c521ae1cb28a9c56322a61c0a8cac537189d464e01e807ea323018c023818122f607bc328918f8e92198a8aed15d0ca546360a7812f2317023c03891898c221d1c302514b8b7a2e2235fc3d907ba369a2f5c64f0cae177c2f585f90d7e452a8c3c5e7230b18540475183811e184430a85df0bce17e435d914ba296016a8c0c08f069a18548bfc7370d7545f602380491aa145ee0c081c8a2f30f641ee91779afa43ec6bd5175a1f636aa8b9cd0d21f6343a8b8c057000603828b7c06f04ae181c8b6c7490ce945ae39b8622a2d3188c8aec7370c2945662a28c9ea297001c1a6514380c2018c68140a38146026c64f514180ae44e604791430bf118d638e86349a8b16f40f489a68d0f14344fc4673834e3082087c10f046e361a087c10f1a8a172c2e48247047a08a2330c0470b7a023c8a2861505ea179c17986530502071a087c2411a6e45a46a2821b1b0e329c04d82171ae235740c0804722724564095913b1a3200f4040806303f616f48a5868705e60bd412b91410ce636f42ef83bf0bba19846d28db503da00b418a810f002944e68b48d450436361c12091391ab9456669b8ca722d235141208d5d0436361c2de868705e60bd48ae4687a2d2351410d8d8703b2085c6b881810502456434351699a8a08dc8b251678e9218c28b2c5cb0b9208f411646b78e8e1ada8b1c3cf0092056c04786110c2a177c2f386d30d760fb4235834a9b271d243094d459a8a364a8b0c64302e5456e04f8171011e450c321513b8b7a04926a2d13b047a35c42de8241046e35746c381fd03fe3514660803d00fe04ac8ad82f305ea34dc653915da2ba03f407b8cdb19f6457e05980e6a2bb076404f914b008e05c432385e70bfa015c0168da4a2b708f46b8913b046e361c0fe8d4503fe33041208d5d03020a0414d915b19f5456602381c70c9e177c2fc809b2296456407b800300ad456e01e81b5003a44b468c8157015e34dc6539159808e03dc0ec80e1038e189438e8654a2af038402b86218c421d1c2fc5155874a0e4a8a9c7590e5945461df839ea29f17ac32b47158e9e1c528a6c29b01cd451e32b808f0bd618620dfc5bd228d06de0db8019037d452e2de814f02a234648a38cfaa29306040e346878d0e33ea8a3c0bb0251451612b808f0ce6450e3a38610a283028c12b86730bbe184404783cd079e44f289fc3db07ae44f66d690fb1b6944ee12082371aba361c4b5913983b2329a393c5490be317c43935137899244d600d802103691d2e3a585c4a26715bc2065131902e10c4409512f87c20f12896c5bd02511a1e14d8d928beb17d434345f785861a242fb87390b31446688c86888323063c0c88578a2571114894c4f90b55449e2338169091144962c08596a247044409d5113a2261a22890c73b0cf31d3c33c45ef8e7a17bc88dc6a105f1122e2e2848b22361d3288fc58f0bae0ab42d745f38dfa17cc35282faa23b05bc17d46838eb21a0a88dc74f0df144663ac8676a1d709ec33dc5c521d619ea398c0db051d1b9e39885628c731b9c3ac86388c5b17cc316511780aa10cc6fe51158eb21b9a889c7590e711b6e3ac86daa22318f4887c73f0cf544362c5842f01b61092885c52d0789442622185d50b55441e19a80150d5a1d1c2ee51058b2e121c881c73d0e7e1bea880c18b031243ca87fc2cd047a43ca87ec0b701ad0e6e18f839aa1f70c7c1d150f98166035a87bc5d50b6543d606b801d03750b462de82d505a143ce2de82d0a1e30b642e950ef8e3a189226fc4df09ce15e2876c5c50e0e43ae39f8750831b062c0c68578a1d316342d850e78b7a2e2a872cc9d08a6328a871c5c505f21d343a7869e8b37161421d859aa1c30b742e950df8ade437616d85d2a1b711842dc838d0a3a115c86cc5c50dce435e3ac874aa1ab15ec2cc84bb21a71cec382c74f0e0943462dc84610a560824867c5c50cde1ca43a950cd8a62174a865c5b908c20e3422e50c98af6160c21a859aa18f030c09150c58af616142cd50c3880e102401150c18a4a09342a750bf8b76099c17082c0a17b117c2dc846b07f6115a85dc52308ca0ee285cc24d0a4a08222cbc57b0b2d42de1f383eb1809) (ReplayFast.packedGroup 6 0x47048dfd1bf1a31460e2868398a2eb17f436a51738a1a2e2a1c8c2bf0022004c08e839103e10a2e0219182850b0a2c14290d6a2e343ec6d8515d849609344dd46bf8d7e36b41ea8db4a2af18440475147a2a2366289fd1431a06060468d4d9387ae0f6c8b94d899b0a138c6bd4d3f857e2dda69ec3d707b6366487d8d969a6b45d46d84d3185ee2e9a663c4d5198d349e2da85bd057e2dfc1758b8b08a61144226850b0a0e354c63d8d2385120a0c86b4d1ba28e072267fc50d189d1cbe3a7872f0ac533f62de8b3905c22dfa67cc03f01ad33ae6cc83151b29338617088508f93171c031805f00ca347c65a8d69237a454421084971ad611f43e44cd1804e00a465991c31995331e1b1834c995f02648d18d208c4f010c30086f50cae071c007800522ad180602186010c4e45c2654c3df227d1a6e8ae81ca8ccf1c7434c46199a3e1a6c68d433d9aee0a1c674429ba2d618ca025c04b0536348a174c015011e364c2f042e58dea199a14dc0fd01ee33448f58cea809748240ec85950b96171c0258d2101fa03dc6678ce924264842025c5952412075c025804f00aa0b941748d3d1a360a6c30c42e980861a6c17480fd01ee18640df829b22860cf214dc29b1b110cf60df85cb19a6476401f80b3029e035c0a48d9d1b2a086c04181b7036a0e9425a8021067a1abc3a48613011e0f5c8e9461981ee344c676830119f10ba6692830105710b9690481d700aa172c2e485bd05ca031408080fd19c234c469a8d1b037e1a6c0a38cfd1a3e474415f8caf195223cc1be8d270796485c69642e58b2a0ae430c869b05be1654025804f00aa010c2b8856505ea33fc68f8cc700c60ad414082ab037e33f40ac82e905c933fe30c85950096013c02a8043056a054c17a869b05be15c42b28281055633fc6b68cd905cb06fc2e5803f0166035c0a4821b010606dc1d284b51a2a368c15f833d05ca1abc3a4869499ff06fc34d914302a60bd41744cc9a432346234dc18923f518662ca920903ae013c0218cc91a3603dc0a98ce3037e02cc67f8d3f01d60a0415c82f500c20ba6174869b0dea186404783df047244fa90cc2bf1ae1485e1d988f48d631cdc3585215837648360c4822ca41708cc6a35209a412352c906920b242702cc8a6520da412352c2ca91eb2419484618682b8a41f0afc17546c18d3a1b02906c5710aca0aac15a520b9a3a03dc6725209999603f468e52078d361bd431b5189a312023a902c03d042e480e0c481b4a403184c04751ff9abe0afc6bb51fda3660bf28fdc5bd042207e2670c0f319c147e614c830c9a27345c68951ab807e46aa8fbc5fd0c1147d615f81ec88b3117c1fd846b08b147ce2358c58a3e3018c0f651ef84920bf28f6c2350451470668391c111451a2e3a7868aa3d345ac32351c1a25a02d40df91c11986338607e8ce0a3cf0a9412082a699f303dc8f48cf89a0f321c8f38d07198a47ae05980e8a3d316a415c51e79146337407b8cfc8daf1b5c34e860e8c1b199c37a860ca3c30de41ac51d18436464a8d9c73d0d41341e64388a316b303f467e45f78b96341c2fb8cc5028e253445180cb15f517de4fc85f71a0e46cc5a781bf23c2171c2e591d116b20b7c186823519ca049467181d7190947862e385cb23a22d6416f830d050e08d48f051e58b32478e2e2873b0e9e1d328f0cccb01e2228a8efc67d0cbb1ca432e51b38bee47445ac82df0b96171c5a7830d19fa06fc6708287046a3472683d1b31a0d345e68b8ce10206321268bc0fb01f23222689ccf51a6203dc6504d07a2be33744518c8701f6341c6898d170b520ad22fbc5f721cd36262de830105e517de2fb8b4e824b16f409481250b96007400b80b5036a086c0a640e781ce3522374c74f0dd135d627a84c48d130de41f945f784ce16d43448c750af616142fb468984ce2bec2bf89f90b6a0b0c34487590cee477c6c48241046e2bec6a58d7503aa09e28efc56d0b9215bc57d827904f606640d380c518da13142d4840ea3bb094417c473d8e7e1cf28edc619011d476668481bf19d9475e2bf80f104f547562bf826104f5474e1d18d98a3a30bd48e890e696b316f45ac91d1969e0b845da51cf83e2199439b8653239b45ec8e5c4cd0a8147261308278a38f16f40fc91c5803a44b28e1c5bd016a050c09351c181ee03cc6634cb1996225aa8dfcd030a1a343a658c2411962352c0ec8c94a1cb43946434cb19962091407351bb87b60f5c8d751b983b634e28d9c0b5225946ae0c381b4995346ac8d98ca9025a32b28d9c133025e33128d5ccc719fa04c46574cb1848a32c28cfcd2b02a233c2658c5df19624674896801d002e06d48d9896aa33b467c66e814f19c132c62ef81bf1962056c69dc14f1a6532c66588c869a53347c0a781511a0606fc6734cb183b225aa2efc2470bbd1a1e0f7808f1b26198a2f1cd3b196232d22efc687021e039c8d585df0bc60f641ee86428bc7043c07391ab0d0e177c04f8047048208f46478063011e198430985e30cc634a4125818100c615b42b281ef0a1a327432190fb09aa13cc53f4d298302018c0fd916503de143464e915122b1177e11e81d9013e011c8dd91b907a60f641ee91bd233a177c2fc91bf1a5233c28dfd0fb197633bc01380f700ad46f66b490fb1acd46ee031876101ee339a8dcc1d9013e19846738d2981ee)) (q (ReplayFast.packedGroup 6 0x10c04786110e8e181422882411aee151420f914688a308d418d42e782b6018415f823508a20e8c1888021046a079487d8ca90086172c2e485bd011e142c30886150c2e1d1c39b871d0da61aec34c8b8905d60b9c2839151045a28c463c8c77049a35ea63cc281099a074a63bc043069a09341b18d788a0f16f42838d80971316f45c590fb1952010c29b85451af60d9c8c3834f062211ac90883a08a1732a4021808f0c2e1c7434c85bd1b0e0b9c283c251134d107e0ff92170a0d0c6e03a828502260c6c285809b012202748a38237083d142e089828500ea0c6c2f183a3062243ec654815b00c2010c04786150e6e1aec285823718ee353c26a80e68a17044c2f18043243e35346638d948637159487d856d09e632a40ad8061008616f415f831b011e024404e8cbb24522e2426a9198863715942b684f302b616f428586170e3a1a642b2856d09e60c6c6ae40e781ce352a63bcd971aa219846bd431b8b7a2e2417581c3134d01d603a831b047609046b1431b822601d42f18ca902b6018418d823d0466487c6a68d7709aa026c0ec92391b29178e0878d9e863701d46b1921d050a08dc1cf83a3074a0c448b1922e80eb0a140898ca902b6018402185cb0b920e7c1d183a50042006c1888075047608d490e8d651abe458c0168363013632d404780670c2208b43a386050d5a01cc19b85e3096a06e203ac285074600842de831b046607e403a84518136027420fd23722a2360203ac1fb0226159414290fb0ada13cc1cf844d08a232a40ad8061008616f404786110e8e17e463d841f07c2454428580610086023c30887470c0a0e7c1d285b502220af403a91b7196631dc65b84d503b2473a20fc5c90b7a0f2c03e8c79083d31ee0218d5d1b5a361c6d281d9005a0d8c02d431b850a0e8c188839f074a044c90e8d7122c60c6c0488cb498f30444285cb8b0a6e2e22283c02700e5107e4a6853712950c6e0898ca900c2056c021808f0c2a1cdc35d86110e8e18142b2828521f615b4279844d08a216d42de921d18f2351c26a8c711712044415e8519063632d4013921700e10c6e0218367230e0d3c18d841e850b114c0898ca902b601846938d69050a36641208237231a3682142c4531a4e35a40898db518f611342288ca902b6018402185b50b7a0afc5c585070a16348c11a8d7d0136023c30b871d0d320bac140828523c1348e08984531b6a349c6b482bf1952056c03080431aa60604691808f1b660a0414391e181da48826d9c0430b7a0bac34b873710a2194c02781c69a47114c6a985bd057e2e2c285850718f61134228815b0b6a185c38e86991a460baa693c11308a632a40ad8061008608f41198d991afa026c04786170e3a1a6469382e705ee34aa693c113195201840ad804308a608cc6be809b0476354c0ec8db5047a36646938c7b089a11442da82bd239e13348cd91e11b65473e04786150e6e194c68d81cb030a0a242a190d6a31b02646954daf850203b2693c11308a632a40ad8061008636bc04e808f0c2e1c7434c918d1ad2349c6cc8241046e36866a98d7d0cc307643304d2788a636bc6da8d27046a3682693c4531a4e36d28c6cdaf1b6a08cc6d0c5451af9349e0ad8d268227018402181131b42463487d823f1b5635b46d1802d06c6473c6dd9151197e024411c82431b0635640ff818103b207b402d85fd0cc9473e0308043013a0f3c11c8243048a360c6ac8d9d03b205646d4518d9b42044c03080431b6208e41218245047e360c6ac8d9d1ada026c0c081d902b246341c791cea31b010c918518780860d9c1a64da180c2056c22982390486091411f8da11ac6487c6cc8d770746026c18891cb1a9d36866d083e1047e090c11c845302b6044c030923321f645441d18311245e48dc0218541099a353c6a8918d1af5353e02183db230e353a91bc09b012232da6a7c0430d76194c1a683631a9e35e40c081d9039148be229815b00c2010c65a8d5f237a351c6b28091004e0f6c0ec922ea46708fc1218239008635a46be8d53231b07640c08541099a072432987370cca1a5c0f6824d05cd3686121823908a6056c030918d246643ec1cf83a3074a0c448e58da0a45f0d8c6d4d22f011d36860ad8061246e35546c08da91b42076404d83db24730d8c145523782b60184021809d07a2458c6a88d7b030248d60ec8d1aa467010c6d78d7d1aa602741e8818103b248c68e58d1aa31b08fc229918d2379462e0fe8cb08227044c8c582451b39462e15f823f1ad9044e9188113048a487a089d23108a60444089806100860f6c91983e1048a451c6cc8091004e0e7c1d2918aa467114c91885c924660e7c1d183a506220f2c033824522c6451a919c2451b3148c615f9231047e4872918c2bf231b0f6c2298061008648c41f0823f1ad2347c65a839f0132009c1d2918ca463114c2e49231073e0e8c1d283110796019c8b1823f1969458e030809d06ce458a918c23f1ad148be30a85fd00b548b66e0842119f548ae65f91511b7548a666091511b79451e6ce8d9b1972114c8a34cb59ada32d46b5845322a235a2913c391230548962de9223857e2dfa8b9c2bf0b7a45ca910ccf708a633c290fcd971b3a43ec2298d98a43b46f42298d6ca4370d8c6b2521999ce35b42108c1ea42f0e941cf5211874a0fb2904c0f301c5107e20f90d6a3f7) (ReplayFast.packedGroup 6 0x12a073c1f11aee056411f804b8a12357a003c4cf0226001c0878545009501760ec80e6809701740f88113000e043c15e80610086012c047815b1b05012e30987490d92012c1c8c23d1abd012e87d8d7d00ea01848c183151af1001e02585450226001c11d8061008601d402e804b1712056404786130e921b2433186310c221d1c2fc810d0721001e269811300962e24025854502260184021808f0c221d1c2fc805d009644f46ae81d9000e016c1b68da4800f0184021808f0c261d24364863100ea00940038003000a009c1c981190c3233041d2812b03f6021a30cc0610086023c30a87370ca601d40ec9145038e0a0467e4391a27a35c466483910d360f9c1c9404b83e2017403a8d771af61a6487d823b1afa360c0ac80610086023c30b871d0de6184c3a486c90c221d1c2fc811300ea11c41f583e900960e4a089c2450486134c02e81f100c2044c6a6823f069e358a089c0610086017430c808f0c261d2436486630c6218443a385f903e201d42a08113057e1a6c08e8011001e0f9c1418393235d044e02e8541047e044c2718d6e8c3307c40308d7702b208fc1218d5f1a920d3e0c082898506150202ec1f100ea15b42b2833f00ba0a24120810f09e615142288d488513134c02e8289047601d40f88618851307c402e807500c2010c1a7808f02b20a242f1434f86ce184430a87470e6e17e435d8653069e30fc2a280431aba48b40ec805b000a36bc0e34c3f867e15942b684f31a9211446c3405d848a090c269836700c2010c61f808f0c22184c30a87470e921cdc2fc86310cc61aec32985090d360afc6a681d92292016c02e8281000e0d2c06d80ed19d91426030804303e2023c30987490c62079403a91ff023a02940578508987f30fc1b3823f18f301846a381d9239631da61fc1f1047e357a30cc69906ce0184021808f0c22184c3a387490bf218c433186190d360afc5c4c5450bc51a6e03a806100860474001800f00b6092c0f646998b7a47fc5bf46199abe15146b8450b9b061084674450981d233a20f8c23503e1141e18c918289a705640ad8d9c899f0f3c28341f1846e07c21ccc69b011d07c60f880750472178c1cc8d9721f636641198c3e8733178c6a6856d0aca0cfc26741f180ea07c411c8ca91b820f741ec917118f107c603a85bd03e22dfc15f920a83e305640308043073208e404786170e3a1bcc30987490d9218443a385f900ea16f40f89223067e14242858159047201d42388475046635ac269835d07ed134e23a807500c2012c1c983a507e9012e5ea80430ada1594188800706b6016402d84ef09f2012c62841f180ea15b42b284f318f211440f8447388e6312c20c83451aae2f541be8d5a83e301d42de922303e10d3e0218367069d0e6603a806100860e6428384d31b3a365c0ad90fb1b3208e42f1808f0c261d2436486991711141e1e883cd1a69134e0ac839900ea01840218239011e185c38e86f318f2141c03081590086023c03a85bd09a631f491186170e3a1bcc30987490d92056403a80610c3131f61ae831106a5134e03a85bd09a6488c30987490d9201d40308233237a0e4c1d38d6498f315b42b28dad09e646546254c778086023c30887470bf2016c0028d1a987f33fc6b14b89a30628c61198d628d3343ec67546198a1211c41f283930a1708cc8de4509846635b2283cd5908e211f468e44d38c261d2431886110e8e17e40ac807500c2010c003801100b2016c08e811903ae0afc1f085c7092e18640b48c42873301d42b68565067e08e427983991a9a11442f14399879e01840218159011e010c1e78367067e08e430a87370d760d3c30987490d9218c430887470bf205642b2856d09e601d4283839907460c448ca918687330f842e3849706ce0f3c19f807500c2134c8c3919b0a6e0e62283c3e10b8e125c03a85bd1b8234dc0f8847d1a7d134e03a80610086001c0088319068e016408c8d2b02d230fa1a7c33f06960d3c18883190746466c6da44cf89e6114626a8c4a863709142f142e7811e45a407142bd8a8a35ea145c1d913ed0a262a28d76850b0db41f64177a34a05da141c043099a346c0ec8d8883e308cc6b84113847e359a03ac11300ea07c487d8dab05060af41458d9d1a76370414283dd00c2010c0c0823709aa0a2468d428b857a01840ac828a857b024404e922a8517370487d8dab07ba010c04786110e8e18141458d830a8a36ec8a8841f197d0a2e87d8dc11b560f74021808f0c2a1cdc32982351b8236ac0218d59030213540e68281050e03b467b4283822601d46e081f121f636ac1ee80611ada08ec6ac84d5051608f46ce815905050a2e03a8d6d013608cc6c142838476356414190fb1b5608cc145828983b2360a141d0fb1b560d8c6d141f180ea07c404c8d3283e3044c03a8dc11b6207c46ce823d1ada1434141828584823562141c075046e360c0ec89f883e3044c03a8dc103e208ec8b98d6c83e3044c03a8dc107b201840ac8043011e184c3a486631ab20a0c6b6850d057e06040f8428380ea35640898dc107b201840ac8043011e185c38e8699089e115463e85b50466360c0ec8543050a0bac87382890506142486b42858a8601840ac82bd239e134c26790d680eb044c142807506360b9c2288091013a09048a3445180ea044c142831b05ce178c654815b00c2))) (q (q (ReplayFast.packedGroup 6 0x4704021828900ca023c30a87370c460a2c0b0850d245a482466d4161808633340b08d6c85170c6c67d4289808635a46788cd71b62018c079842105cd0a0e6be8d5f0a1a361a0f6c007009e044c08d8283037e32bc2de8129014a02d419f86bf00860c6404786150e6e188c284811302360a0c0df83190b7a04a405285710aca0aac657833f0d7e07b414491c703f60a2a18cc565067e15b427980651b6a33c46d8919b08421f2a145c1d9067e15942b684f3008611c48a284d522960b841cc42899afa0cf4674850b00ca46b20f6c283037e32bc19f86bf00860c640f681f11afa018c0c0919b24690a0e19f85650ada13cc0038d191a021354003828b1a09044e12185070236133c14485bd0252007c0898d5106b6138c6ad41138236133c14481bf195e16f409480b5047e007c08981d90c4a18041ad828319e2184c66b460199de184c66a42838302018c02184cd050645ec1eb865719ee336437a828701e61802089c11b1afa35ec032811306b51896666861319cd044e6af811303020a0a144c0071a1e3404003823f1a0606040328d050136013c68a8d930511133e12184cf037e141c08d8caf0b7a04a405a823f063235f430ccd5319e2335c0ec8613850e03cc3134507800e013a18cc31907aa01942de8129016a02940df8043011e184430986150e8e1d2439b85f90bc2188c329841f0a0e14266728ccb23524822283c5bd025202d405281bf0086060400a8029199e330c0ec82872291107e2de8129016a06fc6af8ccd19ce107c6a344cf800e343c121811b000e34140038d0103b208fc681818107aa019404d8043009e48c220fc0f30bcd046e00391c10b7a08e408d8d090bc604a400f841f0a1a474a20fca31023708d400385bd0236107c87d84738746343400f8128883f046c11c841f046616f409480b5014a06fc00391c10086013c0f88451237a354c6788cd703020a1c07980e10c4a1c7432a8537039911462de8129016a02940df80072382010c03283d90a1a351c6668ce701e60a1c07086250e3a185c04780991a3d07c6003804f0b7a04a405a80a5037e010c6b88dc10722018c65486250e3a185c228808e8237159411c856d067e13cc0038043009e07c41c383a3003e0c448968d0b1a32465c1b183dd069a1f7c35d87370c2a023c048811b22a232b20f8c565047215b419f84f3000e47042b886bf083e06fc155823303da018c238850d233636c40f88cf088e316f409480a5037e001c0278cfb245a357414391ad08a3026469b441f84660e5e00391fa83e3108461b41ed8aca15b419f84f303e207b21c8c04319f6336c15e8d5c869f057467d8cf10637143467342bd850e46d20f8cd7109aa351a0f6cd4719ce0a1c5a641618842482208dc099013a34b203ac6b70bf1013e0ae816119ee06fc68a404b8e561aa435382fc800f01d4003888d009e2782003c07503e2001c025811b021e090402e81ed2361046e122804a8227046c6be404b80ea16f40259223000e044c6548d9c8227090c00381131a7a3672089c2bd0b7a01d402582bf022635640ec899c857b001c08991bb03b2012c15f85bd00ea2672089c1f1000e044c8bb811b87ae360a089c00703e20f6c6c1404b800e07c403a804b1952017407383dd07b234d2073c5cb0b8e178c6b8823b1aba0c3469b81d905ee26ba02ed1791b0d012e003823f009646f41eb8d6c80970f6c6b6400783e201d4025800701ce090402e89e081cf0914003c04b00ea018402184d3011e184c3a486310cc61b2408d80e7000e48942f18d9721f636642869183072e004400983a5023207bc09581fb03fe021465c400781ce046c00384d300c2010c025808f0c261d2436486110e8e181403a81131b36178c2838d9922a2107c65c41138226039e00380e7047635ac6b082bd1ace35bc1bc84e906b10af6073823b1ac607c403a85cb0b8e0af467e830d174d0af611d829d2431046e12180e6822701d491240e78236001c26980610086039c04786170e3a1bcc03a82bd1aba35446aa81131ab10af6025807503db07644f0411b80ea001c073811b0aca15b419f84f309a60184021808f0c2e1c7437981ed08e635620f6c0e709a615942b6833f09e601d422881f1067e0184021808f0c221d1c2fc8c7a823715942b6833f09e635542288dbc81cf134c0f88061057a039c08d834f1a99046e0308043011e184c3a486630c62012c0f88075057e047408d800f025607b40fd81ff03fa0a241c840e781ce134c15e804b047e46f46a38c7906ba0184021808f0c261d2436481f100ea150414183f30026455215ec2bd009601d40308043011e184c3a486310cc60c6c6a682bf023a046c007812b03da07ec0ff81fd072332cc8c98d388637185439b8653008607648e642bd809608fc6b18159243631e2073c007047e35aa025c00703e201d46c0804b01ce361c15e8d7b22ee08f46af850d13be36141bc8bd300aa222215ec2411a92361c2e5856d0aca17242de833f09aa13cc6248b7b0722079428681e91afa299c8a8822c81cf012c16f85350635012e00381f11b0201d403080431aee05640738d87011e184c30b87490e3a18c433186c90de6012c6bd9177057a08ec9138d5e857b35dc6c3815900ea360c089c47108ea313c2b6856507ee14dc1bc84ef1895012e0f88d7702b2039c03a8c3f0476) (ReplayFast.packedGroup 6 0x392071c04501c5038602280e0872701941c9407180be01c2370c3e9217509f62bf827c84f715fc13d427f8afe09fa13cc57f04f116662bd8598858316ec160445d8b721172162c5bb05890b0e2dd82c28b3b15ec2ce44bd8afa12f225cc57d097112ee2be84ba8dbf1cfc37346d98e7e1c3a368c73f0dbd196e39f865a8c571cfc31546cf8e7e1c1a329c74f0ca51b363a786cc8cd71d3c335463b8e9e18ea2f2c7370bc9193639b864c8c3b1cdc30e46c78e8e455a2eec7470bb91aa63a386c68d4f1aa435346938d521a4a340c6a90d0119c635486708cbf1aa432f46418d521902317c6a90c5d1b2637f86fc8d8b1bfc37746c38dfe1b8235fc6ff0da11aee37f86c48c7f1bfc31f46b58e521c62357c7290e211aae39486ce8d3b1ca4361469b8e521c222f6c7590bd90c763ac831c8d331d64389466f8eb21c32331c69d0e3d198634e86b4880b1c7420246498e3a19222f0c7490bc1195e3a486ae8c971d2432545c58eae171232ac7550b89194e3a685c48c9f1d4c2e246438ea217122b1c7350ac518c639985628bdb1cb42b144058db2101218ec6ab063900562f680148bd317a400a45e58bca00522f0c5e1002917762ee80148c4f15fc8e444598b721162312c58d2255188e01f90fc859b16f416642cf8b7a0b3a165c5bd0595187e1c3808e8c33001c3214617863e0d4a30ac0071945184e0038ca08c23001c64f4601800e326a2fcc0071931179e0038c8c8bc7001c645450b800e3222284c0071909141e0038c80899f001c63f44738a5a174a238c20d08a319f420fc7290cdd0e668b68662872f17641c8c2d921990e3e29883c483e3194c39b8696811f08dc02ec34f000e325c0038c9d03e20e3c11d85c70b960c3402e81bf000e32448d18c851912057417b8391190203c400381bf190a0114032913b025605c4324871d0c2e023c1eb8ca28723001c6478c910b9617248e18c7f045a07fc51f438f80ba06fc2b885650556171c2e581f1061a0aba0f8c23503e10d3e0038c9483e301740df85710aca0aac0f8433d834e43520f8c10d0bee001c64e8239194e14340f8431b800e329202ec05d01cd0c6614482bd800e4562145c0071939017602e82890b8e172c02e830d000e32248728d308513001c64842838c2e023a0f8c233191d072e0038ca68237001c64340e7800e325a046c537169d0176119805c81174624039405d801608e402e91bf1a0d017600385bd192e327465382bf0a1a43945be404f800e32240508c9e8017323c003c00b048216f402e81610016001c027823d1a05013e02780071a0a34040ec805d21f634341c380e7011a022c00591c1008615b42b281cb021e13cc8cb8d4512ca45ec8b285eb22a20d9c688405d801608f402e81bf0016072c08d810e83db1c7430f411b81ce001c8e08d290a1a467a073c00b02360904073411b83da002a073c11b0b7a058408d804f21f6002c00380431a02343468281d901ce043c1ee84d5047a44fa08dc00b0482002c08d81ed846e32ba08dc11b0016001c8e081cb0a72043a0e5c2450015046e005823d0236018c0328d688237001c8e0804f0016017411e82450506043c021808f0c221d1c2fc841f0a1a19846a9405d801608f41228396809f08dc005c0070b7a002c6848129003e474c003800b2382013c6a6823b1ac6143412185e2809f001c00591d9009e0544692404f8236002c6bb800723b234242de8129016a334c0798caf0bce17e43a3861100ca010c04783d71b39002e08d800700ba002c11d8243009e43ec00385bd08e616f40e58161000e010c6828cdd2286346404d83dd011e185439b86bb07460c4468583630696108468a41cb8746007c074400b800e013c08d805d21f60e1c00385bd001645dc6868d51013606fc09481d9016a1802005c11b00ba16f400581618252044e00f83a28017039c1c38007008634646828d01232e0f7404d81d91a160d8c63b85eb00160722073d0fb000e010c11f83a3003e44b46858d051a1a3404681802d06c6026c0ec805b0bf21d1c32791cc80bb001c8e0811300ba08ec1cb81bf069e044c02e823b072e16f409480b5003e046c65781bf02c2010c0738da719e2335c6b4802901e6018c0e5808f195236c20e5c0430c221d1c2fc81ca81cf044c02e823b072e16f409480b5003e046c65781bf02c2010c03280e7011e0f5c1ec8dc081cf001c8e0823b0516010c30887470bf2039c2868d67199a00a407981cb80b20d741a940e78c221d1c2fc804319b636b401480f300b20d746e284e906ad0176003804f0236044c0b081ed0b7a04a405a8caf037e017430c917680bb044c08d81ed037e15c42b282ab000e47040f881e5039601741ec838f01cd072e8e381fb00ca16f409480b5014a44ec0958caf037e010c04786110c2a1d1c39b86050bf2188c1c88289039633446728ccb00de03cc6598057042e46e20e5c0650086023c30a87370ca618443a3860503f6001c8e081d9228a14dc67e8d1b03960e34002817b050e01cc671821719550a260218ce9199e0af46a441f188a207c20f6c0071a3234146878d0100ca0f6402781d90136001c8e08043011e18443a385f903da33741438537073107b604d800701d202cc6628b590bcd0586089811b000e47040f6823b072e06fc657834f072e16f409480b5014a06fc19f86bf000e)) (q (ReplayFast.packedGroup 6 0x12ac2624daf9b5e38b235dc6bb0e8542ee282850309561322846c67904fd38061b190488e2704cc38942c7858e09da6edc53100fa0f2a6e5c73b1b9319e413c4d3d9a7a16726e3cdc91bba371c0978dda9b9337246e581311c013726099812d1b911c4e3898070a1170d7c72047cba0b6390a009c013000a1f2a32bc3451cc117ee19b86570bf5354e2948d52a0b70d9c1b69044a0a314846a64d618b1e0ab46b04ff781e238427e2c0fb02063c0a39bc25f0e6d3ef612882fc9e2310747884fb59f6a076c7fb4fb18e3e09e27d4c1d503ae38ea7d3ccd31db334b413c4ecb86260cd2739cf191c3e03dc7c14de79e4a03dc7c64dc19c8e03e46fa4dbd81e237d26ddcdbb01ee03f47644dbb9db203cc7824db59bf603c46f34db381ee3e6a6d8c0f71f5d31ee2de8c7a9b5f075471e4cab85ba32aa6d6c67904f51bd637a910c9b5703dc07e8eca9b4f07640eb8fc09b4b14bc2654da383b2408237ac6db0ded17ae2f581c88d9715cc2bb81968d6309b416a82cc8c6f0c4c1b0834a8c6b249c216893c822f006c01090c30821003e35886ca80070afc0ff8635022e000c007860c8c6b18dc31a82e50c161bd4002806e9b430b5c2e9429b864e15e2072c15d01c908ae0ab80af025a03c414d41ef80ca14340c081ef04561bf20f7c24b03de463c12992009b3f00fc2644d9d82de0bec2ce4d9b829236660a680b50251365e32786b50a1d32b607482aa8c730b4c656413d8c7204f261fc5bd187d361e2938d869b2b1764878438386b60e0a6c9c4450819362624f84b89b0f0cc425c4d859b0a1a6c25d85530abe1664890827c9b0b19f43a0827d1b0715542cc4d7d8b9a0c326bbc7230a9d35c62e88149028e35be01d80829aaf12ac6ab46e18b9a0f2c247840c8d7f119435f86e09ad714dc252850e9ad30b74298807d0459359e12385489acb4144726836320b519ee2bf867a9ac738947fe83631ffd35862eb85ac9abf190c6aed10f04f1356e80d8eb703fe409a212c6db0849356622185ae9aaf13dc2614d558b12129486b4d53834a12f26a8c3e70a8d353e16d81489a9b33042444d4787de12626a2c38d217934fe123820a9a7b1cec33c91d49a7709ec69cc6810e8a165a69bc5170ba534d629785d29a67146468e4d31897634b634d867c9a57097c065827a9a53097c13d4d27a21e189a692ced5025e39ca33dc67b0c4d348e39d86790c4d347e2c28d1d8af6479268dc38d0a1d34567de8f13050e3ec2688c49f0975342e1c684568e63162c3984d09871a1452683c64f0be2151a393c7270c9d33fe327869b097133f663b851099f716ec3294cf18b0a33c267bc5230ca90656340819499e30a3c2cb85f50e8933be13090ea99db17c43274ceb8af6165c39d8ce58e0a194c2ab84ba832b1d142cc4193832606542bc4ce38b9e171c1398579032a43ca66ec6e90df2122266dc06323b5336604d809d1f89335e66b90a308fa3e9a66bc479090a3ea266ad04b06da418a669c521195133468698598999f478c8624ccd849a438a665cb7d0a2133262a48cc78be21d021c9c453072518360ff860c998b0dc41b68f488c1b01bc30691f09987055c057811699831b2432a4cbf806e033a173c04505cd32ee2588cb98b2215e21ccc257073247c265bc4c90a5a14bc0434cb5817603ba659c2df03ca0b2a657d10f0d4132b6176826d059532ae03e814c9953127425d4ca78cde1c0a652c5d70ba5328e31d86f8994314843a54c9f8ae6130a64ec57f0c9d326e32785f10a9d326612f868104f1325e22f8488992b146c5c44c918a46190a647c56f0825144e28f874b0d32144a646c5d90921322e346910f23a9322637c8486990f1d0c2cb4c8587d2148c1dd4c8181aa104a63fc4af095a008a17dd1b305f531f6126820a98f70b542e94c798882103263bc6b50c9d31262e285510b2d30fe16985d28ddb1aac3764bd384c20b125c4c06500c6299a5bec73d0e2d2dee8f1859696b31164375873d0b2d299e24f85149463005c0da49af8ba20f124cec03f03751f2e1a6807500b5048605d81208eb314c41e442a986fa0aa23abc75707a20f6c8454757a13e0f3c846432386460c842bc475587a21b1a3a9c01d01ad1d46013836d076601643a7d1f700e11d3622f86428e930afc0ac81168e8f0c4c1a5471984021c6239fc3b300e11cde13c86790d3e0be239ac2250446174a181c3030ba51cce23d841b02e647a4071472d8cae0ce2395c6c722c11ca688081b48e231c440b9429b81c60a6c08c41ed83da17a20c6c18d03791c7e2f68676849f0c4c1a6422b849e4642113c22b0ba2089a38ec5210ca51c4638886468c631b0c3184719806205f4037860d03dd1c4e30487118c3a033a387c5c50d4e0bea386c6830ced1c2632a86c9090d1c1e0ea80950062080c37f46bf8d7e1952154c5a90a050a86150856b05511bfe02f916e8117017c04546fd808e346a2f5c0490bd51bd603191f4850b027414246f3807e43d2377c5bd21fd1b9e01f81b480b7010c02d40578086015a02cc04300b1144e2db85128a2b16dc28a45118b6e1442287c5b70a1d116e2dc845a88af16e422b411780c2045a0e3c047038d01ce02f807283df018c0f7411980c2046208ec06102390d36024834c80df017c037439580ca0e521a5c0490695073602381cc8393011c0e440e5808a) (q (ReplayFast.packedGroup 6 0x25a249cc9391882118c4a1493988be119c49c4ae1958e118457052b384760b2a958cae708be2bc2957c07907954ab61e5814308254aae95588db08c62b82955c45f08ce23628dec57b23792e8e5d1845f08ca2ff25d1cc0708c2310a5cbd2ab172e11845d152ab88be11945ca495f8352257a954c583183d4a9e22f88b4a54b16042c18c36a54719e463b52a18af62dea878c57b0c86443c2068413085203148789246a53f190c88791a904f94a768698596a53706944ba5299818a34a294bca75034627aa94ac465127d46f692386430aaa46f2949c581181d4a460d189e2a51f06944bd528d9a6209fa945c26d05e20b2a944c469116d4a169428c07250f11a44a2528588ca119c490528398b211946065281a5022b1c23488daa503119423388d4a4ff00fc2094c998afe326293ed10f24a917be2f7859899a3146c6688d88a4f716042c18c328e6f069c39b49578352069c4ab523da47a165a93cd0ed1b1149d63409274a1cf097c8735277834a435293ac55504f149ce0f2822ea4e3289453180db1041357e2bf8d5ea4df09b431c82ed0b1e0ab411d82a2a4db069c4b55269868a10c49348596a4d719bc39c52698e821abc26b5267893a160486a526584be16242f64a0d8a36147c50652639a5a09fa930c6a723dd497e350862b021549760d48dcb9b9643126d0c5bd1b41496e11d919ea4b305ac0b3882ea4af06a492ac25f04f10a6e192829aa2ab45542e24a518a362942929c51f0a3a281264ccc990b89493e541924f169d4946340827ca49f06a490f524d85a609b417682cc98133024294852714a5302653c852b1811294628f851d14a1492e2c1892e999f16dc5688a970a3a333a924c0670461491e2bf8b7aa48b16f41368cbaa48716dc24f851b248343b425d4dcb84be372a6cbc5b7093e146c6cb523f881a101c1d148618862218291ec73b0dd242f2583d1d504f6097c583523b8b460df4224523981a6008a91bd1210b3948d62c192338b0a2cd22cdc8370b362a5a5ebd23317ae10f44475233886e10ec430523185b23292917c429081948b62bd857d15e9470617091c0a45742ec26552298b0636728bbd17705f932263748c88a44f03148ea5225821a2f4a90cc521235d47d65788af91582146429b8d03243247d2911d12515f14886062827aa43f097c13e521d8baa174a8fed1fd0b2d486e2c18c3094cf146c53352198d321c82677c5bb0afe33ba8c5c5812316340a90bc0bb02454846364848ca417372c2ce52098ca6190c39d910f21e21662276c4f5095613b2900c16b0281456627a9158a3ff1c543918546a3f716a470551f587d6151a8f4c49f00e513b62c684eca3cb443c13f51e18cee09e288bc0db222d45c68b882fca3b7423439d51d9995e0bf28e9c49f0679335666a8e46a39f146c5d451cda22a1bda8e5c01b0375440e881859ca2332f4c88c8626a3930d1426b51c78b2e470e2c18adea1df43bc86251c185f643128dfc1b3099146f6887827aa377066413f51b984a2326a8dbc16f0fd5328e0b5848d194604ea8dac52118d546be8f1859ca337161454b4a9f8b7616dc54f513da18a2a5a84bc5b715f536762168b7a9b0b05ac6604d6b88763672399c1550e651bfe04a86fe8c1b02543064d198a423612039c521233500c601880729a1f44f484b473f812e1cfa3a8c0970ea1343605d80e89a0714646b54d0180c2019468790fb1a1a018c681823b1a0208fc68c856d0aca46ba2cdc57b0b351ef622f84650f7946ce030806317a546c62e68b88a35f135427987dea35b0fa424351a9818a104a289c7ab0a261f8a63bc0c504fd2e2622084908a27145c8d4851318ee2e243cd852f0fb931de28b85b70afe31da289c5b70afe0194031851300ca017c03190cf0416151432786ab077546a68d4852d0f8546a63ee8517235a46a429887bf1712127c38b86cf23361e128d6c51700c6017c0d4820d0cda443c338857f04f2156c2e251a98a2e1e645c4849f0e2e1b3c8cd877ca33f09b4151519b834e12ea8ccc247061d465e2e69195881a15a42d75193881a15a42d55191834a14a4654518f803a005c0dd518d830e074a8c5cb7d0b2d17ae2a78cc70b39004e04d80130bd5406e83090730a1a406a8c4c5190a46148460451879b76391a8c1cbe50a6e2f9a8b7c591095613b2061c0c30251448e2319122a29b12cc0114fb59f6a07648b748cd8176453245fd183230e22fc0d388cca30f068c0d288dca307229c45c81a9115145fe1b18f48a2f7182432681ae998333042464cdb891e174a172d1f105ca336a8bcc2fd091a45de36486a4a2e715a42bb82aaa2e346cc2ce4c87849a0bf2361c58308461b0c643516f83ae3f0a389c61d0c65024e01780930e2545b626191698ae6104a8b1c35f1bf545862ce8cc70a8d01ce1018072a2b312ac26151578e82167235dc1e9217d0dce35d8372a2ab1a0413f5149a292390c1b79044a2930da41b08e40a28f160c2cb51438b32448413d513f8bb2125284bd07b06de425a89ec36306d2421283fcd2d0979394e1b3907e8ceb0d941b08e528c97192c33a512b9cc20d8472c50ff806607fc04550fda316002a87acd3923a943c62aa827aa1df1cec33c8d28830b06140c185eca1cf165c35ec5ed0e71038e35e917f21de461400480e2a1cb19f432e81dea1c7127c28d84baa1af) (ReplayFast.packedGroup 6 0x2b9c374845ca60b14ac566530388ca117c5624c1da5fa0b32445c88b085e307297fc2d725fa008c08fc11f0ddd2f2e97f8435087a2f2a97fc85f086221da105c24d04154bf61398275004546b623291aca5f71ef428950eb8afe43aa96cc87d071a219a96bc46508be21a294bc3e9071a1aaa919c5b90b6e2cda624c745189136761d183c89aab160c2c28b2a8e530ca401146d188c221aa2fac74b222a432a237c3e908ca1c22226c44509f6464a192c3250777146496c4325889a0eec192872917461b445fe8c51183e0fa4446842f189e16dc2bf8a6d0caa1b242e285f50d02307c3a587d51982121c236846f02de05b45d3926f1672097c2c580db052248e413c81851aaa068c37e46d18afe0b5c3688429082a03546ce8429081a15cc1fc85b90e9644549198bf51876220486590c3087204348808bcf09f6131a919c46b085e436c4394d9d987210bc45146d18b7215fc32786550d6a1b246ce92330da22fd41c68c3b0bae0fa46818c3709ea18941f890a08da316e43a591150c861b4423590bd07f611641c6810d249a2c9c8868872a46716e42bf923317ea2e84531824d07d2326a919c5b90e96445423590bd1a9a0e345cc816f10e5367660983e925ad1ca61dd832505ae14b41e487291b3a117c2dc852d22160f842bf82d70b7a195466086c925f611ac9198ca5187548ce5d0816f11011ca603c86690a5a0b5c3948c50889f10b421b8bce87774bf42278ba307751aae2358c8921790eee98185b707764aa492343bba60616dc16b923317ea0e342bf864f0d560fa41dd806725fe0532919c5b72591113e29683250792165433485db260a4bf42db857f0c861cf494b85950cd2176c03c9303089e48cc950530580f214b4981845f1ef6113c2648b390332372a981c42d260310ec44052ff818a46f297ecc4f08be4bbc2bf86430e7a228c8648c38a5af4b5c24352e58a324b92394cf7b25c613240a18728a5f70b5c296910b07920f842438d9d885210346ce8414a59f146496752f98a4a2882979c43b10e94bc62148414a4730fe42b092f0889b318c53a851f0b6e310c192857f05ae48e46328c2907f611345d18c070c9e17143a5838d0d6a1a0488a845d1a06043462f84ab09ea131c0cc86ef25db097413c444d98c629d428f85b70a5a19a488583c922b24b8c1f0854118be050c29b844ca4730c9491c8ba314ea318c2db857f0a3e190c39e8c29252f160c2cc52398b2a14b433483c90bb601e42278f7b1686132412f8585252d32b6176826d19593dee2b984af095a48e42094f77834609e2226c44d1a0d113e92686390286104c0fb90c2889b113c852844d1eed113e225844f1ef54b8e20a84130b46327a965c3f908194b0e392873d0b3146ee06291baa55b0d4c27852458a5a355a334c52d1b410c9692283250cd20b5c2de8a8514da117c9568d5d144a161453683870b321cec37490bd14c54ab654285db0ba614b496183a0864b0c94922c39f21e30b5c2de852d258e174c26185a3247d36760a192e2864b4b2c33490f10a3e16dc2bf8387248a17143a58681222a0c9485e8c51167216146ce4325a55a0e841928413018a34a459a52ad8a5a4b1c264819924aa2cd2922c45f174631449568b38a1e343c417892b6a1e3357428f82d70b6e15fc2de83870bb6174c29683a1064a4914979864f0d6a43c46818c728cd329d496586691aba0b5c2de851f25da4be4652852d073d4be62bf85b70c861cf46328b4325ef16142cc52f1a442104a976d2cb0cd20b5c2de92ed25e23292976d2cb0cd235746328ba316864ab62c2852d258e097c2649297833246826aec39f0a5a49341d18325064e103495684c306fa0fda334ca75175a4a5c6ae85b70afe147c2e2868124aa2d0c2db857f0a3e193c20f90b903ca1d2c88a85c50d020b5c1c3826d0cd243cc13e810d0ac211746214d5d85ae16f49798bad252e357295bc58f04da479616b92b684170b5c33686a105f20b7c165814d03ca019c1054d5d9aba4bb406291e5070e1c5c6818ba318be14b48ac52ed8a3e4bd488792551685357616b826d0cd2357416581e52172446e8f2866c9abb0b7c8f2824d223519a6136851f05ae0e1c06292f525da0b2c0f290b90cd21a6428a855f1ab94bb616b82df018a093428f814d00ce4bb410752f5849a0b5c336820f00ce0532979c5db0ba64bc62968ba2a5df16e462752ed883e1a8c17c52eba4aa2cda974c1a324a94b9e2c292468c7b194c34f82fc828305ac31e8140a5cb149454052b7859a0b2c08f92b6a5c715dc37752e18a5a132296fc5d7187d496e31c82ed24b54b76065827ea5b7119c232891ea5b3149454152d788d630e296ac6eb0da24432967c5230a4a294a965cc63189e4b2c54185250b7215fc1c392cea5a71b4437552d18b0a2d3a967c6550d8a42f461c52cd885a30e2965c45f189d4b262c19246a58f0c9c1d152c3864a0c9c209840d018a10a49618517237b46f42a8855b1a754b0e2648199257d372686a873b0abe372262aca7118aa06a42928d19018a4b0a962c5551db14b0e20a8429184a482c2c1855f21a94b0601d807ea57f476c2ce413b82d204ea95eca830a5231b231ec57f0c7a190488785c50ab609ea651c46719454aee1fd8456a53f06a494f52b98352069c4b052b7847632b295ac591096615e2620c1a9034e))))) (q (q (q (ReplayFast.packedGroup 6 0x35340b78836a2af455c25d537d8e3e0c9495e8ae726f7313c60f849f0b060cf44f052ff99764ad497f4425884a1ce27d8c1a90afa3ec41fc81a90b0a097c13c86810e8a48bc2cb51a9849a430424182fca23b15f40d48643221e46a413f471fa6f629149b8911d0e3e4934086845f0b724df238fd37b148a16e42be8c3b15fa31d45428b5107f6127c0d4825f0e3d4476522937b08be16e49b8911d021a291422f85b926e24df62be874b222a116461d511d8afa0b5c1668bb705be1714353911d114920d68868834a6f7291462850d38a36434a5acc42d16b14de62c1858516514bce21692f2a6ef15ec50990e714494dd6335869ea6e7092c0f153718a52146c540536f879a0ba236bc6d707d94db60d48b7a8d531aa430251578d36455a9b5c18105c94a3e28d928f21a5439e2c290e6a6d306a486946bd8d7a43129b3ca01155e2aa44b8858326cb069486953638b06435290cc57d24314d8620f81e50411434e2cb90d31a214d6e88686db0e714ade062814c948b4adc522832518b14c1e125805503c54ade52292b718c54a3e0d4928ea56709b4959919e9f63097c7d852b7a56e49bc24f85b7148a15f4621930714e94ade522935b256e0b7c5d68a7515e209349b0411f85ae047a9b0c49f05f21a7c382807313d54d6e53a8c43093e16dc2be9307968630a49838af0a6930d7c21353078352097c1fd871f8b161c7c92a52b1938611844ec527d80f20532930c1a924c12916522926f064a49f46248c31188e31b453e8af716920fec235845f0a3e15fc32986dd221a22724afc1a712bd49f69588a4524de175c61f851724fa117c6278a6d1672127c0d4825f260d49f6624857d0ca649f436e8c4f18722d3c99b88a2a60f09e433e869b26b549f624f857d0bae194c32786430dba1be434d934924fa0fec2359361260e21229b0c42f221a121c51283eb03522c6c6698625169949f6531927d16694d265368b3924fb06a493e530784be162c36f52b18afa2914937909715be2bec28d8ae725620fec32986dd269149b6086814684eb32d407582750ddd49869368a1299bb117c2178cdd217933061f48cc0948b0c9495e8a44a1b3127c039880ca0a3194c34f8c86948b41441928c49148a04346188c4708b2117c36286550afe2bda828ca450afa0434624930720a24364930845f189e223424f816f049a0bf434f870526b701cc4f0526198924982983ca6314da28fc410842f08be1164235816f19b94986329874b0d3e4454643816f111a116444050d9974e2e8422f90d888e306a42384a45864a4af41928a4515ee15fc6249260948b0c949ad935f260e0314136825d0aee31248288d931489414641b8adf085e4142522cc4921d6117c5d38a4514d941462be92e3156220dc958816f20a149865d8889d14fa311c93089f2a6bf0b5c377511b8352446c1065355834e4d529aec53715f14af628c92bca6b7146c95e52798b6e49e29acc1a50ff94d5e91c872ea6ab4954975cd2d1a2129160d4824d148a0fac86087230e0a19e468892ea948b2174522816f23b14d4e2dc85b714d14d4612f934f83523b6676c8d108097012c2a7534d8b7216dc622526188be4982908c16f242118a633c8628a5eb1b3c97a50d9a1b21162604c4a50b1214dc0e184d8962f0a6c1d14a45962e495c5224a5194a2302296ac3fb08d64b5422c534b86460d6a921c57d24854d2656f8837152e4b8c88652698b0649a25acc58316b14d1e12885eaa68b02fc07546f58dea121a9a1c25114654b4e96990bca25f0e1c897526182de49842e253418496153a99fc24b0a914cf612585ea8e4f0934393533b82de353299cc5b90b6e2fea99bc3fb08d6443299ac1a313c14cce11d829905954cc61c68d02a65f09342a447218cde1c82996c53718bd4cae126824b13614ca62db8c74a64f097c875532582fa179433291f0a64712ac263530582de0bf2977c5b725cd494e9299305141d32e62558cb8989316dc9774b7b98921a0413c855b0aaa2dea990d3210a3a147c5275321980614ac538531f8ab609e2665cccb0b3111c62388278a63b15ec2c084a50d7a4492957c52d255d4c6e296801b00f2367298cc24b04114c5e12f858505194c5612482f8a4d3129429b9268a6274bf4165531183ee065a644c45f19114c3e2c2858116994c2607482a0a52f0fa41f58ab2a3eb10b455a4ce395ca10b45694c8988b211ac6444acd894a14dc288444d88921032192cce3064a2bc45668429081a15cc8fa84fb089a173426151f5a3ea209c2178ab4a3eb10e4215882aa1e310342e68c9e959b0c946718af125c62b3422284fb21612b361928ce321e22bc497183f123ea2b3485683eb252d4b8e57392c788d62b7a566cacd15c62b6c1f4846b215947d627a8afb15ce2b441c691f4a52f4c0c5598ab5252e2ada878c52d0cd243c4971910b2612364c1fb4ccf8af6333a671c32519c64b3c57e930d258e2bc2986d30b105e10d456a530b887610b4415530785ae051a963d3032447425c6aec57b235d338e16b852d2446338c2618575095a4c1a671c6690bb6488c984840d0892491406a852d06fa0f141e58d5d258e050c2c984c919c606d2984c52d05ae15dc20393078dde050c6ce52238a5a0c9416b84150826112421483f90ae615dc92284c30dde0df408683c5070e2bf495892230e76) (ReplayFast.packedGroup 6 0xc9413a844318ea110c542844326a22d420fbc11f03ee09d689f832483ef0c942218afc823f07dc2bb840d023e07dc13a859d0e7619e412e922118c109d695e81f7023e0c94220826d227a1cec84b82d704ea09741de919b0afa127c3978ae707f62b7a1dec3bd0db90bde55282b1893e361a0fbc1f7082a047c15880c505ed0ac60fb82b1081a15a417891e485632bec08f86e103ee047c2ca832504160acc282906a84170fbc24941f7a57a047c192844103ee082c54982b084170c940fb84410d7a047a0fbd2bd023e07dc10582b189fa3132105c49f24c2455a0fbc2b1257a047c0fb91c70e7a082c8e3873b0e0a0b5c6888199082615a48f2814d028e01e416490c30d96073c57c89832322284a0fbc11f05624af48cd85970e7a07dc105caaf0416283a0fbc11f05624af420982d724fa15cc8cd85970e761c14688819905ae430c41981f7059520ce120931085630c9422092bd023e031406a840b056220cc35e8abd1a8e49ec2cb873b0e0a4afc69d81a90abe294c6c38a48957b1af4549c49f0b3a455c39d81a90e0a2a4a35ed1c70e761c1457d849f0d7920ce19282b1018a110408f88330b3a1cec3828679249e127c68c81a91527292c6c38a5690672bec370cccf08e32b442308ae68563047c23882b1018a4afc27ec1a915050ac624f8471023e165415892bd22ae06a4192840b01aa11046a3854109fa0ae47d8907288e32bec08f859505620c9420580d50882351c2a084fd05724d7483942b1818a0c9422092bd023e0b5c13a82b10dba0ef491b924e877b16541598a9315b62af44198aaf141e466c2cb83fb01b6093439c8f350bd61b6c9a442b1823e031415882f7a4c23462158d35f023e1654159811f064a110416b85bd0dc2125c2e983bd257a165415882cb046614149b38f9d204e0bdc82142b1847a091465941bd83ca338a08fd10d18ea2cdc20a910d257a047c59b80d5037a0434158444b8ad21032158c57d08e210320dec2d70106052208fc1bd04da443408f8b3708960ac407491871149112e88682b885630c9495e910d037a09b457e8b37018a0ac40a1844b223710346a9c4071b39112e2e6849485630b5c879814903ca019c88d8a84837b2cdc95e910d05624ca42be8afd18a231041599069082a3f4406280d504fe06f434080210b8a0e84225905e88e30fe46a942b1864a4724158849307de2bf42388cb524520d4c917c407081948a679d906920aa108461d447185ae43cc0a481e508e147262bb840ca2a70c9488ec5d50929443619285d5166e12527d8c53714fd354e62885f5182911c60338a8508e2097c5a84ce3870e145259bc32508864dc459b83250886031463a832508864dc457e8c4119c5351e2de92fe99c74bac13f46e18816050c3704cb38a0a406a59bcc75150a2bf40d48b3698c315dc2094b37950a2cdc5db4c55967249745734ae381b63cea36ec6dd15c53136905855f22ad31162c884ee985b174c1e1849696b314dc8e44b37a5ea3442579c58d0baa111c8944aef8baa111c6a34a45a2a6334a2cdc3311aa50c962cd8325148a3162534c88f086a3082522c59b148a0c945348c6b15e62bbc22f8c4495e710b46164aef864a166c5348c2d064a29142cd8a6918d6160c579934d257a491a534c59b064a29a422f8c4695cb10b45724a698b360c94534851f14f929a653485b70b360c94576ca9518612b9621d8878952b15ec9144a69864a166c5228c6e8e3f32cc17c459b948a1c7c12e826d0b3629a45768c6114e22cfc0d482790d021d1497b4a698e3e15dc9178a9514d2127c2db859b0e3e09b42be8ae5143a299487383fb14b12b960d48dcb16852a56534859b16b129ae0d4915694d32914632859b8e3e15dc917859a8dbb2cdc92e8a688b371c7c2cd86dd14d609b412e8577082603149688d3a94d71b742cd871f0aee29149b88a812652313422f911c8dbb166c57d46bd9582361c568459b8dba1c7c136825d0aee166c35e8a6d26b6127c2db883594c60fec9bb46bd893e146c2db883508be4de47d89369085a2ca22cdc71f0dba127c2db826d04ba15f48cd859b1412281c4fe930b07f61af22cdc71f25c609b436e8a4514d6166c54b4a6ba336338c9b28978906b15f494f46dd893e16dc38f826d04ba15f4522883514462984535858b08d60fec39786dd221a207a41aca450afa1c7c12e826d0b6e127c2bb88350352146c20980c525d609f241aca9515ba162c572846b07f61cbc36e88348e3f2bbc38f9363148a31841928c548beb16dc23085f4a58b4b1425d5363a6da2bbc38f851b093e4d8c52c8583067a25829b1d36d093e146c577871f03524d8c614514d896245329b6c71f148a31926a6c435112d2bbe6a6930d15dd4a3e2c292769a9b1c7c5768aef0e3e2d665058ad50b064a3a577c71f148a2bba38fcb590e3e4b346a6535b887610b440b4b598e3e353421d842d16b24df422f85b9102e146c214857d0352190c887827f2593031420a4d4d9a9a2d649be871f064a117c2dc935b14be4af4964535b8afa14a49b64d4d96b24df438f851b08be16e49ad851b1a994d6e9648a629a9b15f49b64b599a9a4df438f935b249a04345ac8adea6b72a5c38f937d258e166e56f88370b360fec9ad53658a364d9293bc49f0a3649da6a6c71f26162bec9be92e30a36117c2dc857d1562)) (q (ReplayFast.packedGroup 6 0x36126e7cdcf1c26080c71753c7a1ca09f29e2c44508294f0e010801f04ed45a68b492e0a78316dc28e84690ca54d5628d935491a7234c03988aea53b4a746c453bf8b864e6a9dec93b08ce310a6a9cd531b2523ee232846911f546fe29791bea77712bc0d892e0a47714bc63d807d1bb64bac91f848f1b3a48ec8c853b98b6e146495053b784ca032413d53b588ce194a0c1c17b030609e29d9c949034e22f20cac585032a49529d8c97b15d206945055291a5724a4453746738ce627429d7c55f04f11b9635b86e4a75b14846e453ab877e0fca9d0c52927414ea635b86aca4f7027493d52798a3649e217dc58505f52cde59b8896a74f164415542c584c207a41624ccb894a14dc6654ce3a3be338a9d2c25f0b12070c7bb84d9274719bc33b537d8a6e4df46815237834a438a659c0c5246d0a9e1538cb301d148de8ea8429246d4e860d48dc8a73f09042794fdd83ea0b4270ece1d06d23f72043c03b010d4e7601d802301a6021a9cdc1a71b913fee2558fbb8a5a130a6d7c3e70a9d192e3258daf1c45192e32581d903ae3f2a325cfbb03b63fea131c26304f5095e2e585c90452178a0d6c09b02fa00ac0fe81db04ae192c0d653998ba205229cbc02100320b5c9895395830e2672388c58308d644121cac0a702a21c42007c315072a003c19b5393807a020a9c8ca2b13fe069c4aa4d0b87f6342a76bc52d09953a1e099812d1d0d17ee0168315075a17ec769c09100b539d673a8ed3025e3b5a961c9f1130206a44b44f3b8346069457a4a8fa586153a50fcf3b151e068c50f4f3b834e06944fe40578056015a6e0cdc1020603dc79d538fa71e040c07b8f30a71f4e446f9535fa71e040c9af539181f238ea9c7ce1f01f237ba9c6d07f04f905c60a880f702e13bf60a98efc80af076c02b538ba276046a9c4c02700b10b0e13382c2a70f08cc31c82b4938f271c0368964873305f40fe83988c1f198430753858a5e130a9c1c5d5093135d62558d74a7034d140c8537f863e0d6a1dac3b5041d1fc69bf816f02d61fc29bfc85502d22402483d37f175a21640b48906a6ff4dfc4a28167112d4dfe0b7816b0ff14b161ef83d3090d14fe1ef853ea1cf011402382909b9337242a992c49b9337242cc4c9788d6325a795c57f21cd33ae2be8ceb0aa615449204e839e560804741537d874e151a9bcd0c308190dce1b98596a6ef118c32951af8af611a48d751ffa3fe143a9b6c4d520b14da628c852313914d9e0f983249b53010c6d441918322074a31bc3db0c6d0466054814f02314d96040801b07394d8e39084d6a6bf03dc78c535b8136016a9a8c52f1aad4d262ca82b48d7f148c35f4db39e7a36cc7245311a5321042985c2610585469621d8d3a884b10948a34171813205c48d280589fef03cc7fb53098b7609842f653038cf216ec13092390bd94bfe71284d51c854bd6297916909914bae03e8758a56f176424b529f8a6246fa6c4c51b1b1100c604a8030a1fb14bc87e522d8afe48b2071c04501c549ee1b6802d00b147668ec91d499cb15f4672525d88c2190a927c441092948a68919111a222475217dc2fb0b3148861308d3b819634ea907c5190a463042903c259046147966878e6ea39330e4631846b189d2b869818ae0a32312b42614003812a000a8a9c2db029944f62c884f0a21b0e8402e50fd895e06c42624da79b4e2eda6dec46512e908260f482089b7736ec7058dbd1bc932c61448cb1099d40661a28c3a8d57117c3554f478b7216ec5bf4ea9880e104a5bbcea916ee11845b34ea988be11945b24e999d32406475482011f8d3a6674c81fd04063a9274cce9903fe3efa2f1c28900ba3d1c2f1504385c22a5a160c1e9058132c611e8cb103fe002a39fc0330e7d28c600e8a30a0630e8425684c89dbb40b476e8de901ee3b32816cfb11bfa03f47864fb181e203cc7074f47847a43f27a2c3a300b93cd620985690aee102486181871c7303a41534df78ae613223a4c0a90e92481c9074da7971a0b845a84d879c7240b41b190309a8f164413885789a2305bc8f74bcb8346446255ecabd1c2e369c7d9444f889e2f2a671c1a303b9333e0d1862699670a9c62ec0bf0af109c61378270957b317455e427184e2008a1f2c16f08ca0f942464c61a00a3f440eb8e4698bb076c0ea8e2498ab392c81381d920113136861802301a6103a616c0fd1c652cde4468adb88d6220255ecff51b4e38ca05bc0b7017215e2557c27105452a961f38a0e952727a40e18c5c94d7160c5fa4a538b06275a507c523193520d615c930890674a942cc43bd823e10a4192820b077a1af441a43bd823e10a4192820b257a20d40fb83bd093e20ca41ac325023e10a4105883517d230ec21988a4906b047c2149152906706a4409d0d50aaa3b62370d0c107c2126235ecbe7086230e21decac108622b7a0fbc1f7148610f440b41f7886210d4409411f864a0b5c2de811f0bb2174c0fb853284eb41fc13c41f7864a0b5c08f85d90d7a0c9408f8275088207dc95e83bd18921b84541925d169d1b8624f86e114d620d2370cb3924ba29b21dec32505ae16f457d8a13233633442cb87430c5a1ce436d85d918aa2b7c54b883715820fec06d842706c630b495b810683ef047c95e83bd03ed1b767a38df706ce3d121dec3250bb20b5c1de86bd8c720bb4119830c877b) (ReplayFast.packedGroup 6 0x43c42d543e38a720f8c2a343b18a6e0ec42a353b18ad2364a6a8c5231aa13a1674281d28e1b1c341485137895a44da742c4af030e1312709d291276134966928e13026604b47424003825e000a071d2e315e100461af9180801b004400680e29ee73e6c75a812f1ee5513616a82caa897430c2095289849a25728c0c313230140ce20e841b2065460602483dd2301494629891869373408420e8f2c92d325a412689b88ac715fc0d392510ac5332e2c08cca9f1b00f40dd4f6988ca4a22783c4351a793bf62dd8b8c9df703ec7c641579df6055c0a8815d1ed13bee77d814f02b23c1a77dcefd1df551262358bce87630ec41d3850e9a47348c2cb4b7da24a2df45665447a4c251164c19443834a069c509536da0e64db4804503d85e640f2a20c25b2045218e2278bdd085e218aa1fc09901223a42a1ed1df03c52f36227887f179a10e4613537180fa14c46ce4c6ba6e229ec28f8c6aa87706643135439864613caa1bc40901ad50d6206857325c14446065911099f715f42908cfaa4f315f493c51138ba20f2a888d11122251cde1288736a86716148a1543187d2153a904c57b241136b617e91fd0d3e15546d650d789ee435aa17c4ab2795376607c8dd8a85b146457d542b8a364e6aa14c5212809410e1bc84c284eb069c13a4cf1a0862a8a115c22b19e12d9e5b3846711e9509e4fd8251176d0b0e17082c29e1f09444c14edf9dbe3fdc787538984c2069c76c534f84c23b62045c0950115473e28d8c129757473c5d5532f8a322532979c07b01ad4ad629085191135481e290886ca2cb1614593508f8b162d4283bc525265d082628f82089a17118468543bd896a0ef208fc4b5023d082e220820a800705640014747879e1d1a658d165196141d604893889da7009c7694637883218da08cc12d023113c62b2856d0a8213c487d824500b9414e16c92069db3146c76c4b7b8afe2dea3a4c1590e913ec628f934e9cb7149499e488ba5e6222a0f7c04703dd394e07a8fb0990b11946424e5184de4ad260ec2d318391cce07c87328ceb394472983690ce939468298e5106de0dac72d4e51a0ea0dc47285053a11e41da3e5c7cb20a54a362b385750ada4a32a12c0d501a64532881c43b2206449a8bcc16b22f142fe23290bea847091ca10c3e10a9d507e1708730a83b0c942988da08c7b094431e53dd81b64f72a0dc2470c413eae7d585a91f2d4f9629193e4a833073c0cb541787c25052398c2670e6150562219382817f03a405980bf081d33266648598a4db031493654138c2e0e3a9e8c4ab25c14c662308d1c95c714c463d46e3886a2b8a317c62f0dc5423e9e8908ea4c713d46b050cf8a4a4c62696c4bb1a5a498a7cfcc730a6e31d27a0cf9f1e8203dc7264f1380da11a4867820e8d0f018c34341fd9e2607f473d462981b618a2a08c23b04820b2a931c26104f932a69318ca8a81f498c669540d834e498c03948c388ce230aa05cf8b1e4603dc712540984a2409aa03c65903bd50160d393fea80700cc19a860f8c1e01c29ffc57f0c9e171434d868127fd500629481a90e0a19e49ffd3af09754ff6022804302114fee0d3895ca28f10b48a353f986fa0fc2394c0d50e51375607b80f91ba93c9e0a881728ac712742c3856284eb098413a4f1380ce07f478982031e4d0c8e19183528dcb176461f443f87b611ec20c834b0dca10fa9fbc2e117250e4e1eb8392a7eb052401d8146a7e7190c2ab84b8a7e308fc12282caa7df130c2568d9ca7db149c28e8c6ca7d702d409153e980760202314c0cb020a18a4694528d86460d5a7c4c1a725193dfe126820e9efb38cc811836d203d38267be8f7f1c12075c7c44f7f83b607547034f7d9efe38140ec8f7ca7cf31fc26353e587d2151a9f1ce1108fa39c29f0c55721a947660b380cb23b14f7e16e8146a7bb1674082862d0e8532462348c90a7b714849cd53d980aa392a9ebc23b274d4f5600f801b01ad4f4e53983e914a933762358cdc861317342e88308a30f0fbc1e54ec985a60c2a080d18727a63b240808df4a7a703ec07a8de4a7a3394c1b68e5c9a5f05ac6978d849cfb370473e53cf84be34ea566c51915994f3629b8546a79714bc26447558a620c92151c5750ace0a8a310c2db06190386050875480af03843108056a79300b41b6805aa6b714dc4fc424f879e0d7c12741c78812104a002c1d926b600140e3535b83b24d6a98ac09902060162071c0e306951d1e1af87469cab0c842094da986ee185a62ec09d1b5107be1ec81ee817b02f462e405b813a016a645cc8b261532be98a8caf1eed394e9e48e531ca94f261af83631ccd3b1e5a48bb105c22e1a670c84919c2216273ecf991c1603ec7824e79a18a2d220ffc0fb0202040c76341fd83fe08040fe8e7c83ff39e40ff8f14801f0e9c007517988ce45e2008c2e701c600441a549b1a79226c40b78169115d26c64d88167116d4f26402880102d61fa28bbcb75166a0b845d0512392e2255c4d9448982de45dc24445f58a3a17d2889c16b224533062328cc0a17f0fa42464ed5a18a444c85f4ed1819646f2746c44108293a2e2ca82b89c5f11042074d978afa365a70ac53121c133362928ccc8dff009c37f4d259a4a3b42709ce8b1eca04c476a4dd18a5e36526e7c1311d1937366e78e131b9a07f46e84e1383fe080470a4d8588ce))) (q (q (ReplayFast.packedGroup 6 0x417c414838d105949662208c791d1a101c06283a11a52417c561838d15a546de92c91b69203147c9da485590aa2aa469589008a7b2b5c4938d2b10f10d26252853d0692135a9f7d0c303ea1b2a083c11f298e2a6a055c5970e761c142bd811f1b12531c0558106923315ec48c8dcaa7c31cec33c873924aa05fc69448539b9643bc4ff8199018a45a442953cf88c620b248cc17f21dd23b64768918a613372c25b946ea6070d5c190c321081949962bf93c0a11f15fc9844d058b06423a516c55114591c462168710999714646654c4589663112256c4ad1f7533a60a78d0502a206fc67451ff8afe4c0a394c40b0e5133f62db8cfca28315f49f94b59808645025a2c51923fd297e29693ee945b16fc9f049ff8b0a4f3a070c15501c1208e2bf926480270764009467b8b7619ea40ec58716b119462ce87390d064e8440e8a3a8c37203c35d8822837b148428c8b4482ff00d4341825f21ce16dc32840d1a0fa06f497540ab818a16dc39c86db0e761c54382812b093e36248718c95097200e420983f90bda05fc05580d10c3617740228049084e1e8a083c59d020e208c76a880e820f1d0c31687390d061d042f8941f01b627fc083836d2181207640e811f1442297ca0f8a2c89730cb425084b8a993118462751b7a36e236a7d8c25f1f61531e2ce873b0cf216dca62c49f28dd2b162318ac4a98715a4a1c54c18c2e0f12a49c01b29252fee5fd891e808301e402054bf9292118c62354bd91fa118c5bf53bda77a117c2318944a5b73d1c6ae417b87fe05ea6aac4631a3d2fee231846917f5300e2c185851aaa10ec41e4bd9a5b62f642348c02a977454c05a8d4ea973110489f4a69888223743714651818e05ea254cae514d10ff660681c988d225220bdc68301b60a440bd81c90ca2178425483fd0bd936f66de897aa96f17342e78228993f43bc6e580c50332104c2b984c69237086c04148dd81d6457c204840e916b14b464f48b191ba22d445848ed88be246a45ac461116923762348463138118d631a88dd08ce2ba231ac8ed2972105406290ef296e18d2a5cc8ed085224cc877888f019624f2476cb3b08ce23b2a5bc46708c630f2499c45f08ce24ca989c5830b0a2cb2979c531081a1054203840925e636727b3c03f08293a1e06b944a9ceb0b5400f801703e64c4a54dcafb15522a6c50386bb1515373e73a8e871b9e3d9aa5acc5f08762282a59ca5708ca29d294ad29508ce11a45904f699ed2270c23388b0a963147c636529591ca11944754bd9a5b625025e0c469252926d65ec8465178126864fa899312ca268476a89b4a95f0ad41a74b1f88d2118c58f4a498a3214945244ed583d23b52a56d0ef169152ae5558465154d52a62dd85b7145947b611d91eca94f00f401f814ca7cf034c06a93e6a94b176486e54a3898e15cc20654a19f7645b48f3c5670aea47ac8f34a7f8b6e27e2181c58114fd0bfe17f830297f3118c2348bf8996332c402e4ef19c8e3bc407e8f98993f327c2065227a44e2e1a0dcc021003606e2a4fc4691da152764af8978a7af09b41768325249a18e490b93d69963023c658549b88ca2bc2a4cd0c31a8d525e9f68c0ca92b0e84a49c07b1b39524679c80f71c893e361148f8d045928365068afaa60310f45e74d4d9a9a4c046144d4d885a3532a47c0b5024d3c4e2958f129d930bb4764548d8a464972a45cd0d055552260e7913c9983148c6604bbb826e083a484cbbb12122432a43c247151d521615a906a872b03c41ca548385ba520603e8148a8ff2fa45afcbe1158214849cd89bc96b72d7c2328b5aa7ef17643104b5383f22c240fc93f716a507e65b182e11635064e0c981f8a8fb485c155547b8afa33fa22ec4671a3904f609e845ca8f305bc8e0462982d210bc31452f1818a4bc231ec1670c792eee231846917752ef62338a949213118448448f391e6119c5af490f921e11a42338bbc921f243c2328908a8ef2c5c1e24bbf8a4614845df4e05a6be03ee7028f8301f63c02702d35f1c0951d611b830a9e2f09847d845458a8a39324b9cf2d1e2e076c6fa495992b225caa39c1291a9d122e235848a957f2afc41384351569508ea118ddaa8e334a40628caaa8df48e4795495983522562388c45f0e2151b655c846515652f465ec845f17a141f616e907ca8d734340a35469996a051a9e1d3c3064550e62b985772871519e0618146a8cb05ac7de546384a251860b382fc948b12742c38a44a46314c491851e1834e127412f926523c141f6298807d045d3dd62908d1c9aa3421c83e84531ee92f362db8be690c700ec20944c58a0613122f9c8631799026e2f9848c80af026c02b4c45839e3112663c597198e354205ec0bd01d12d662528b58a7bb10d49ee545f818a450aa2ed055200a1354836538f8bb20b6c1874ee78a32357268dc51d1a353b8e7f58e6d03ae405a6f1cee71bc6075c7714f218b0a2a3a74cce09271e040c07c935f03aa37c26e6c1d71e4107f66e68e9901f607f2a2dc53720ed516629790e0a8af036c78654558b0251529d7c7050cf24ebc03954558a3214dc664525d8b724972a19c25f2865514e16e807d0a6208c29e6c2dd0a5e487298ec5b7263932b628c93cc8243076c71540bb824202ec6568cb4a8a316042c28992a89f0fac1f48b5a9aff35fc64d516d8a5a45b2878c4fb088a) (ReplayFast.packedGroup 6 0x4abc9709203036a3df49cb8a9885632b441f38ac08457165415b85850b2e1cec33c87450d4e01d4055817f01e214649a383e10e821abc6048af926a22b041f38ddb15a103c61288d291f7a031407880fd0456096c719422b85624f7a0bfc9830af616142cb807501564ee43a085f10e7619e439c92551a520664062916905ca08ac0bf846105ed05fe3c2817f137d0bde4e7878727c10b9639d867902cb49540cc8d29018a4bd2084c0ab0b2a0adc03a85850b2e1d1435387410d5e1cec33c8519277205941288c09268e0be417e82e102de04241928a9d25d228a2084c25105fa05bc17c82e102122a74575923b26a22b1c1f3946c821334a4062810882cb161403a80ab277205946de8b81058748ec19241658b0a165c03a8595056e02ac39d867924aa34a40cc80c525ea0c9412d81650b2a11243719289204908aea2d918b195a0ea44ad41658b0a165c39d85b70af6327c19e84f7094a2682084c2dd28d236ea055c07501562ac42c285970e721cec33c87410d5e042428c86830be2097c9748d2924aa03140cc8e8d22d24bd45198a37146a036c1f3829103aa153a084c5850f0625c469480c51d1a26a44d6881d123102ae03a85850b2e1cec33c93b9156234a492a80c5033245a45cb4075821202ac03a889d075e16142cb87450d4e1cec33c816504a251844a44165917234ac4be4109821216142cb873b0e0a36242db8679261220da084c075015616142cb873b0e0a36242db851b0cf2059498490e30e8a1a9c084825128c22382084c5850b2e1cf42bd88a912ee190c231810882cb16142cb873b0cf2165415b885505ee22ba055c0ab05ca04ac03a84750b0a165c3a286a70e8217c411592b502ca1dac3b68251268e3ef42a482f902a6028412ac5390e5508ae03a82e5015616142cb87450d4e1ce4341873b0d1619e439e8595056e08ac105850501da3cfc06d89d315ae5024a38825a8457095411582511d8e0be2115c57b133e25f44e2826705c20b0c8e091d5283e523411542558a32165415b82d713e64d1c12a825f1a523ef406291d701fa051c158ccb51be9095656483e715ae29a455d40ab8a360ec49cd85850b2e1cec38280750cf2165415b80ab0562417c31a8828815701d42c285970e760b9428d83b127361c54345820b04aa2d7c08f80ab15350ac61d885850b2e165415b80750e761c1428d939b0fe62d7c1588ad08fe716142cb873b0cf229a492c463585622d7a1d8c5850b2e1cec3828d890cf216dc984898285cb01d417283af90ae26cc2ca82b7173a0bde5348ed485cb16142cb873b0e0a0b945d2880085cb01d42c285970e761c148718199093e146c38a86790b2a0adc9ee80d105ca069c17b8a6915510b962c285970e761c1424f85b712e24fcc795817b87f231e2083c22f046608c203ac595056e041c03a85b702f64ad4172939b0fd63c1441742e58fe63c14447417b820e16142db817b05ca18d469942e58b2a0adc03a85850b2e1cec38285b70a36438c9cd8aa680eb26c47ce8f990a0a13fc1be837b099a382c7cb8f931f2a4f2403a824e82f716142cb873b0cf21c142db82e5115e146424f88d31e0a0ec2083c595056e05ec1d781070a0a112483543af8b0a165c3a286a70e761c542db92b502ca347c3fe927727360ebc40747fd911e4d1c35dc4831f790ebe9cd8255105e119441441658b0a165c39d86790b6e201ca6287fc820f05940bd85850b2e1ce4341873b0d161c141d783250d76041c8719277283e4e421d7c5850b2e1d14353873b0e0a1464128934727720bf41f0816f1bb631646c4939b075e2b1a0b2c58502f60d749dc8165298e26ac08f8b8082cb16142cb857b0f12274c4be816527c126ae2c285970e761c5412a94c71b7905ee2c285970e761c140bd89ab17493b565af850527b12e9642b91e9104926ae0bd85850b2e1cec38283b10cf24f7439c86db23e22e7499b8ba487632ea48f48aaa82f716142cb873b0e0a19e49ee87410be21c5439c88010f0626cc4b88519093e438c6c48255035626ac1d8817a915f20044b88d2b115d35ae3ff8ed50ff534468b492e1177b03540698c7e970325bc3fe947912f51aee2c285970e8a1a9c39d868b064a1aec6b58a2b133e34445c041098b0a165c3a286a702ce0bf42c285970e8618b406d810903b625e2553c5850b2e1d143538595056e46dc7058aa717793c162338d5c977b20ac4178bbd0fd52a9e8db8aa711ae25dc0ed9460954f036c0768f04867b19e412f935685ef127c28d93f3067a0bdc55353f393560ac44d453dda7ba26cc51c92e915594f76871895792ae448c0d28a00a3e316142cb873b0e2a1cf412a93f282f7127c34185850b6e15ec12f8f2b067a439c0bd89ac9acf508ca294b0f961e449428c853716fa1d040f285f11ace08a28a2c94d1a56228a869c46308c22482862c3eb149d3bc61f58cac9ad73b541708d6b14dd340e29b93e48d77206c35d884c920b4a0432946659a060ea4656434986c6392a172caad1a56241212ac51b04a905b60b6914484ab434c24f81c5833203420b2c0db218a1ce4341941f0e8618b43a085f10d5e1614252834928b6332c29b9455195a136412a8047038a0b948f881650cca4f7408485fd0052016a371c6e322be3bc29f9c51b0b6e15eca6394ab0c85417e2208c791d1a101c06283a11a52)) (q (ReplayFast.packedGroup 6 0x4b2c2f641658b6e2402084c5190ca5040628c8f0481e309cc0fa80ada7d643ca03ad0bb1dad00d603a8035015a211c21a8b30815b00d44518075006a1614214859511ba166439d867908520acc57d8d29018a040201ac03500ea02b441e8431107210b44208519107e160c2db820b263220ea056c075085200d421a843d08762cac2db8b151516082c20a8b1d018a14745948461241100d601a80f1015a161403a857b037a166439d873d0cf2042421491310a3e09540ca8199286a15ec0b2843110ce497443a416590b6497442e41099d1a082c0628d29105a494c92e8828806b01d405680f1006a16142cc873b0cf216dc21481650a3e347c20a80c51a524f3c3f54035821203c40568075037a099c105803510c221e201ac5850b321cec3458035077a186a133c5850b321cf42bd8a5104ce21b492e888484cf16142cc873d0af600d4414925d1059059640780351035042607880ad1022215c947880081e301d40568435087a03c42c285990e8a1a9c39d86790212290c55a8d2901fe321a084c075015a10d421d80f1021205942c285990e7619e439e8e8d018a34a42bd820b1586523456941658b0a16dc52c8b6f0a3e0c9468e892508c6305a078c075087610f421a8b9b0b0a2e3c74680c50b321cec33c8d29155102b6078807502ca099a01ac5850b321cec33c8d29032a00d439c868304be439c38a85b70af6146c24f8c9519a206840568d1f0e5e4edc9328463062e17a400a84050cc210c419a42678b0a10a42bd85990e7605ec3f593c125e620a212ac827086220aa0f6c5191a3d05960b28075087a10d40788585085216542cc873b0e8219e435781ed04aa2afc695890a84ab3a349a880c51a5225dc6048ad883db16142cc873b0cf216dc29e851b082a031469488d71aaa2b4a0b2c1bd00e903c603a80f102c902b601a85990e761c542db857b093e325466881a10e5e02b418b81ed197d05962c285990e7619e42148165106d05ee2c285990e7619e42148164821316142cc87390d06099c170828f01f20bea078c075087a161408485990e721a0c39d86790e7a10a4078817b04d209545a982fb01fe03e4694828f04ce2a62134c17b085248ec12a843d086a15ec5e4948d177109567468c7901aa15cc9bc81b1279503c603a843d086a1654159812b085206f4a3f820b0b0a09541348ad704ce03c2134d1890b0a166439d86e911ba095456b8ac30f461e9424f80f119a243542b0826b04d200e41978c790bca101c569863307420e348658cc31e6d09562c285990e7a15ec12f80f117de523460c41bd8b0a166439d867902f710a49868165a59234a2084c85902ca01d421d843d086a161408485990e821abc5c7935118122e7a084c585021216145558ba91756474a0b2c075086a26b2084cb5f0212097c5544109973a03c62cc873b0b6e15ec24f817b0e5d01d603a8b4f00ea228c07880750b0a165c39d8679228a2bea078c5850b2e1cec33c810900ea2bec92a819904aa34a4062916902ca1d14353873d0b2a0adc2bd92cf01e206f212ac1650b0a165c39d867900ea2bec32889ef25d229e20b2c07515f616542c2859702121cec33c87450d4e0adc07880750b0a165c39d867928e21cf42bd89c90a4605920dec9c902cb49744ef41098b0a165c39d867900ea26dc0848a3b25d22bea084c0750b0a165c39d86790212059457d4109936e16142cb873b0cf22ebc57d80ab834e495203ac075109201d40558109037a16743a286a713320954124946111e10956a3188c082ff032c0bf827e837b0424055807511c6261c50a8a870196068c95f4109815601d40848a97133228942ce87450d4e1d0432e824923de068c0f180fd257d04264c38a87142a068c2ce92bf0e761d0406286790cba333c57f83251d1a4c1c58440ab8156042403a85190b3a1d1435382550e8618b42db8d5d05c606f447842e39156118c4c6425591a2518c4b641bd82ce518406592bf02ff076c08540ab821201d4543898711c6032c0558b0d0a5e167495f8d3d0e76066457f926505aa2c2c9e88b0e821301d454b851902fe04242ce87410be21cec33c807504aa06f49a383e11bb62c9a12ac17f021201d44cc8251268e51541f38b4d26a22c6a0dec98b24762614a1d8d6682ff01d40de817f152e02ac5a4417f8b3a1d042f885b71322127c8ab81992432359c4c584611319042603a8b108157127c28d81a722ad01d6055810900ea16142cb873b05ca14642c285970e8a1a9c39c86830e8217c439d86790e7a16dc2bd817f0c86203412882fd026a34a441b417f8a3216142db87eb0eba1fa43ad8fbd02fe491c12893470906028417182550a910b962bd87ed2782214c41240ab821202ac2ca82b70b0a165c3a286a70e7619e4172825128c2238412f8d291f7a475c07e80ed1be90b9633c88bd1a56260a115c3eb1cb5042603a85850b2e1cec33c810904560b9417b882125d220da17bc12b0b0a165c3a286a70e8217c43b08d6b0ebe1fec1928c87049a41dc860847505f2028429c82e30e550b9628c85850b2e1d04357873b0cf22034604934711424d4443283e710e651c441b422b821221620bfc58524aa17bc0ea9316821301d42c285970e8a1a9c39d86790b2a0adc055810902fe1464128934707c203c4115825b28124094220850309560be416f82e10562) (q (ReplayFast.packedGroup 6 0x291c527846925ce0f9c6dc4a0b87e215ec9408b9515662ae46bf824b140610dc5054ab987ce4a5c55c4baf921a0fc440284290b3a1cec33c8baf259e2f042e0cbc50852167439d867917822e741f58bc90b822c3e94a8585161d2f2621485951aba0ad46c54bc5921a29d25e0c1a325d24a545bd4baf88522e569299281244526261f3933c9017148c5634805921a2b147b48595056a202c4028bcd1a3e2622405cac507e23da46ae8b9d1016362a49bcfd11c8e076c812490d926e10a44868e8d18f2528c06285730aee13dc9e584c9261e4b3c2e88a991e8e166439d8679172a3472486c595056a00d42ec890d05b20d3c69a490d926e4b3c624890d175d24de01a8937177714bc5cfcd950ada4f2a49bcbbb173e167439e857b126e35743af85e91b96068c5cd4bbb973e425c1708d5c926f16e42a8855b0b6e222469d8936977314642918ba4975f2eac68f8baf08622c4a5d7cd1f16392436624890d1a3e2c6c2188bae921b11a4230890c975f347c59a4ab3958e10dc55942e58e7a497439d85b727820b943294bab8fd210c4484490d921a10c44914a15a67228543294ba98cca2f025d2cafb123e2c8c6958870926b15ec99c86528f0f165c39e92a1121224d45fd878724d21fa249ac57b08d2523466389350a6e24da5cfc5230a4a2814462881513fe286254dcbdf07ce301a520c5230a4a2a6c5204ad595aa10dc8fa4ad595aa10c455c4b9d979a243c6ae4b9b939a49744f04b97834606525cac5e91a520b825c7d13f06fa4ada5c0ca571732303ca2d8c1296fb140c2634b7984660c041654b678a324be247dc8fb16cd29a645e846313c1289e2928523144d28f60a6803d14d125a651e8968884b160c21241978af2065c8614287850e393a420c89311222c7c4204b6f9f6a38a40ea8e36947b094451e4207a6ea081a57fc52515fd2d9686386ee96bf08ec7924b59846a1882318c58b0c61246e01e891a969f148c5ff4b0996124ac25a2c537071a0fa45a24a3d849628f217cc32f05f12d2e062876c914f229c23389609653127c25289ec963f4bdc9358c088c6318c499b4b15962a2ccc2c38b4a962b16242c58c34961f3c14950846511892c3621d842d10052c2e7c38f1d01ee388a584c45f08ca2702582c24d12a92bfe1258cc895d714942918a549267309421a889285ef24cc17b4ac58a4a148c4ad4a6f893e17b247cc52114dd1c9e2928726905f361c47c882e956b14648da4aaba0322fa21a4d0590692413a554c2472491216e6d58db4905b20b442d4895912a0b32553c55313b12a76656912f2315099e13383c4945714842928a2a94df1494537409b82de026a54dc437149d2a669f586ee950f32d437748ff866223a245cc8ff117237aa534c083029928a67058a291f25290e4d4853723910ca62bb8328935326a462f4a3ba65a318a464d0b7119128de2918521181528d62ea85ae9467148c9034a2986c63e5250ac46308ce2fda4ecc57d2481274e2158840939f16e42dd8b78937f47cc62349b781b63d8a4d8c53718d126b64cf90689357392c7ce80f71e7d26a6625846b186d26867cf90b5133f3194628846b1875261e21a843b17d924c6282831a905320a458949198a16240c9fb89178512242e12285de9207053c0a8811b037e1422457c8af1b8d075e73981d71bcd24062298e6491ff3b7c07e80f71d9d20ae41591e491f30db41b3902a91cb377c0ea8de091a7234c472836f06d639aa472ce5906e24202405c3eb07ce270a402c8e5101610dc40248e99f42396407b8f4c91cb10f421c89e891c73d5c6628dfc91b339fc6ea8e9291a74214855836d1cdd23265e283e917b922e67fb8dfe90bf0d4c8f2485b90b60fa442f48af9a4a075c6e742879bfe0a1c71648959a1a0a82416c3eb07ce21aa414c3e916311b7636e882d22c637e22f9c5f3089e20a23fed1490ff921fe71483611c4d218630b87ca90bb08d4120830c824304847d48e1f03b23f1a090cff902423eda42bce1f1fca0d9c7ef485390a638aa42ad021203e0d8c7194853a01a0d8c808483997aa51245ef482f9c6a0d7c71b482d86da0d8c7a7482b9a1e44aa410c6110bf20d7c30047cb8f9620847008e44905320a421c842b10fd20a644a8433184d209e1f88674865315d419447fd8ffa412a412c0db1681208682d908a8ffb391c1b190548fe751d418747ed9c2247ec70747eb8f462ff423189208fd32fac23189168edb1db48b447a388c211a449d478797f224723c2c465250d1db62968ea91b3a00f4a2593bb00fd1dae618843511391d8621e843110f10b86170846915891d7e3af846908c223223afc8c508c629323aec75d08d2118447c475d96ca118c47a475b8b064aa42318461122d0cd619a8b9508c623fa371c8e108c62b9a328c5c323de09240d18bba8c6b22dc23189d88c6732ec8a68d468c37076c5ac45ef8a462c8a2f4cb1f11ca1184474453d8c4e2c1228fc24b04110cf619e92f4880b16dc77343b18b321cec39e870522810ebe1f4852327ca42fc8d6854f258a05548ad43a9a2d24eec19ec1b32895071624f81c521c50cd6234846112050c5e1c682f885f7119468e42f9992a4c9453342f7987a118c49e42e588ca24c2171c5950a050b8646a846111b109ae1fd882284d307945be4267a6fe0dfa078c2d501e109562db849f037b) (ReplayFast.packedGroup 6 0x1e1ea3384128bc734f45bb44c581760b6c462844b8ae62ef4209430b95f6515457c42a3a59e0c9496d40bb82f60bbc0bd84c501760a8c14cc5cd0ba20c2a05dc4c5048e005c2f18429119602ec0bd830508960a6429793cb0ae610449f4905285334b3c45b87230e760a642cc444b84da4934999844a898b005c2f188cb0176131439d85990b0252d2151c2a30991178e05d859d0e7605ec26292850f0e230444a85e28f0f167439d84c5060a0c1c3c393cb0ada34d23c3c0bb0b3a1cec2628305250a05ec3c385e2898b05ec48682d311b61312486c0bb116e14bc16c823127d24bd245bcf470af64a1445b48db84da0b4c92693331a1a0aac2b388c59afa1322225d21708960aaa460c2a327950a8631c924d04760a82262c26d098922de9678652907f14642918870817752e400bc017085244fc22740178b2a20fc2ca80bb116e005a2f7c0d50299005e00b8083003221ba00bc3251a9e04a400e8017003e1124626430995f617bc4c142998b020c2494940bb853212ac9e5817b01760a662ca883f259e05ec45b92850532225496d48b787e64ada44ac26d05a60bb4262c6390476225214cd2cf098a05ec14c83050f0f09b45bc45e3a59e4b6a150d21705410c26a188c5e854708d41514299861212ac9e5878705b6165414c922b0b9a0c3a14cc78702f60c242f183250b2a48ac2e485cd03260a62437c4491083105406a937885330b6c2c884ab061a0a4c14c88408bc70b6c2c884ab271e4fdc14982ed053208f42f185c91083065c65c80c327e91e1e18484ab27961e1a3f5c5d1061d1e1e0bd8309017702ec7a392cf1aba0b843ae875f0eb6348c0d18a688bc717642e990310bc509be13794188327164411d823f2872064a05dc59104da0bb431c924d047602ec9d34309861216542818b7d0ae64f9c20943098b2a20fc967817b254a1fac2ca83091e8e1e1a3f5c17b0b2a1fac42088b705a621ba45bd2cf1e8e4a146ae486f84da0bb4926933328f921062b38b7c8fd716543f585d124551fae96784c502f61764176830c898b4a947a387eb1a390c2616982ed25660c242b384c486070c0c950483f8a5e48aa41dd4bb28e50dce4a58915125e24841f3834506e520a62ec881585b61fca405c52f295e36520bdc17b0af648d459385990e7a523459c4805887a212217dc465193505ee0bd82fb0b0a15ec2cc873b16124da453f86528b83146440242fb85f610a489f803485f70bec2978b9f00690bee2c2817b259e165c147c73d0af62e6a0c8d4c9182505ee2e0817b051e06442e082fb10134f2c5de92f485f716142cb873d178a15ec96783252952202417d8a4d08be3472147c191006a0b6c2e0825f0b0a16542ec82b5061644fc16f8429069e165c5e294590e721a0c938828e9013299492e8a4e900b148c5b445c195a216140c88035100a170457d82db163e20249a88af8901314bc28c8ab9101520162c2880515a2526c4044805806a2beca5c913f085217be28c8ad11426262456045c18a5e2beca52903115ce0a2c1c68ad0880b14642f742e58a32148c48f41918b82232c4868191080a0b9421d88052796126c41f884510762d144234805921a170420288cb24664a54967930f1a3910162c28805032210a448685990e7619e440a84050b0a166439d867925d24b3c3af93531a3920562c2928110132bec84b8d32900b064421485c111962434a2885990e761d0440285f11182231433c88b7080b4f2c2b9931083231704465890d0b2a20549e585730ada159c0c8880911b6091c2ce873b0e8219e42f88841252a21bc414840516462ee4a18482990522c82437ca9128aa2bea420c59d0e8217c439d867913ce210449f8519163e50c443789ff123924fe5d285232861210642089ff127e2c7c4a049e7a50225ee2028afa90131704465890d0b3a1cec3a088050be2230440488c5931622ac932899490131704465890d0b3a1cec40287410be2230433c8f6917724bbc45d89ff101123064ba8afb1a0625fa40ac90d118222dc46285d10b9a00d42ca881510ba236a465c4f726452306967857b0b3a1cec33c897b1196279c5e08a211182499450c49e793fa23440b28afa92f7254c4c788ab02ca2652462c5c121ae13242b9856d0ace06444868595116e236c40ac2470b0a165c3a085f10e7619e496788cb172a2f042a783e9118a27fc40a48db856a2af2465c6790af6236c5e08a711196499452748db91b62b1c475d3c115f522de2c292cf1ed229fc68e480592f622dc40289c285cb15ec5908b3d167e0b942cc482991d6499459f480b8b2a202a172c51d05c917062e0852f0b2a48aa405d487045208ec85d864a900b49944f345c1921a170450582470af6201421b8bcd121e202c5898829141d202e21b890f179a290468f4805921a0fc440285c114160214123880b142e287459088eb1632068c1f3806d1d2d285e2c285990e7619e49749321142d202e559880b151a2ae479045c1921a4b3c5ce8805175e0fc42e08b0e973b2ebc402890d0a4a2e725e2c5851a724ba25d7c90d17292cf62c0858516792e762ce91211781282e402890d175e4b3c5058b0f173a285e5e28437179a243c68f8a16978b232c50e8a4f08d2347c2dc8a64973b165412581a3056a3f02587c3f10b3a1cec33c8bc1178a2e741f58db9161e35725e2c8cb143a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6634c8a968bef06dc00a40c9819200d2194c351065114e61f78b888193032429c86c30a3616dc9de88128193032429c851b0b6e17643ad8ae30bee146c2db8813297a22dc2c292a908c623c22fbd19b0bed1d6e3ad86c38a72466c28d85b70bef1b8c68e453981921e8c298894d0bee1b94631852108ce14e22fbd2d1171617dc631859908ce1b0a2fbcd950bee044462747a38eb62bea3c2d3a115051d6e34c926103291a669d08a248c6b06a4a5445e38c6a119c95343b188761232064c0c9035606649d640c98a4203245448585035606640e4d0d5093e2bea0d5c1c9002e06ac606432fa34a21e20e4c1ab002e072400b81ab0a46252457b84c5062f032c44e41ab819214843c28ad081931e8c3ad85e30a4e0aec2bd93a11b9213141d881ab065e312468e874b0b061a6449787cd1872307c0648316916f166424f88c0912b032c783475b912a22dc23488fd0eb625349258cd0912b149c551889508d223823adc331250a0984484875b28be3a3245bc52727363d1c45b48958b76166a409c4c525e235721d8c57b0762154c2a88cfe8fc35114675478d95d2223c49e8d2b16751ca69d08a748947148425146c399f61cea35ed26119d5198e21a89fe8a7f01b473f4539a46a312468e44c5a41215442ad91428947148c564426f896609ba250d3b121e111be291846e87fb034c39443e38036525209ec46302790ebe01d9378861715f452242758afe47820b6c51907c5057e2908274819b097c1308984818f092c78940158d7a057c0fd801706161b0c1fe8015139a50ac6094015a7da04ac17a80150f1e1e344f589f9161a0fa4232859d0bd61d043a185f10d920ebc9f291ad217e14e40aa816c802b069c00a849f102500560d39267277e318c3f087e307d2346426288a30b3a455c06380cd0e82154c25084a30be2441400a93e50cc614fa1fecc0d269a316494183fc8dc3127c28d91568d870c2c35e80170d864a144e68a7f13d64fb444a46c3802e1b0c9cd93ed239d1b0e9428c0d269a31641fed3ed15d90c2e35e815f07fa0c2c36186e1134e27e4406849f13ae160c86488c18e7647fc39c430b87fa0c2c35e48b794a63472370c6bd27b60ff2185c5212736273453f88bd08d248246ae80c51d1a0c2a1fec6bd02be005c2ca83fd0d862e1c44e8c3121921cec33c868b0dc10ff600b8c0d27da4d341fe921b1a39225654a89d68f0b4e6c4e646e18bb20b648ea80c522a6051c086930b05be4fdc11090e10ade38bc49846c38b2a09649fb938f05da0ad235ecad10d7a2bc441b843b0b3a1d0c36480e323591af600b8af715a2176457d91c319a20cc49278ac08d3b2a5456f45e38a4e425c2cdd1c31a391316966893282bf005c2f1815f14a24e849cd896a82bf005c2f18a5113062b44a21815f15e211945168aa71a39057e2628a131306005c2f18a510d7a20dc0af869b0e0a1d04391859b1582110464683e12681166e21e91c682bf20dc4c18ad1142616542cd8ac11d1a1a7456f80c5086a11c40af46bd802e178c4c19443145a2b44528857b11c211a48768469145a12ec2a98d1c8d3b17641768ec9270e4fda2f1c01714a22bdc4f98a7d0346178c62c92830d39178e00b8a5114fa2bdc4f985e3088232341f0824b151e153c332c5550cca1c8a2f1c89d181a29f452885e317c11a765728b7a8ccb19e47bb45e3887a2622262c017098a005c34e866514a2510c36186e10bc64e843a08ad10be21af2370d3a115e11b0e51694b327fe284a332c66509891af612594308d3b1a7400b84c48d3b005c2ca869d28860ad47e994b90a091a7600b866595ee2d245cb8a7c8bc716649d0919a8ab3092c10744c592d627cc9d0898286eb0914186417b8352259200bc057285e015c465830b00ae05ec2ca801705724b3c255859d0e7619e46248d5d099217241ba857704ba104c062827b08e10dd62c884ab03a20a9a1b9c2511609064640e8afa80af015c4048017254a16643a085f10e761c5439e92cf0af6312468e819117021994a468c4a860709b4a4582cc82bf35748de8a9e80af15ec02b815f254a166439d8303189234743c284c4860710a400b817b0b2a145c264857308220ae48f3415f80ae10a400b92a50b321d042f88373060631e42b98c492796132468e875f0b9a057a181c05706e64a941ba83030b6e2eac68e4375a54a16643a086af0e7615ec35e85b727823474484892f103a252a1b9c51706e637dc63c43738a461464181cbf308622f0a02bc59d0e76015c1818373250a24d21b9c0170b2a05ec28b92cf09920ae48f392f48607015c2ce873b0e2a1d042f892a50a460c0c2db8ba91ab90c0e5ec8c492541015e00b859d0e8217c402b844118f215cc9528c492796132496785cd25420c0c0afc6e10669015e2ce87410d5e015c6098bf5181e20745e3405782f64a942ce873b0e2a1d042f882810af6148c02b93c106e64df44a540578a464a942ce87390db61d042f8869d0e7619e457d8c39129a31c45f385e3068a11a49db8ed107ce15641ba84270d862dec2a7815f00ad178e8d7894c898b2854476430b861610d4218886486174c0444043038ebe4d4c18140bb87f6423a00bc017119602ea151c1cf055502ee05d880902f60bbc00b80bb0896131c5c78d4d002e131405d844b098e2e3c1518325048e0b6c18585e3018a) (ReplayFast.packedGroup 6 0x1204025410f836e096c7e540e79eee09fc13282490d4e197c8f781e301fa024a045c69f0e4646a2027c58d0b55004628c8cfc801728e41d281fb001608ec0088211042e08f411f8759070e43ec30c917d0bf24e2c14484cf03960f7401984d3011500462b8856d0aca15bc430400b8ada4a7c2e58a390a5e002c65b822e8017172c2b68565147214bc008822d0eb208e487d81cb0c0208d49c5800b046e179c27980e709aa0afc8a540118a1628e429781fb07b200441e290fb070e043c15e917d2716002c0738611009e18642f382bf079e4daa15ec2430395043e8e8831880230f1487d91d122763404122810f04820af46bd8d811a4233a46bc8d4909aa028400842bd857a043a285c9030a150f668e8915100ba4e2c00582890a160a2c122814f013e072c120850d07b2282c2f346ab87d61aaa51cc2dd1956520405a923b02510bf60b586a70c820bf4554920093e3176c70a4921857224822acc52525d2068c33e841f0ab125060d190ce90e710bc4a0472b81321caa430c4c90b9215e23a9cda710263b1a354c5190a462f0a343d013206a0764733461f949e04821c9c87307d2225a19fc315075a0e4c354807084af0a0406d82570b520aa40f7915f1cba3e8c07e8ef285530d741ac425786ba0d640f7915f1f4a3bd407e8e6083df3d4c2d48f50830300643a9409d81320274785411b98fe3eea077ca3910c1011e02392c28147529c0da408f81aa430a023c0471e763104508404793e23cec53d4003869e03bc00f80a3008e15042788245047e138c073805d001644b408d823910420a249d584cf0006142a023c0a301de15b42b28047011e187c0f740478146179c0e5804701de0a24154805d051608f41ec800b04ae142c8d181810a1a44d448181fb0d0d0aa62b68565070e07be87d861909e620842fc836106360aa430940a381de007c11d82350482002c14480e700ba090c051838721f644b41cf81cb0c3220842fc811b074a01241ee93ab02b243fc26740ef8b96171c2de80ef0482039c42e8b5281df172c2e385bd01de09140738b5304720c32077c5e70ada15942de801f0396460c26684f3067e0c7c30c805d011e08f409480ef0512002c8ce81ee84fb15ec2e292751a3906f624f81a90afa09f40de86768b5b16342d644ed895613d42c692ad04860d4c2764a3985a628e257fc0cb02d248a255dc24b0386338c9744a3984da0c0e99983028ccb149457f8665267d20061258451834608242288cce8567200415949b38afa15fc55d485790ae38741b883651c350a8e2bb856905450ace4d9824b14710a4e14982b296272b043138b62961f018c8c04b0d809201941ea9184955b17341e548f191e2448c55681a3147128162eb862092b7256c94d8a0492b74e849cd895a92b35094209493d927a2562584d0b32146405c84a90391cda0f64009c4d5002526fe4df8c30960b10b491e4aed8afe068c8aa4ae9834a265a572c5d908e52b260cc867a958f4f0c1a94ab98afe4552559ccdb1cf92aae60493a31a51136e24e84da954f066454ad2e1002d2a460cc93d1002d2a361e683a705092a2654490389023092c1288810951340cc79984191e5d293e5278a89151a07545b7841d1be12a3670d841d1bdd2a267da81db03b23c420ffcedd03fe2a0c72980ff1bd92a0e0ff8dd91bb9293e527841d1e2a37346f94a758fe221da534ce99024129969a2840e94a708ec11a822693a3263c06d89d08247048c3774a4f96de3f0a526cedb1c1a03cc7854a358b1e28d2522ceb11ba60d8c7574a41919e0d5a516c0430092390a512ceed1bca0d8c7754a2190ca22841a28880943b0f9c862404181aa010202bced700ad28668b48056924315a44904a0b808e282a2d6c4f50b592006128824d12c51fee3fd824d1001285e1a2806d1d75285625789fd18f1283e0fa826e941706043434a03888a447a0d9d0fd004606cc76b44af8a5e12bc0d884c893fb15cc8df90c2822f4f5408b448b8b72122a417d4c1105d24fe2c7893e88df16e4235846e93cf165c3a085f1153926262528cfc92cb160c2c08c2292bf1494676933e92af4a34261492582ce24924a5c57f12f9250622c91cd192d0a8617682a0927f17546ac493d834e069450144fd89fa2bea47ed49d12be069450442a59c72090407482a4901f23f43fd81a7101d233e9ea8e54903f233c065881e926b4f547544933885e11ba3f5c5cd0fd524862b98577054d1c86778872110390bc61788e74923f2aac639491d9f3e150485a490d98ca119460a48fd83524d623f0c961085a257235ec6bd0fc123c625a895691db4ea476548db83ea4e5a462c0770bdd23069218afa90c30bb48cf4829881a50dc20a475b8cf21a2c3ad4813819200d234cc861078907260489402819303242ca84b503921a64298881304161e1a409c0c903921a64409873b25d60e1c65580c50e2a09646b4945303ca0664533908d15f51e1e49894a48d33165434c80c9056a20a234cc0c903920ef434c478581aa49f234cc0c905b61a643c347298f0a2bea34cd235018a3d1c34c87291eea50cc45bc45f15cd204e2ce8c030b311f3623e8e12839300540cc81c90f9a204c290916521a9204e293923521a91f362a9855f2341072600a81990a42466c0e447a38042472a3add1d524da4c2a394c72915e11b0e90988cd028d)) (q (ReplayFast.packedGroup 6 0xeb21ebc26124724c7444343d18b06228c21493b8879f10a42988ddb13ce1fd21d9c395114614dc45043958852160c1ca852308ca228c2db92a0872b10a42c185970e760e54451889d106e1c1486c43ad906e1c1442691e90ffd0e5633c857b088249149a888cb10e220fc0cc85b7276a20dc3f783250c4e212a1a6c42910ce21f4296924513ce21ea027c4f5009d0d1e290857d0c850cfe7468441064300fc05c42e7924e235c47b934f12550a962b4857708120a9215fce95057e3a42172d43f0132024474a82bf884239da15ec58718750ace8148fd503b63932127ca1f12da254c0d48990845f511c4f98a7d03462bda054c80f015108465748b468337457c9a2841282e7457ca34415587d22c9a096c44b1f75049e16f941a823f11946ae40d78b061c4458283e1070e442a05ac03b016a050c06b41198386000206cc2dd00fa084483e40b1868e129c26b408d811a2d32053ce4d03b240a2050d2ff1c99024e29081a7280a156c7d340819df6381a02dc25b036e024c050805b014e4e84040824d049625c2053c0930142148402d80a7036e096c15c8fc104a2372450040a79b92254202dc8f100b6093404980a104a2257447e80a7086a203a053c0930b06167439e8739014e384c478805b049a09444a880a10a4248b42dc83fb24ba48644ad8463117e082c28282b9209e12dc847811f12a9029e478805b04a20934050809308ea25743f091470e761ce42c18475049a0944053929d09f9029e4a884b7014e229c8ff832512a9029e29086bc80b7016c0508093019e4e849fd405b8142024c12d8119014e0d7404980a10a42160c5478cc907a6166439d922d04b60ae440790271ae613fc1bd84cd1c66407c8108a2d005612dc189834d0d721b04301805b034e06940cd87910bc203641ff8f2d0e5e34340588f6c814f096c28280a682330ae440784352049033e4bb81a5140d028612d82b301420ae47c840a181420acc0db825b05723f0405481031c6502a640d88310346201a050c2b304b6028427f80a78572409a050c2b30142096c26682b9204e4094282837b06fa0d7480f9021204600e4189824f0e5a1ae2050c2b3036e096c040409384b606dc4b4804701030ae47e0407fa7fe2302038c5190a4a29c201bc5d10b9a51d43f5402fa1123b141d690a680530b9446a867b11e900067c58ffd00024004803802f200611f41178028805f401c0aa8001200201c4774822f1ffa00dc050802f06ba0ddc7128fff013201642fe8b0c805f01c47748ffd006e401c0009001045e00bc7b580a9025a114c08c80ce805f00bc1fb807f1e4611d40009001200e0f5c0aa8065045e3894021872b0256485a03fc0a107ee123c23a80711dd23ff401b80012002401c1eb815500ca08bc053839501260b9c0958e9f08423ffc1a9801f0036049c0408ae300fd02868028001200201947fe900707ae05540508e2482331c4c08c412fa83a0fc2049c3ad01250286021836f013244e4142402f81323892014c12f1c4900060388ee9057a3e2c0008e9f026600bc6d480011d3e3e2c0388ee9026600bc7fe8037045e00a41d28e251ac6134a000c173077e400c7c5900708fa0f4405083a506420fb40008e2482e73e2c15f9003014208bc803815508fa0cfc0b9812b26c90cfe7fe822f0a190c867fe835d06be185c7ff42bf80523e2a15ec071082900be80180711dd200bc1178ffd0e7e182430e80cf00e23ba405380a9057900a671280711dd2026401485ff0c920afc095813326ca3a7a15fc3f5045e11d40b98155200d00a604c80711dd200a4117805906ba0fca097d27b22ea2a32038c3cf00e2124c0978fff057e0d4c0978fff00e20c8215fc12f1ffe0de48044285805a4c52097c0711ffa0c4c8028361045e3e2c21f900680e33ff471282851d3e009c0488f8b200e0afc800812f1ed601c49f5412f825e0cfa15fc3b3057e185a142c3cf00e238941178d4b25824fa429882851f6600ac2b89003077e336c7c590072002087c04c815507ae019430d8ff48ae30f3c03893e925820ecc1f0844128250a161e7807127d24b042988e251a96088c66d900720060f441428ffc87673ff471282bf1ffe08bc1b18864857f11041e7428580e20f3c23a822f076649ec8ba828480e30f3c23a822f025601c474f81431f163dac0a78ffd057e400c05081730a1b191c2fe927b1c490afe7fe80711d3e3e2c0a18f6b029e05141e7812b08ea08bc6a58e25005a02640b986470bfa01641ae836f200a0fcc1e18cda80e33ff403880911c4901c61e782bf1e4600cc0958475045e38943a890031f163c9c32386450bfa181c83a80711ac640241d28688857f0f3c0958475045e401c7128f8b02aa05cc32385fd057e41d2269d07501221d3a000c0a1045e00021d9c3a507664fa474f44cf8e8e00cc1d988ec89074b6443a43cf845e0f3a240c99f07b3204c4df43cf966e401a117c22f1f1502e606b80b9081908be1178e2486330ecca0142bf9ffa009c1ae8d630c2e0d4c686900127aa3dac095833e82ef0ecc36b873e81c3121408181772629000602186d50da617f4070800100b108bea0580fd045d0af67b58d0d1e4508be8f58ee8845b15f465040e78492068c2e1873b0e8a19ac33c80e7041d085e1048d270cd908460a581e52449072e0e5848308fe45c20e5c5c30bd6) (ReplayFast.packedGroup 6 0x3d441b883d10ce0f5c43c40f587e22f3c16d911f02e601541458af118422fb419883e71cce37ec07a859b16550a2e21c83eb1ccd05761f88bcf10f62fc4611805507ce1622001c4cd02ba2f3c1458565000614022b2c5d70b56159470a88d3227e0fc2001c28b02ba175c51c852f00064372145c5d7092a10342b782db0bae057426685690b5614042398bcf223e2b7c145805507e219bc52c8a1d0b1119be0d1866f03864394974466f8afe2c74595824b092611942ad8aa48b1310e473344db834609fc33e865d26e5120e1208b5882bb057456f911f14c62aec59a428d9436003452d428b907a2aec40b415d851613ec1ae8adf223e2cd4618800d8386097c2c4849d034e01cc381870b0d0619bc32f8681051a0a4426c84db03ba077c90f815d0a76094c079800c85172b7c88f828b0a5e2cd46188c39093a01cc6538c088517175c2d5856521b9000e16d911f0006184c1d081730516345c241474785b6447c0a38cb503fd1bd606d834508660aa47a8915f1de51b56429887f06de0da480546bd8bae46522cdc25f08f913161fd86f4886b233c1a943ab8afa252a17cc5c7092907de0d18a5a838b10a417c8659033207dc2db81c50a3209f42cd42f98ed607dc0e2851b0b6e10a468e8583082a03142628ade83ef228c21a8c38838b07dc17c81c508c210a42e183ab086a2fd21d5c871093e105406288371f1220320fbc2f908521d1c3f4820b245e0eac21e9371106e4e840fb43ab90ca10d45e742f988521d1c3f482f904161f842ca865926361b542069379030e171c2ec892100690be60e2846108520be432c8415033203141d5827f0d021d14535859887571fac56142f9838a118460641c58e8e1fa417c820b0fde4aa42cc873b0e2a1c142e185950fea07140fb93a10d7a10f455f42f98fde4aa43fa8cd10b321cec38290e3007215ec214873904aa127c38a83ab086a2b4c5f587c527420be21d5c70521c600e424f87150d7a20dc3b3886905f347fc13283ab05f11fd660d843511111fbe3f78c19086a22123f7d2a90b321cec33c84290cb2066420a80c504fe2b4c3f5c435106d1fa63f48747085215ec3f584350b0610c42cc873b0e721c143f787f704aa438c12e819903562454206856f0ad210541f784b7162e0e3a3f7c463086a22323f5c7eb08c6307a3f5c7e911ae4efc45947e988521fac3f78923124e118419087e88fdf11a42318beb064230623f5c4290b061fac0d58199082a031417091db0b311fae19094be8fc31d845f047518b8637223a3d3bd089e1d1c2148751086a305c2308987245e10549b880c515e20c9452c8b83274209842549143248a25923a8c88310ee11842c1859910d61cec91784150cf24dc40628837064a1d3e8ea8b828e8f165422f888a8bcf11ac49d4455a5aa0e5422a85e68e7f378c47281db03b23b82397c9bd04964d0a0a7d32b12c102060408f02815f053c03080af1eae37f47aa83cd18b902be0a78061008a03dc0578e671cc60c549b7472d8c4e2e0a38ec53100fa446a37ac42f0de91c4e8718afa8447088c0a292c08dc3163489446d78afa1c72190c76d064250d236ad22f0a5a103420a8d9d0ade051423946d38512002c12d46c1823e4de235ed237101902ae24e80ab034e34c235cc2ad069d1a26887873d1b0609e233fc4ed1ae91966a1a80168c8f1194a024645a86a1402321c443226518c64e6846113c1187629493fe8c37163c884461989ea4422300c5671f75133e0cc80c522d2005a12bc97112fe0ab41a2825712d902c62c380b0858f0d7c26740c181820b1a2ffd18d14a5160616e88c487cb10e41f2428586de0a12259c4b329110af62c082bc8bf34c3c58a45e78b7218c22f0c919271d172e2bb8b648aeb15d454c45718ade530a2abc52518f9151e2328cf6867b12bc19e451d88864472102c2ed0c7208cc9fb414188ce080c102814085fb0b5417e413b8196119c09d450f80064432286c51b038913b627a84ed226a14bc8c844fd9472005a17dc3e905f5135e16d8ca48723002c1c844d3888644fa22dca931681100e2528d1a87bf09047038e2b01fe03e46f092131be1052e047814a83d71474684413f80aa38b209bcd971a0e0e9ca3d406b8a422d3a034c38d0a3a04449148c8b23aa054c33e86770cfe1ad488a91a70c7e432c22d8bd3027e1574200840303d601ac034850f07be0ba2099c4d30a5206a4126820f0afe04dc13f81330272414209bc6810cf2171434f8137190d134e0d485290afe19b4338841f221e1a8c13f8279190e156c09a85c4896f0fbc29c92c1155912b640887fa836712b40d944a784664a2a249c24b034650f47bb447d8a42069c9c6443fa81a155ca1443ff9c6616a471e43ed834e09440f193af0cb10f5e1988527034e41fc05543d18cf202aa1e7c09702ed0ece7d28fa106c638421d6c825184d08461088a22872b4b4c99b434d8196250a08fc11f088a229208fc441112e10a41ca887d106e0d3443d811f10ce491443c86e1034e200a08fc87d0a3216dc08f434d872a20dc43e84290b02449429b918b0e761d041c387050be232b49f283e110ce0d341c78879102e06a4871439587a24b5c21483950b06165c3a085f1076620dc1e8845f08ce170c2a383e111121cec33c8441079e0f5c1d683250ff10eb62cb87410be21cec4278a9d0a5a))) (q (q (ReplayFast.packedGroup 6 0x2e44a8877d12c6097c69481a1013902e62eb82f5223e1af4001880d019a457c015818127aa1b9c07d812101b63c640628085137a027c6fe8051099a162c05c897d0f12097c694819d013b027438640b9901a26f402882f50352067c3bf809d1e4a08ec11a8f29035a3cc204ec6bd137a033440680031e1a058c1a981ef06861bf2042c1810dce457c40680db1e324f5407d8625010a02744bf4085a2be203406d81810c4a074c79286e719e64f5407d80c5017202144a889631a52127433b92cb104502160c086e7101a036c78c81430c524a440d48aef138a021429f414383021b9c78c814303de13547af92c1047239fc1018f3082870de47ad849101c5048688f896d018a00ac2eb8003101a03348af818127aa1b9c07d824f04fe19f434d899121c6265207dc0c5009e1284a1a89bd06ae4e7407d898b12a6285c4c940fb81b61bd44e38e7e819b22f4015c80d0e8e0314066911f00060b6c0b9880d005610cc4de85d70c4a10bc28490dd0a2e03ec4bf899313ca097c5778631024243aa07dc0af0bae033488f800305b605cc406802b086626f4250842f090644fc578812101f6278a090ccdf0206320a07dc0d5018a03ec20640ff9e12040c6fc40fb84be12741fc8823061619dc0cc92b923aa4fbc5c140cd80062034015842f223e44fc4e8402b85b6203400185d7223e00ac02784a102e626f406680db13262654390851d131d03366fe82a922fe3d4205ccf5d22be3bda040c5870b16264a015c0af010200ac4e283ab1392127c4ba825f101a000c4e08455227e270a04fc6f504ae02760bd89ec8057447c46e80af01720b6c09586bd101a000c17a8f0d00560b7c1808f31013e033404e8f1901fe37f407d82191e520e640d687310eb61a1204ec2f50d7a02e41808f3103f604ac6fe80fb044a027207fce7f1e6206643838b5f044d033605c81b7045e3c62015c0b9140a00ac04081b71e3220340ff80fb12d608cc6b88f290286080473f402b940a02e47868cf5025607ec01580cd1e3203fc6fe80fb0132088410a8e7f1e5201bc0be917a81ff02e467a8a05019a3c6401581fb1e1a3d0c0a98cf3075604ac17a8dfd0086026407d8221042a39fc794805f00de1c6430486050c1617f436386491da60e2c0ba83310d7d03ee05c8cf509ad03362eb821d21b900ae6fe802b004e3c6410d8e7e8173000c40680db015f447c4cc409d8dfe39fa040c5d70032184c70a83ab036e0b6c652911f000605cc406902d010202e407580fb0b16036c78c8f29013a25444b18967019a34a412a8676813b05f4786880d040239fc1e180b5078237f44718eff1e92027401580ae81f706dc4ca898512a6093c0f48fbe81d708f41198a048173175c269941c810306dc7668ee501b6093a00cc2db0bae184c239400da26611ca001c9d7082a000c00685d70b1a16ac27a86f309f24f540628adf179e447c040801900aa20f443c825f08fa0d8c1b783531fbd0206001800d0bae16342d5911f15be15fc27a81f7034e0b6443c8927165a306469585b908c61034340856f1a6e171200cce1f1c320d841a98e1a801b447c00180fb0102463c07586f303fe03ec00c835d223e0032040d11f01022cbc56c80fb18564d546194081834a031407d80b9223e2b7c0408b1d165a149c07cc1a7195102060e1911f000606940c081d3003203fc07d815d024202040f08e2b01f237c20f0cfc503ad069600180ff223e03ec00c815d024207fa0aec35d0019048665a915f01d600740e988af125d03ee2508018817300642eb80b909f618042d540b98172000c07ac6f3082902e688f801901724d146c940b981720b6488f801906ba00342eb8d13219902e688f86bd00320d7400180b9060a2bbc0768415081a003409085771532162407a816901f607dc0d28ad681eb22fc17340b9a23e006407f815d06ba003407a915f017103d688f801906ba03fc07a815d86ba08ec0e9918d046a17fc00e800d01d607f4090ca5d051a281a07fc003082a00ec41440f594d2003641b883d10f6003443c40cf906e069c43640b9819e382200cc881179e0064001911f00aa02e407a81c3018a447c07f81d3003a03ac0ff40ff9c5603fc70340f59516032c47340b9979e015400c80030d7a447c05c80f527aa0d5c0c081d30242070c4738b2b087205a470741218daa2f3a07ac0551bd2141c6f584390b3e2cac0e18de1270207fa05ccadf179e015400c8003223e02e447381c304be4f1c0d381a3124e03d446340b9979e015488f80b90242136c50d4121a23e2cc40ae827f0cfa1a6c871812082bb447c0d38121965a03d63218dd081731af45e780550032070c12f8d2b07be4f1c33e81a30cba078412385d7061a0b645314019979e2b640018929223e048443d8055019600642078de9268a2a0a00ccad90006447c5978bf107ae30ac12f887b00aa2b6405c840d003227f407a412180062f3c5208415017220ac01f8644819f048407f873e8007033c001815d09f230da0aec0030bae16ac2c68c36819f000c2eb911f179e033c2d5858d15b221ec597856504be015407ac49314b9033e5e7911f01ea44fc14585310a5a06dc0ae80550b1210e470f81f7019e2b5a0fbc1a703ed16265788b2b184a4d54610428b8bae437c206415d906e20f440b88791f6221f207ad13f179e000c88f815d09ea) (ReplayFast.packedGroup 6 0x11143d286ab0f4103863e387690f4e175c030806301c21edc8d991190d1a1a3c3488199221e1ad431f91d5027603143bb80eb22d21f4c64a87d081d71ef42898c8f21b903863d387690bae16f493787af0c521ddc86e941d25f5037e29493a115e222dc57385b90d3903768cc82fa819f20dc8ea8850819b1d3c57840b987ee376a057c85b1499027e90a9452813b4834118409984fe50b204bc02325fa3f72029c7a3020d01462e290eb0d02098413f89a5034628ba026cab5241e28e4972402ba3f20c3a00cc81f142100366828c3a8007006420a80d5081a000c2eb9379090603ac3654003881a000c00c85d70ad215bc2d584c121b9000e00c85d7231e06dc3d1840d082a15bc047939521ba1cd40c4821d001a0e84029804d07e2000c1a9867500a21d5c1e683d52121000e006805307e2006488f800305b605cc0158839166e10cc88b868707d62d0a026c00d0bae0e84370835b0099014600c802b012e02640288e69202a076481b40518256014204ccea11bae076475540979cae403c0ec902e80a3025c0bb8319062a335a026c5d70dc20d7400c840d082a023c0bc856f05b643741fc81fb223e000c0b9812b00a64e6409482bb0a823124026805115122c2404c8f4b083a41e204cc095006601bc30686091f1e38c42fe828480a3014c0158003223e26a407189bf04ea2ce42358b42809b0afc0268b3711b2375420c80fe809b2c24740841d1d7900662eb91930032000c35e911f0b3e026425f805122be33e402680b680a3447c04e8050813303d400c40518032014425080f480a3045c00c8053001a175c43280f5009e027a00cc053001a00ac00185d7223e0bd400c8b37082a457c9ea809900a2013c2508865013f0d5c4134051906e069c59b805107f6221204ccf1b1fd63f647c28e21083a02640a8802d06de3f8443280e10dc202bc1c14051906e15fc06781a7110a436c44d4019882a000c88f915f013e4f54029800d0056175c70281a70032014405c84a106ae0fc42a086751072460c4db8b1a8173000c88f915f0056027c7028019034e0314029800d250a4d344df8ee3085e2d0c035932680a3013c37089bf17c210cc771401980a600ac00185d7223e217400c82d9009e014204fc0530006447c57880e3085e3d6c06d88d102d23eb2040c5e712890066241818103a5003689f80810006003441b8af1085e027c00c81b7223e0b6c0b9802b1c0a287c06d80e31eb5027e001800d106e2bc4040802b223e027c8af81810dce50d42178e05117e287c0b49456813f003441b911f013b03b40ff40818006003441b805315e210bc91880e31b7d003600680538bae1252028c8bf0152287c3149290809b1854309841b0a1100360068415030201349bc803f2869013600684150006447c8af805100561bcc0268d13246238140d18a1f222e292a026c00d082a1bcc028802b0006175c88f886500a6069c054884305b2013404e405390ca48bc1a983f710ad01162e5840c801b105488f800305b605cc2eb800d00a200ac062809f0b16097c022804d10ca2f345f080db085e14245ed9231037a292a026c4330856223c9aa8892808b027c12f80c5223e175ca0e884102f2000c16d8173001a0144015809d036e020402291170151011695e825f0b163c6470f921f008a036c06f80dd0cfa19dc428869b009a206c400889a809b469c8d986db009a014c2bf84b904aa34b425e82e9112615741b1846d084502060db80c500562f8449e808108f9027e06285d705b60034028802b0006447c04f809d036e4af450f8e1f04fe19f434d80b917c2020425e40b980aa210c8718846813f027c21989d2813f21942178b1880a300ac00185d7223e0d742508625082a103406283f90ade48c40db8051283a3d1c06680b901f6027c5a140fb8afe162c12f921f0cfa19dc34d86830bda03ec09090e318b610bc44f4121913210bc62940fb84be162c0e18563094a0a4406d889a819b068c0d38a1f14f22aac53b40b99fae020688f915f1e3204ac17a8e1f005a05c47c14051894210342b79231036e15dc2b48003223e10548af80c50bae18940158181075e01440408a1f013e39cc424409f885e210ca0788448103000c88f915f036e06040e980c5010210bc0548d2923be000c21786bd223e06040e985d70b56457c1ae802b013e382430f847b090a02be1bc8fe6813f091c18082330472078c0ee934b27d62cdc68a8ff105ca070c0ab8fd9161e3f82040c1b70056000c04080a9166e3faa040c0db03ae37f2028c4a1036e175c312802b223e384c5a1805111222aec40c405180064d7c06d8f008057260c88f80030bae20340288433137a189404084a1075600ac057825f117a032c6948677013e27b44ee89f50b720fec537409f800620340288433137a12842eb8625013e276c4f78b290109027e001880d00a210cc4de84a10bae18941d5911f0102097c24e808504aa277a042c5b904d501462eb805105b210342b78d35092a03341d5808500a2175c16c809d018a2034001911f013e26344c5898f0b7205a4660409f813e18a44f5409f81b625e45788169266e18bc082409d8c264332042d11f0109014688f8051010b29940ff880c80a3033401586bd101a000c2eb911f05ea03148af818127aa1b9c07d81210b16036c78c8085137a027c6fe84cd00a2)) (q (ReplayFast.packedGroup 6 0x43e0778c5100ae2f540878a03174d043e57380ef18a2015c5ea810f1896045c623849d13c2503406293c4822f03bc628805709422f52087c0ef18a2015c5ea810f0942311a087c05717aa03bc6288af3188613e4446816f15ce0bd425a89e104a23ef429081a70d3e043c0258ce507c24ef46ed8ba281df2b9c08b893b01de032c44640ef823209fc340874501dd046608c933514d9045e02b8bd5022e311c09d92a90b321cec33c812123763a3209dc119022e311c0908d4d03324aa4691832516fd046608b8c4700ae2f549a88a151896310c60f91470e8217c408c8bfd1a06313a08cc05717aa307c50a8c43228e1cec31d84af13fa10b49548a39081a24ec08f92210cc604ec09e8b7f167204349268ba681df4aa42cc40578232278409f8c510b3a1cec3828057188e2b9c0d390e3189d015e09f8c510232167439d867900ae03bc0cc925515cd03be02b89e1027e314408c859d0e7619e400b8ae725d229b451c893b1a56223202bc13f18a20d7407781410a06015a0a0cae701de312c59c813f18a204642ce873b0cf206643138b7f028218e41348c4e8283278409f8c51023216743a0865d0332223402a814103c503be59c8ae713c2223402a8591027e314408c859d0e82197439d867902a206640f1862703be2dfc0e08251174e0bb40774151895604fc54a8c5082870774313818305d607c40e6413f828627844468055027e05449318ae71672097c0b0852f092629b20b0c35d028619fc09f4151974e04fc0a184f513c222342c68ffb22122ff462183e502de1c0435391ef14da14bc8ac414393c2223402a8c4702a2311c4f0888d00aa0d740018ae7034e050c2218c4307d6058449d93bd019610fa0b0c00308860b6c1a78e451c2e32941f88531036d050e4468ae713c2000c02a813f0b1a16a41568b3904be124c53682d92212307c621862901b624ec0b98dfe827f278409f8055111904fe09f8c4713c2312c1ae85010286311c6b08151974e0fb4573414396722b9c0e183d1034e501a09fc9e1189604fc296852f17fa313c53683e70a6e092c2a687250db2207460f413f828604fc00185a913c2223402a8c4b0a82313c29b8e4c82872b9c5d389e104a2223402a81190286310c2ea815107c20f9c5fe86d30ba6055c12d821f2225055e1ff8e3a82a304644468ba713c209440a18c4300aa05442e1804b0a9e059c392893b0cb6078c0cc81a314da4f2c2b693cc82a304644468ba713c209440a18c430afe055c0b3893b02a2326c2da8f4702bb0b5c90e4157974e2784128804b02a31464627414387d605bc982804b0d4a170c908413f93c2223402a813f167235840a189e1174e0944625852f189e150412d8537207504fe4468c4b13c204fc2978a6d15762b9a09fc1c305023a1409f414398960d7460f89570cad05061288ba6827b310c0b7893b277a032c8de8dad0a2e167469e92bf0e8a2dfc0cc814105fa29b2090c01726363dec54a4119911a10cc60f41178a424dea084c31f064e13ca07fcb330232275207ac07d22a5036606280d880cb047c20a4063830200fc9ea82b9036a374400583a127d232c2030c48f0a5a0d3c66d82230a5a367449a94592269017e55886e51545002607f873b01ea1f8c004805f0e2e1cf4070405f8b6e0024030857b00ca017c03185190fba14542a9855f0f1e166439d87450cd619e435385570f361eac13d8fbd0ca609e409a819909fa1dea075c5b70211018600480610b3200242c187ce80c31eec08b873b024204f400480c90fb6048439d813d15f603ac6e8873b0d9a18ec030806500be1f5c64281430ef204ec3b7414394721efa09ec2d90012032438a86cd00ca017c03185b70a3214542a987dd027a17643ec8c850f8628e422e877a827b03ac69a41218012032439d813d0fba1c5403180650a32145424d8009154e19e4335814302421e4a0a1c05f00c6083209ec00901921cec33c866b00be018c3d887db0f32149457d8d29099e0832090d2550f21045e3dd873b022e03d62908715192a002457d939b0f1503ae07a80ea822f1cec3ee87e30e2a1a2c33c800900ca018c28c8ccb0a2a1f7c2af87ab0f1e46cc7bb87b90f3616f4136863903ea044e4fe8cb881ff0024070c1c50b390026004877b01c21eec3ea806100ca017c3e783fb027a059c3b7408988824de2004c7e701c21474004832501fe0024089806100c602243cd411380122e0c3ca805f00c621443ce878102de09240d1820723dd03fe00487970f660184031879f2232068c3c140898f562f2c3c7400982260024032805f01123b02004c00902c2044c030805f1d1202263e787d908d61f52004c0ff290603fca0e811302560224004805f00c6045c1648ea71d4623342d38e8f1cf61ccc752411791b603fc9758a390eaa4d9c83e83e30375044e03e80ff8fb21f0c030806500be1f543e78c850dda116207ac06500be340407f80f5197903fe03e80ff047a0e7c02e40ff9a0206fc0318ce70f9235b207dd4210931038607084d30fcd03d6089912c81d744ec68040e18fb21f9c03080e108be144c07580f50eca1164378869323664b7c3b140f581d6117c289806501ea42f43e740f580c21bc43208693027646cc2eb80f50f6a36843ba40f58bae01941ca80f50f5a36843b840f58bae49bc3b986b921b903ae001842900ca) (q (ReplayFast.packedGroup 6 0x1aa4111d3bb037d087e2bd80eb043b1cec07041ad97d22f34070873b0dae08745f481ad01c21cec38a870517be2f9c233850d122908765f480e10e7612d42bd8bcd177e2e8c3294219a77e26f210ac8c3148d08360d189bc840f140c09641ff8afe495c88780a283fb096c7e041f781c21cec33c8a0d0c4e28aa0f8c6530b7e056e2db806915f503be39d86790e7a15ec0ad948d01dd07be070873b0af6194c0f78a9f0c6a273a0f7c57b0ca601a454f41e9a85a189c2e040858db61a0c12f808501b60a44268842683c309d42df80aa83bf0d3457841dd8b724dda0ecc2e11b9617a20ebc57b039b478c07041cb9b32353a0e0ce130221069611c8374830b148c034417ba85a372c5b3416d8b2a52120add2550c4e2c02040c081125d050633c85bb0c4e241209cc05718c6317c2018c0682231cb4578408b82d20444439405fa802022c02f411588c209f2087c25f0b0a06540cc801728be45a2051c5b90e99017e0d4861c800f14940d1867a800b164402f811503f600a400284ab0b2a001c0878fba800f001402f84ab0b222a540cc811503f600a400380e101461d042f8852500d224244588335049636bc073411580be16f4255859104da15e408a80bd13f9045602f84ab0b222a540cc80070052045405192cf0271028e2558a950b2a0b5c15c8141039e028a09cc75f00d10456002805f095616447dd80290b2a043e15c859502720502014c02924b502f60d88a0e816f002c6e8405f800e12ac070873b0cf22a540cc80b7017a09fc062876d01c21cec33c81990c4e289c02f40bd89562a540d880b70332001c070873b0cf227f408785b50016038439d86790c4e1d742e0827c816f165400280b7147212ac54a81b1000e038439d8679033216444fe810f017a06c44fe8289069e113415c93f70a16242a087c4ab0b224bb42bc40bd8b2a246c41d82b9046e08d45578834816f001400380e10e7619e42558a950332165405b92ed18ee14b42c884130ade2c5c88583f7294a069205bc1c5000e038439d867909562a540cc86270b2a02dc17a920b04fe15541b9825b0572214461691fc816f038439d8679000e12ac54a81990c4e289c39e80b718ee28f205bc57b05b62d5492e8b56800b001c25580e10e7619e49228a9526a2355c28b8005017a355c2e885c9248a28f406a80b6817b2a540cc862700bf1d7403440058b220014745802984da0bb41698302800f12ac0038afb0b6e4d4454a92451aae17442e492cf038a066407087430d921cec2bd805f016e3d9c01e844115e22b849eb80bd276a17bc01440bda5c646b205bd13509ee12ac2c881b51a8e311412280bd0545017e7458004800f12ac54a80e10e8217c4003805f0a5a043c12d8ac11562284c0b180b72181043e25591bf036228e400583a927aa526205bc3e1105d017e0038adf15822b4455882b1130610c42919346800f0bd42558a95033203843a085f10cba1cec37487390af602dc2ec81c10a5e37441c8909715f650b40038adf0f52260c560810f00be2b442c181df03c605b41fd838d21960f9c0c28253022a11c437486cd25760ee40ad832b066605ea0e0c1c1038a25ea0e0c4ab152a02dc0cc80e10e7619ac57d86e3040a260c509851f154502de07087430d922bc456a80b7252e4b8c5708486837f27f422640b789562a542c881bf14720ea400580b719f106fe56a8af101c21cec2bd93d7037e2a7c292865308be25e41158ab6837f281c06b8a08837b038439d857b0ca616e408741ad81be292a0d2c76d05724c6c79a419f8a4a066403486890af619b42928b9b00ae092c4a0846103ca304c31c845116d9067629683ca80d309f42a8855b23410026004806883070024395417d8012441a0bdc00905d105e600485dc82ef002414141758012179209fd44f1705003e6dd88a4800b13dc00284ab027d001627b8005248a0e6c83084eb09ee49141ae84ab096a392c9919385209e4e4c75b85fb04723152002c00509ee4914255859109de45bc1cd800f06ee43a49919385046a4e4c11d8d5b20362a02007c4f720ce12ac2779245073613dc83092450956130c827823b0b9a0e9c80d85ad1821001600780050a6a12ac27b9245038a4e141c092cf07c24582002c4f7001e14d4255924506a213ac0ba800120ce07141ae84b50502130c8278e4b0a2e0e740169061062a0e9c2ce83370e821acc33085f1229e180c0028548801f12ac27b924506ba12d42c8907309de45bc1a881751c96419c1e9904f04760e74016901b001e41820bac377038a41aa0a0c591095605020b1d15d147e09444b5414184da16f415341398b22496c27481410a0a096c0b18175027221520bac5050282138454a4139896a139427481cf0b22496c8d581b50ffa28946b28025007a10a4522813902ea12b209cc0951926390472183130a8635741db81390c1e0cea0bac0fd1451050628281410b22496c4b4825b09d221520b1c1630283164492d814109ea2fa20b1cac10b22496c5e689bd04b61cbc5258b930cca068c292827d0d12072c33686a10e4a407c7bf865121820f4c1e74161834e26f20a8c5210afa18f20a0c25b0e5e409a09fc1d1227904f6a1481a7263d04ee8c691ec823311cc28041179cba16a473040efa4aa14f202bc9e101de314402b8bd50942311c573810f1672097c0d38ed9189d) (ReplayFast.packedGroup 6 0x165415a817b226a06340d8801106a60d220d8d2cf006a066426086e51e8e071491a81d92541063605b8595056a00441f8844f031905ee2ca82b5069e00d405b807102da0324008880b07e205ec28187cb036208ac2bb8449082108ae2738322836306c431189fd09bd05ee1f880111c96419c1b8817a816f01c40b680c90b2a00d43b6832103021b9c05b84488433015c04080e308c609f20bdc16d033206b407ac59d0e7619e46e580f524664a542028d1c80e301c40648595002200d40bd880b038a0fc415a818d889233520bdc071002205ec41b843d061105ee064810f00e200440b6803503320634062817a831b201495f417b85b6529c041915280e30324296816d03321654008803500e252bca52407194720c940388af1032a2d0a038c0711e8e10dc10c8d5c80e305ec21b807082db032400b93d105c63b5a07ac5550b0a09e454b40dba4fe0632064c035019200443b080c9269a015c07a822b00222d2453e889d049205b42e8823d295a4b9c0628461028e454c6068cb518623aa41e180db06a61b720b6c16d01ea08ac06486e5170e29f473c823d295a1cec16d80c50d16051c08682c518d9092606494b0848b2d241178194847b2d244a489ff113903d607a816d819216545eb8505089205b211bc5d905b214c470a807d2906524c8e281bb020d03d611b85d9045603240088b490b0a166439d8679047a3034571922701e908f60648b490b0a31b428c83e7151e091c9a4938e846f08ac0648b491292097c2c28317228508ae064897d0b2a14140088595056a4f6441b42278f960042112d27f26f206d42d194588447111c51a421f826609446bb4215834e088a0fcc43900210226640808883530814192418587ce00420b0c521037905762348184828706a4a0741138cb232cc8b440bd817a044a091ca31024504ce0d393ae81f712dc74640c786d60042009c3dd002501b629b8c6c80bf26c4633401180222f9402f81430cfe050c56080fb137a031c2ea805f179a2f8458d844300062e4c39b81f900da31ec48a8133149503ee07d80c7127e050a07dc01117ca050c15689bd1582031c2ea815d17c22e4c0d381610b52148412893af0e4603ea0b0c1430c36031a0aec143018e163c30c40c7958200445f280c70286058435c815c82c305840aec15d172505865ef8143137a05845f080c700be2f342eb926f21ba50a423388f32712244a0b0c14300be45620aec21517c200440b08bcd02ba2f4436b415d8d3e2f7c432816f02b908560b08bdf137a0944112821f0d3e085210fc011043e2d845ef857f179a4ed43298911058626d2112c0110a322f8a0b0c05f028645640b089bd17be2f345f082238a4209449d794290d3e1c8c35d854e82c3017c0a181991aea058210fc9bd043e0664008805f0286069c5f08d7517c9087e4de86270cf21a7c5ef8251042b4c14432420d9c423e1407b8f1a818f050c0638ac110ca175c02f8bcf041a437441c8614841b2f7c58d86291229031e5c98ac11636097c5ef8bcd041a245410a80c71abe086622f8056818f2f7c560820d122a0854063816182c22f82063cb1b04be2f7c063805f02862f346ba84f5095606646af84651f762f1a10ac5210a4629245f08a39178d0836106851917cd08362bf8bcd276a1a7ca3289bc82bb3ef44de40c797ca00465608be70a32004458d80c7179a32743578c09137900465f384a502ba031c266805f02862f34560857f137a460c28c80eb0022171439181e50d021524123825117260b64937822903322c4a0aecac1137a031c2668a4b0afe2f348c1895e818f050c02b845f0a3a2f7a036c5bd02b9017e560806d172617442e4805f17c2173469a8a4b041a031c02f8be10a5a2f1c2bf9255221e0736a468056818f17442e4805f17c2173469a8a4b049a14b45e38be70afe145c5e68b1b137a068c0e680c704da08642b0805708c243442fa8ab90e92333202fc215149601b45c98143179a017ca008bdf0e46505c86042198492174428b8caf04f20b7c33e9361059504de24f8136842b14c45e68bc7137a50a406ec46100ad01b65f382150a5a17442e685c91a6a26f406e814315822c6c5258bc70ab22aec0d1806d17ca245427a817309da2c2c4324215937a03745f08ac126aa2c6a06ec9bd042a14bc4d98be10ba2050c29882ad0b9a145c5e68219043e2f0c06e8bda843f050c9378b6327122b0210cc4d3028508564de814324de07365f38ac116c6200452541ada52e2bc20a1cbe90af62f340a181cd17d206b40a18215044e087c5f086a9016e03843a286a7172228e448989bd04a251844324215979a06fe07086d70e75050e5608be9028608645f04143837e2fa40d68ac10b862f9c10a803517260a04070873b0e821d144de86790cba17c435382511f7a47742a4945502a6050c5489182842b043c58d80e1137a1cec33c82150332068c00b8a39149508561028b12837f24542318056835b06b45f0821517d2088c51c8017036206fa111c1ad17c2089410a8223121d08560d68be1044a2fa4070873b0e7a19e41158237121e08543b680c5041a09fa11bc5c30af60c9411e82370896028c970943b170508f600b943b16b508de22592e10332189c5ae422b844a2bc422f8ab6844b2fa411282278af62f3452481cc844b06b45f08be90af62f34070873b0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe11583d91b650116022820b00fe1d5475480b480ff0114105807f008a082c3aa80db108203541e5837d14be0c949b381bb20f9036e3aa8021016b367403fc07d0649011602284411d1a03ec92880f1075d011602b85b9002601fc28b852d008a204c0e282f71ab9011603f852d0a2e015c49c899f114a31bc2be80b308520112059c5b90ca61be406d8c64808b01fc2e8804480ff004c03f899f114a066c15a8db280ff004c03f8c3f006901fe00992351026015c2ed81c50b2e1cec33c86e900fe0bdc4df80b280ff49142a0876d0b7a004c0cd8321126a047c6ce803b016a307417f807e818719e437480b389521e3488283e1078a0e1c22b92bb0ac22b5c197892681032bd45a38c57185e18a44a34079856a1fca020c8130b3a1cec33c8b0715ed007e5c68afd18de2a1478b8c748027030c03c80410166016c49a93c5088a4b0400986e10b9a3672009c0df0166007c061804100f2016c6c993c52582031449a81b707de0d741ad8d9d0ba2172c009829d01520204117820c802706dc12d8541010208bc00940df8186010403c805b01664f149608445126a465c6ce40c38082030a059c0410166030e25082b9018502ce03c801f07de010402d93c51b26111405480d5018a06dc02b83e1016608bc7028d0d2186037c0718e2102063faa071c1b700b6015c12d89bf01c615f4a07827f0a4226a433e910f09f2073c62285f10146192c29a814f0a95037e7c28f6508a63e02059c0790082016c222923e802738847e48fb91fc2004c7f8404180f2007c1f783e1140602fc059841500820c9402b80c5036e037c4528047133e38847f581031f09037e070873b0cf2070406787110876037c69e8b74808303140db80fd045e01040e28fea81fb06c402b85b9036e31ac4528047133e2ae47f58af1085e2b72059ca03017e01e400f83ef07c210a408f837d032e06c402b85b9016609b49eb82d327e24af46ae80fc816706c402b85b90166042463588f9141a07dc88193b2832f007c1be8429017e280c03c83ef07c20c940848c6b045e07da084c0570b7248b4084845f1aba063602b845f0b72267c3844109836e070470986810e8a03844cf8fee81fb06dc023899f1f3e3fc205fc01f01e602fc01e8f6706fa297a079d43506fa3b5a05fc01f05de01e40da8a31030e046c1be840d017e45ca061c01f29420df4152840c80f3007c1f78079018610a4222837d05720d3c4f882b9294206c402b85b9016641ba061c71d25e5020602b89bf01c602044d4940f034e118c2908cef134d01e604f8079081a03cc03e80c31a9d03ce04f807925e5027e0f9863880f3047c00f842902120b642988a0307de0f8403c807d0b0203cc4cf89bf0a4217ac123809e81e701f416c85310b021854866809f060e353c6868db280f3007c214810914060fbc07981b1189202cca478078816706344cf4079803e0fbc5018109023e0df416c853105de24d47a290cd01fa0e941ae8057036202cc3ac8231070e0c1c03c8eb51ee639248268401039102ce0798181003e047c1be807b1d0e02cc7388db11ec103ce00f83ef14060424214811f06ee0df429880fd07c2104c02b81b118920fe420480f3133e01e41c383c900f63a1c259891c81e703843a186c901e6063690c89be81e73fbc77c8e71090e03cc57884250ce503f60cc86f3008239c477c80fd1f5d042600f83ef14060f849a884af075228e44fe80c5081a10a41be8da5036615040cc82f11342015c7a380e10e761d0c33c86c9019a026422f8219090d036e893894e816f2b744968aff16e501fe7a08a431b65007e00f838f1bb624d41d140798b72115c37591150e7a0384116894715ea315c57f8b848083015c2dc899f137e148410c401f803e01041d1910a8083007c1d1801f032e082c1e283c7135e17242e680b70082016c0db93d700fe01e417790c304de08cc310407fa57a015c2dc81b103de011c03f8c6e808316440c692bd041610342098e5101b615e408f803b008215d40d890f903de08aa05bc01f032e13fc1ad8380803f007c2969136803f065c05b801f078a43ec1c084ff0b220744084401f8372071c917811f080e065c10585c90782007c27f8381047a07647e9906f1f3a1f3483341d9853e076211ec4ff0b924d2c02d8037052e07661178b0a803f006c00f83290c65071e203801b003e065c05b83cb033a0f1c2e490fb064e0e0427f859109e64e7c31982950532016a0cbcd93080e11141c2837f09f20d6a054c1b704b62cdc05484ad1f9102de05b8d93088a163c2b78577162e0f142e686e10a8102de10581c703b2104c03285690ade15cc2bb8b1728ee442c1e3851709fe06dc272823f032e02dc03c81b1037a08aa0ecc1c70a82138c1bf81d90416071c2a09245245a06dc9eb92bd09c6137402b83a506ba08f41e3823907460c4449a812b049203844cf80471fb2388474d8cd92805092639d873d0cf2028c0e0423d823e10a495e8541018a015c05a924d047e06dc13780b725820ff41c3822b01c21cec33c86e9038242f422f91bd01bd08ae0db899f008e08320ecc541248a016a0e3c1c7070243ec885805a838f0e0487d83c5135e17340d241b18bc624e495593bf05ed037e50380df15ad06362bb886304e105ee4cf8d9080830104a129498816f47ac0e380e880e302dc038816d0192) (ReplayFast.packedGroup 6 0x140c8b680bb115225bc4ba85bb192102ee05a809d01c21cec33c8015000a28640cc81110b2a3a34281916d0046189c05988ac816302ec4544015813a02d400a80b1017b004c2ca8011000a0d6428182b9069102c605880e10e7615ec05988eb12e902ce01181ab0332038439d867904fe032c40640b1804622f200ac5bd013a0b4c31c82ed14fe02d4011809d016200549b48199046602cc2ec830c8167008c5788f6904f902c6070873b0cf216542968ae5017e1db457891bb2455008e03d89f3004628e4070873d0af6015ca4689cc8047008c562828f01c1008e04e85950026008a054c6270332044c00b409d806a02744f582db0b2a176403c409d813a00d44c180b30152004c0588014815302a40b6409d806a01ec04e8595101602d603d89f2816702cc06440b1833202c4087815d115502c64ba810f13150276578809d13c502a60cc819513310276087898e80f7038439e807b0a4e15ec04e407b8152038439d870500f600540cc90e3182502a603d80a9182502b60628e2e815301ec568849f015201ec5b680e10e761ce403d8a6b23fd02a605a807b01c202a439d870521c606646c480ad0e821abc39c80570072127c2db807b0af62fd43e08ad12526303c1fd81a10bda207429b8265016205f2056c1ab006a09b42de8591015a02de4ac8578815b283c0d582d5011e430c03b814c815301ec070873b15f604cc4e4407b9026058405b85c31b92066403d80a9016a514c02b8463129902a605b88130b8637240cc80b50152004c05e853104da0b542de80c3042602b2061c3c9079648fc66d83f6817b14c416a85bd20fa07d44208ddb19b602e203dc81301c21cec38a85c3093e02d405b8dc90332034429880a918f609b416a80130b2a02f406183c900f64a2c0fa90c3081a123c22440c38a620e1c1df927314cd02f605a82d50a620f141c38a6703ca02b605682d1218e104a054c0a91e8e06fa054c0b701c21cec33c80bd0c4e069c34580b5003e015c39c8463018602a4070873b016e1a2c33c80b5003e24ba061c05708c6127c45d40bd816e030c0d380b501c21cec05e8f47019a268c28d81d6819b015c23188ac818702dc0e28f470ea2486205ec2dd00fa053403e82dd0a6203148468199020d02ee8ea88ac816f038439d87050e26066438a8afb0a3602d424f80d10af6146c47081dd00ad02d6070873b0e0a1ca4a2390e28167004c2fb40a98b0602ea04ed25d00ad022e57b8a7d100227ca042ca3b0271017602e85c905b6096411485c705120d3c285830d047e177a02ec34f010a022c02e90fb0152004404e91511041027605982db0b9202744ce814c81670b6c10d8125029102a6009839e81170c042858916810b066451c8085073e017418082410a160a242ef854109ee13c2042c5bd00560fc430881ad027e189c3408745010a143c15680e1119102162e382db0602142c14481a50bbd00ae015852f1ba21b9441d808504361782042cbbb005700ac12c808527ee4e3c17782b4810b111c001402b89a60b6c042808b002208dc2ec82b501524fdc01586c312621cd428280150c96229463788ff139502a604282210f0d022e9c7834f04423652042d4bb01d2021406484d30a0a0ad44d588a4810b0b6c1028d9a803b0074a2540818afe1d2a03fc057137e342a032c26d0b7a02f2029d04d208e114c7b740458cea0dfc008404188864eec9bc403b80e2008e0028206803f189c8ea819901b10066103801384160064222800300260abc00c84450006004c00f819b09421c7473e80a8803f006422280030026007c1579196803f00649e2844503020ebc6a940198026015c022801f004600642bd803b248a01042fc84290b2e1cec39e86790eda031406680d7014650b487790f5160500ee00980230032204c989801f05ee12a402b85b90902165c950873b0a2e030a00cc01900760106296801f081a105441485731b3d00ee00c924518e6004c2fc8057008a007c01188a5007610a402089431682309c69583fb010a19da020c4290032015c022801f0046229401d8939002602dc2358041070e442c1f0837d01e6121c8b6819925461be2020c39519ba05a4477401980ae011400f8023114a00ec91689351272004c55a80190a6236744cf80b300f610a4414403b95e2237c550808b15b9006655a88a5010200ec0ef8019019607fc477403b956a16e455c9327042100b657e82611719008e01185cd0a71008e746918700761104414801f8416004c0cd801f00ca0ad46dd401f808a004c00f8481005a008a00fc01f018a004c0cd804500ae4914296844b25c217e42c982b5030e062c1a785790816099c1f090430082267c63989ad1e7a415c20e80fe8083166439d87430cf21b2406780cd1b82117c1d8402d80261204009819b056a3cf482682f502560d74724802d02e23e6a011c2f301b5007e020807f10820f2c1be8a5f01aa10a40698023018a0114009801f05ba014a03fc0450a6214b40628013108210a400f4041818a004c022807d108210a403f852d003f010400f407f808a035406980230d822104047801304ee01f40a2804508520314009819b016a171c03f85790536112c25883c5245a4af42a0804107c2267c7cf818d075a3d8a03fc07d0026164c922801303360ad403f40db856e1d4c82040b58ba601e415b803502f5)) (q (ReplayFast.packedGroup 6 0x3d406c80a308061c54391818b195906562b493510899062e1f4808a8307060c82e40b9802602e20a1c0f9142a140c07c852f01b215046e28d9481f303e427f8143072e03642a08dc481f3001407380b301ea003c07c8016828703d4002800f002e050c00c4147831603f2007c0c509a603f40ca818b09a60b6c0a38d0d001d065626980fd056a134c062841303160b6c1029466832339c44808e02831b0314746418b802e032c03d4183a0ca114c7b84181800a069c00b417d811611ac04c40bb88be118405d417b86ba0ce202cc35d00b105c61ae834a80230d04008416d86be00420b4c365002105961b1801082c30d9c008415d86d200420adc36d002105561b7801080ab0154008414f865a00420a6c3eb002105261b08010828b0dc400841418866004209fc345002104e621580108267119c900412b905e0042092c6990021048e22f848a8243217c008411f8afe014208dc4650169018e00980110a5a132c8b680630691045602b846300f5044e9c4804c82230cc4008410f9f2a16a47d1410987660042083c8d3002104060098078803f19e4345801e800b0014637402d800a00b207fc00501fd003e002800e81fb0014452400d800a0032028c00500a103ee002845a81eb00146394047800a011a079c005123d03c6002890c81df001446440eb800a2baa073c005146d038e0028c6a81c3001477e40df800a25a206dc005284d03660028f9e81af00149e940d5800a4ca2068c00525c9033e00287e4819b001456e40c9800a2c9205fc00514a902f60028ace8177001460240b5800a27a2059c00513f502c60028a72815300145db40a3800a305204ec005171902660028c3a811700146324085800a2daa03fc005134901ee002894e80f300144e54075800a2982038c005142101b600288de80d300144c0405f800a265a02ec005241d01360028c74807700141de866918dd00d6002804c804700145a84019800a2a1200bc00515f90056036805e80170944588400580ea005c002805700ea008c0908199001600542ca801901c21cec33c81110e7a15ec0f480a2802b01d401181210332005c0058015064a28e40e280e10e861b243a085f10e761c54045808527ca290c8d640238046312400593bd01c21cec33c8075007607146ae819900b9008e624801701c21d0c364873b0e2a008c0058075002a18e401a852f038a00ec0cc920500d2022c0428523043246b2034c9351b3901760348b4b013100d600b802300ea09b4169924d05da0a8499992170556159c0918a94802f008c0058075002a16540388013002e066403c807b006a07142c988330e7619e407a805d25da12bc22589fd0af101ee03a80710026005c03c81990016005403d8325038a1674077803480f701e4987807500e2004c00b819900164a14967807a80f301d40388d570ba217342ca8079004500d641987410be22bc457d803515962c7c0aa8cac80f7056c68e4035a6ba4f92011c595001600d403a85db004601ec03f80bd0a5e005c0cc80e10e7615ec0a081f118f623ea03fc52f0b2a176c070873b0cf21cf42bd8a3900ae005c0cc8da10146044203dc07b0a322ed203dc00b0a32318c07087450d4e00547de8075004601ec0b5932e80f7148c28c8a39182501a600b819903d1008e005803500ea00540b180bd0776038439d857b002e06640f8801703320eec01a94b315c201a404e400b80ea01fc011800b00fe01d42ca803b00261db40388005007e28c4281811a801701fc03a800b00f501a6070873b0cd61d042f88069076a153a04ec01703320014045407f80ea005c0cc8057189201fc04e80350056434c05485230162347c54b40b18a4609f2054cb2703da304a04ec07500ae005c0cc801501c21cec38a80050116027457d933115f1027602b852318920452045c0e10e761c5433c8c1315a2303c3139455159a2db412881e50c722e6203fc0570af64b3c03f80e101161cf492e8a5680ff00d403f913e8117005403a801701c21cf496780570af606f492e847101ce067c5cc407f888201c2021c043030501ee00980711ba202f203ac07b00ea252403f80e10e7619e403d889d045e4b7457b407f80f601d400a807f15ee252444e808b002607146069497293d022e03d89490196004402a843d01c230c439d8743112a19e43168b8704fe042c2de819902ce06ac1cb8bb080ff071403d894918da31649a6810080eb01d403d8c6d011600ac04e80c916924bdc39d86e9002601ec03f8c0c813b01ec0158c5900ae117c63685190379022e03d8af718da01d4045824503522e1a03fc07f186101d62ca805b00ea00d4070873b0d1619e403d8af7003e2e1c65582dd018a09fc0cc84a728a501d6070873d00f615ec0e68c0c8077165403a81aa802b027400a847500760c942bd89f912d622f40b2821c813b27e404e807101c21d042f8803b016a019400880151de227da04ec9f9002a15ec00981c50b3a1cec4e6846501d500ee05a898301c21cec33c80a9134d008e2ca80130075005600a80b50046038439d86790b2a02ec06280b1013a09fc059819900eb14b40098074813b02d400a809d01c21cec33c80bb018a008c05880050e821abc39e857b12de25dc4bf85bb192225d40098191002102ee05a809d000a005401180e10e7619e439e85950af628640cc81111d1a) (ReplayFast.packedGroup 6 0x36c2a74023801202a200ec15f0165006e029809c801f016c004c0570046007400d802b022a013400b85d9001e033c03d80b3013a4e2400480050722028a011c01d0036013400b800f0b7a3744002849f281a02ca00dc019003a1764014801b007600e200dc0290036008c0268017005e06649e88046805f00742ec800f04fe19dc8d3809d04c2049c10b40238046021404480788053006c00e802f0b2200a408a85b9001e005c2bf80d100a100be00b80d1022a16e400e800f005d00e600e85d929720fcc24b4023802e0074007852b08c2008c2dc802f95da017a011c4610a5616e400e801b0b2200a4007811f002d007604c801d00ae05f4017808b0046117c0a684c501f900760098057003a017402680bb02fa038400b857f0e96028c88a838d2576026200ec077005e005c00e80fc805f006c2c88029007200bc29780170a5a0134003807d009211945788b83100202c2017c0390b92006c03180130a6206dc0c9802f04de21bc08a406381e202cc00b800501c250a2024c11b00f100e60248039030202ca01cc0490072039c0318079016a11940344063809200140318af102262e0a031c017009200e4073806301e219ea031c0490072039c00280e10c8e0212024c01b1aae48ac0cc80390036355c07783f101fa11242f98e6700ae015405d805d00d100e60098065002611242f9805702fa051c84181651cd900be0268005008e490a00ec099011601ec3148022803700bc00d807302860074019c01307e900be2a080730036050c00e801301b2015c0be90af0316028a00ec52f0a06255c031807e803703642a08075003a006c0098d6f1d19006e00980330026006c041401d803a01d40098039005e0de41bd8c8d245e00ca01cc07500e6130401c8187294a0cfa01cd13500ea004c019c057009a0e840be90a5071a028a017c01901ea01cc02684a5003a01d400980eb057a00bc28887170e2a1b6439184d90066152402680f500ea004c0758203013e350c7ed83b7131100ce026801301d6144438d86711d3a34fc75681d5016500be25a81e503ce00bc74e8eb91d7e00e4024831302f61ab435b8179014a3b0c1ed8171084203a4741402f896a08047ed8fe300660124189817b0d5a1adc0bc80a5005e3fb431b8ff0805f004c22093f901d23fa47f88f1f08420b1a00ec075002603ac03980f5009a03542a080d9094a370c01794a3098e3fcc22085730896104c08a808719fa00741008ec4805f01342528013226a030c81d891b04660e7401780bd020202fc03e93a50c720322061c013073a027c9c9802e813f004c080824b017d01d60398503013e150406c8ff300ea4a34263407581ea140c059909d027e03340d18074813f03d4281913506ae02cc061813f013e0332061c0c31cc1027e89a835700e6140c03180b3013e003c0cc8019049609fc33e865d03c6030e02a80fc813f140c03fc3f101de03cc8494063825a22d4031844880e713fc07c80f5000a127403f8017016601cc0c085210e161a04313809d013e030a03fc005093a011c0db80e3002e350425d89d90e1604543408077005a09e2034c0690cf601fa0c3c44105f1001e00c80b3000e0272093c1270581052e006805a81130134400801680c30224030414782fa4252098d3631959048e0918056806f134c27c83f70bae000c2d484f90262089c01b90dd086904c61a7856f0b521032086cf8d030e52da032c61707ee0f12006c065001a03fe06a8005021a1b3c026849f002e01cc0594065802e013428c80d5001a01ec05481150afe327407f86b504da019407a8acd03ca513416f870f024b059c07e40ff801a005c08a80d5028e03fa086c115068d03fe993802280bf4c9c02f40fb9ef242b422990a0812f3acc7b881311ddd01f605f8079017a20040424061802e018403e81a30165018603e85250b7a0184a52807680c3015c030809701af118405140619b42176c009806101ae03ec15c812481f7014c22584c905ae16f466d928b0f0a06249bc40d781fa0b5c2de82b7150e2acc092406180a636842ed8013089613242bb826d0826103415b80610249025e02b85b900fa0b5c00b80a90afe32642e2802304da09343538671012d014e02980768187008c05580b280a7014c044800d0a65025e38f90b880a716f4a52805281131734006803a80fb003400c4077801a0c92029c00d00b5007606b8d06801b0134006805701320fec01a8005021a16f42be82d70bea028c298807d0026030a006c035000a15f416b8057003a0b3c35882cd03ca0974026849f2906052c38b85b9001a03fc36f401d81f600d400280771902520c00e80970042022402981110145014e07d802b05ae520c02b86ef05260e7c029401d81a600720a5c1eb014501de2bb82d705a207d40a58077218503ee02b80fb01e2022c02680a3071a00d400280170b72028c2938081222a42f404c40fb8116015ca41810d0026053404c85f3191100d602685b700ae28e401a80a308c2005c2bf86550d8a03ec08690cb01ff0fec04c40fb806a015c51c804d01f6028c23085b7002e15fc2e286a7015202cc8ee82df24ba443c35893df2532008a07dc0570056013451c80fb26a20fc4077817d01460e341cf909e81f70654014802b0a5e0b5c07a80d90a8204ec15a800120e203fc23580fa832b00ac0268a39032a))) (q (q (ReplayFast.packedGroup 6 0x11ac0084041881a138c2748570801748bc1ad40038006002a002c0410009025e0018162812b000c53a4091946a0012047c00322ed022ea0a80048113442400240878006241a042c0030fe1020e9c1800481031894002407fa1ee001203ed0e9000901ee2d9800480f316ac00240778b4a001203ac5d5000901ce2cf800480e3163c002406f8b1a0012036c445000901a60018b9880cf000c5aa406580062162031c4f900090186001825a80bf13ec002405d8b52001202dc5b1000901662d7800480ab000c5d8405380062eca028c0031759013e2d38004809b1e8c1ad404ba1c22942024c003055d00fe2508004807b000c5d04025804a34340258f3920ca013c831841b110100960028051009620dc406804d009207ec16a906709f6014c0d38fcf220206ec012803d007e39147598097012201bc8fb805880a7012c44e404d80a2014c02682230009014e001804b19c240f2028c04f20c639140aa90488093012c024404f800a110c026c05700960074832404b9f2e012ca4882270c2e34340c18056809700147228f97020611148314049800612b4a204023806a00441f88003029a009c6dc8db72152015c235845f1742008c5fa4039800a043c01c8a20808f000c0b181fc804f015c406800313ae009c4f5846b08be011c4dd842f02c61222023c9f90a3229fc4eb89830afe009c4f58047139a151c3628d4500ad011e00189d7130615fc01389eb1376004c05c8139029a361445e402b800606dc117816304b63f1a013cc49000a009c57989f7009227cc01589cd0a4e27e42be804b008d009e02489f30056009a024c0050942001401589cd0baa00ec02789f7030a275c2c3813f0091012e0158630809327e49ad84a5026100ee22180048057001422180050baa00ec02789f7002620342a0935b13ee275c1ac8141005500ee4c189f300762032023d35b026d00ee0098009002214840a68003137605bc4eb80318afe048a013c9cd022218c493c89f88023000c5d68af10022316444b89eb00aa0fb2008c0050022112c013880914720cf49c284af001e2a6c04786110449009e0018005112e00d401389eb04b601540ab402780062eb412889ea8023000c4a280111759008e29191b8803f1a8c33e813d1f7a069c09a827e8023000c0118907006a00ec0658011003e27aa008c035029a119c065848d013645e465186f90df61bdc0ac863b0cf218ac0998d2b276e09fc13d826323aa05fc9fe810b020a025401382eb0406157c2b086970d2a199c8b5864d02ea459c303817701ca06bc0a78011063a04741c480308077225c233814d091a1c043538fbd101900d601a88810272225a01ac14103f230a2011c005106e00dc0b38adf006a2be401d8141027e008a01dc005106e00dc00984a115a22bdc2348983212e054201ac00515be00dc41b8035088a004c2508af315a2128c57b8af107d215f42178d2e806b00d45688523006a0ac441b803702ce3c3c025403595be20dc0a0803702ce00d400288370886005c4c1403595be00d401b403980aa1fb201bc003156100d6578846702d604e40a6848d0e021a9c7de898280472904011402b827e4262011c10f1f49007e02a925f1f79000e0028023006e000c2d484450056007a017c0af0071008e0028023000611140158435005100b6016805680570014001844509a60fda014c02900764202014c02b1cb205b47304023800a000c22282db005216840118d6102e6134c21485d7005e011c01a803b02da056c08b403ba12605947354035800a00bc00182db004635840b984d3006a3eac7ac8e6b01ee015c01cc01d215900d600284d30bae000c22280231ac200a42d082db005e00d4a0e861702e6011c18d815b105a399445c83a7081600e401d832300ae00b49f180c1050e2c82023ce5911d242040b0907b006a5074416403b804209cc05b8356807300142eb885c806b0c6c563402f800a000c222802309a6175c097831b000a175c86e8003088a134c1f882db0786072a016c1911aa2056c07d402b82b6058483d4029800a175c40a4023800a0b6c001844509a6175c2d48037069e008c08c83f08047001400184450b5200dc00fc359044d007656d8896803738fc7e681db203900667198155203d005e00980551c1d003e00284a107e1003684890a902ba39a2004c51d0009001e88e800581fa001c00b8009001a0274002807b0152036c8ec4005800e001401a8a390146027406e8005000e148c00b8ac91011001e011805701a2001c00c80d7001e005c2bf85b901b21c9a007c017000e006404c85b90afe193c2f88005001e05f405190c107c206148d88d56801f16e40409115009a342c0514007800e16e40048005002614b40308115001e01c464e85f101be096c2a783e10255003e003800f0be2001400d819927a203d4a2d804c801f1a8c03081150b72193c2bf806d024a321a003c007001e027200dc24d000a107c2f8820f2182019c1f0819c801f045423080050032005c0518d110332189c33e841f049a08240264007800e005a002c0ff00ae014c00d800f003a022c016801701c20014051852708c20634875401d80a60384002800f014602642be801d01fa10bc660401d804605bc07e401b8012052c00b800f000a028c04e81110039003e07f8017001e006c0048005003e1c8c6ed83e10a42) (ReplayFast.packedGroup 5 0x124000400b8002011402e8028800b0004022805d0701000e01e8095010a2492000c00100da005401d800180320014001809b0472000403f82350036002c9b6401b98be30dc21788a080030064002809b004e017c000801b15f2014c6348c5f0a42085410f84791b1d006e00280010032000c1238027003e006c578801301420fa4568401f8002001402f8c59002602841f48c0c8037069c2908cd30e161a6c38286a70cbe1c8c0f1854f0a9201a429d8093003e3ef48ee847f0206054c0214001800a017c001809b004e01d40488059046a15a4000801b03862a5c5a481a7015a503a00cc00520d6017c04d80270056024400c801b98d22d34638935515f100660018005013608d411c906d01525172002c0030032005403a807f00b2159c04e802507e60184280929f00090066037805900ea005600883f7029a0092001c00300de01f4031805900ea0232001c0270006014c00a82510032409200ac01500062be4029802700be31a412885211ae6087c10a83e10106317a00ac00300a62be4013807f18be02341288d73042a00fc6344003800601ec02d85cd0ace130c001805b00e201ec2e785cd004e011c09d8c548007005401380030a82027a00ac01500be009c001804d1579005605280038482090c05381d30042000c81480150a020d540519020802b407481281d3031e008411d805f008e51341ad80ed1372023a001c241014e074c0c7823b004e025c001944d0156017c076918d0482090c01389370566006c4b98015011e00dc20b81e0815712bc28040a7847601c40488059011a173c2e6805f021a011a034c05107d2004c03440a5804e00040e1808d01222cd4001813f2606408204fc001013e029a050c3f50049027e05084d51b45011e0db822f008d026e031807c811b02340158359013d023603e802b011a138c1fb8025013605142a2408d813e00ae015807d00c60232015d069005602340528033004902961f080a500be0e12052c0271b1a317c23b8af9285231a2046c09d07ee0092015c541014a4154a2e906d20d6009c051802b0a2e17342e88059002a15ac03882412822023481f80ab006d00ae0158027047641b405780590ad601c4120918d207e513400a8fd1034e00da051c05f027e028a057c5cf047600ac11a810c814b41b483580a500e201642e685cf06b20d6c054805f0f4647b401540a5a0da41ac05280a986b20d6c02f87a318c24d6a052c1d300420d6a051c5371871027e04f8e4302aa411204fc14902ba390204ec09d1c8e056c825409d818e0514720409b804a0514719403799e200da006c00d0136397c0b48e6c813705140b090948133)) (q (ReplayFast.packedGroup 4 0x11bc033401d8002145c0254017a3aa443c130857f0b7201ac92e89c317da30042b18bfe8023003c062800d002600fc4288837146633bc02b845f0da1003e006806d08290016006806d082a003c9ea800d000202041ad8004801f00cc00640038212000c04c909b210e0594738400d801a005403880110052000424a800e80230224008400f80220036006802900ae003c00e80171f5d007623a8099003a00f45ba8adf222224ba00bc475010d003e007847507ed003e0068029001e005c06981290059005e00b8e5506a5005e00680290035003e00680290c2e006a006c47507ee11d401a801500ae009c000807100f2003c0208475003e003401e801d02de005c011400f88ea4c0c00f800d007a00740b7803880030094007922f0026000403a80350241003e01b8031001e000403a8025004600ec028842f00ae11ac858403b800201d4012803b15a22bc421783e907ea42aa01dc0270a420004012821f07c20e1201bc00f0a4201d441b880d0726087c0324031801e00f42908075004e30a45fa8adf07d2087a007c00f1862227403a8c0d18b2015457b918907d205bc018400f800201d4012803f001e041a000c077000100ae0398000805301740004025809e0002010c0710029007e04580990019006e1c0800a80332dc4a14899a802b) (q (ReplayFast.packedGroup 3 0x1400585bd016d0026004800f06b2001c00d800f000a00040978057000e000a007c00700da00040108078801b104c005c001000e15a403c806d0112015c00584350005002e02b80070ad202240008079081601b400282d7283a04bca35802f117220b2003c00b005201140038013000212541fa400b805210342038007000202041ad4007800e0054002826d0b7a00ac191400780160fdc0148006800b0014006806d000d0016006806d081a0044002800f018a00340098001010200fc1fc856f00ae16e400e801715e24b1c57b8af10afa2b7c4998ad0802f006400b8b828033117c677857f0b720064235842f2676) (ReplayFast.packedGroup 1 0x340028001000e0024037808127aa02241a9800300ad0016002800b04da0052005c00900de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31069 : (runProg 6 (evenMask 217) (s31069,get4 s31069 0) p31069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4755 u76 76) u84 84),(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨Z1082,(R Z5195 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2100 57),Z5733,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,(R (R Z6764 u68 68) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R (R Z7810 u52 52) u98 98),(R (R Z295 u69 69) u72 72)⟩,⟨Z1341,(R Z5308 u117 117),Z1341,Z1341⟩,⟨Z2467,(R Z5960 u68 68),Z2467,Z2467⟩,⟨Z3570,(R Z6914 u111 111),Z3570,Z3570⟩⟩,⟨⟨Z561,(R Z4982 u107 107),Z561,Z561⟩,⟨Z1637,Z5420,Z1637,Z1637⟩,⟨(R (R Z2715 u84 84) u120 120),Z6244,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3764,(R Z7188 u80 80),Z3764,Z3764⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5086 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5566,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u57 Z3020 57),Z6516,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4135 u84 84),(R Z7405 u80 80),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z7690 u28 28),(R u65 Z33 65)⟩,⟨Z1118,(R Z5218 u117 117),Z1118,Z1118⟩,⟨Z2207,(R Z5796 u107 107),Z2207,Z2207⟩,⟨Z3422,(R (R Z6803 u68 68) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z7835 u52 52),(R u7 Z343 7)⟩,⟨Z1388,(R Z5338 u90 90),Z1388,Z1388⟩,⟨(R u57 Z2515 57),(R Z6016 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,(R Z6968 u111 111),Z3616,Z3616⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5011 u63 63) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),Z5457,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6308 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3826,Z7216,Z3826,Z3826⟩⟩,⟨⟨Z873,(R Z5110 u84 84),Z873,Z873⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z3107,(R Z6612 u98 98),Z3107,Z3107⟩,⟨(R Z4267 u90 90),(R (R (R Z7466 u52 52) u80 80) u98 98),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4806 u76 76),(R (R Z7738 u28 28) u111 111),(R (R Z87 u68 68) u98 98)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5247,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u106 Z2279 106),(R Z5821 u109 109),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3458,(R (R (R Z6840 u28 28) u68 68) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z430 65),Z4922,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2599,Z6100,Z2599,Z2599⟩,⟨Z3651,(R Z7024 u111 111),Z3651,Z3651⟩⟩,⟨⟨(R Z678 u30 30),(R Z5038 u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1767,Z5492,Z1767,Z1767⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6395 u52 52),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3862,(R Z7256 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z917,(R (R Z5140 u84 84) u109 109),Z917,Z917⟩,⟨Z1960,Z5658,Z1960,Z1960⟩,⟨(R u62 Z3182 62),(R Z6708 u111 111),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R (R Z4549 u63 63) u127 127),(R Z7512 u28 28),(R (R Z4549 u63 63) u127 127),(R (R Z4549 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4843 u76 76),(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5283 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2356 62),(R Z5848 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,(R (R Z6867 u52 52) u68 68),Z3517,Z3517⟩⟩,⟨⟨Z514,(R (R (R Z4951 u63 63) u90 90) u127 127),Z514,Z514⟩,⟨Z1554,(R (R Z5390 u90 90) u109 109),Z1554,Z1554⟩,⟨Z2643,(R Z6176 u80 80),Z2643,Z2643⟩,⟨Z3722,Z7082,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z725 7),(R Z5066 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z5527,Z1820,Z1820⟩,⟨(R u57 Z2947 57),(R Z6456 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3979 u76 76) u84 84),(R (R Z7290 u52 52) u111 111),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2030,(R (R Z5697 u63 63) u127 127),Z2030,Z2030⟩,⟨Z3319,(R Z6735 u68 68),Z3319,Z3319⟩,⟨(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z7549 u111 111),(R (R (R Z4717 u63 63) u117 117) u127 127),(R (R (R Z4717 u63 63) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R Z7595 u28 28) u52 52),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),(R (R Z5200 u90 90) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5739 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3375,(R (R Z6782 u68 68) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z7817 u52 52) u98 98),(R u7 Z302 7)⟩,⟨Z1359,(R Z5316 u90 90),Z1359,Z1359⟩,⟨(R Z2477 u64 64),(R (R Z5972 u68 68) u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,(R Z6929 u111 111),Z3589,Z3589⟩⟩,⟨⟨(R Z571 u28 28),Z4991,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1654,Z5431,Z1654,Z1654⟩,⟨Z2731,Z6260,Z2731,Z2731⟩,⟨Z3780,(R Z7195 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z843 65),(R Z5090 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R (R Z5580 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u57 Z3033 57),(R Z6536 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4167 u84 84),(R Z7412 u80 80),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4788 u76 76) u90 90),(R Z7696 u28 28),(R u1 Z37 1)⟩,⟨Z1124,Z5228,Z1124,Z1124⟩,⟨Z2242,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2242,Z2242⟩,⟨Z3433,(R Z6811 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4905 u84 84) u90 90),(R Z7843 u111 111),(R u1 Z392 1)⟩,⟨Z1392,(R (R Z5343 u90 90) u107 107),Z1392,Z1392⟩,⟨(R u57 Z2524 57),Z6032,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,Z6988,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5024 u107 107),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R Z1706 u98 98),(R (R Z5473 u107 107) u109 109),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u62 Z2790 62),(R Z6324 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,Z7234,Z3830,Z3830⟩⟩,⟨⟨Z882,(R Z5115 u84 84),Z882,Z882⟩,⟨Z1926,Z5632,Z1926,Z1926⟩,⟨Z3117,Z6636,Z3117,Z3117⟩,⟨(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7476 u80 80) u111 111),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4812 u63 63) u76 76) u127 127),(R (R Z7743 u28 28) u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R Z5254 u117 117),Z1193,Z1193⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5828 u109 109) u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3472,(R (R (R Z6845 u28 28) u68 68) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z446,(R Z4929 u109 109),Z446,Z446⟩,⟨Z1487,(R Z5367 u90 90),Z1487,Z1487⟩,⟨(R (R Z2611 u98 98) u122 122),Z6116,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3663,(R Z7043 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5046 u63 63) u127 127),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1782,(R (R Z5498 u63 63) u127 127),Z1782,Z1782⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6408,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨Z3868,(R Z7268 u98 98),Z3868,Z3868⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5144 u84 84) u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z5672 u107 107) u109 109),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u126 Z3197 126),(R Z6715 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4595 u107 107),(R Z7519 u111 111),(R Z4595 u107 107),(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4851 u76 76) u109 109),(R (R Z7763 u28 28) u111 111),Z262⟩,⟨(R u57 Z1250 57),(R (R Z5288 u109 109) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2368 62),(R (R Z5856 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3527,(R (R Z6875 u68 68) u111 111),Z3527,Z3527⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z4958 u109 109),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R (R Z1578 u23 23) u63 63),(R Z5397 u90 90),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2649,Z6192,Z2649,Z2649⟩,⟨Z3735,(R Z7097 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z771,(R Z5071 u84 84),Z771,Z771⟩,⟨Z1827,(R Z5538 u117 117),Z1827,Z1827⟩,⟨(R u121 Z2956 121),Z6472,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4019 u76 76) u109 109),(R Z7298 u80 80),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨Z1032,(R Z5176 u84 84),Z1032,Z1032⟩,⟨(R u56 Z2044 56),(R (R Z5707 u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3323,(R Z6744 u68 68),Z3323,Z3323⟩,⟨(R (R Z4733 u76 76) u84 84),Z7560,(R (R Z4733 u76 76) u84 84),(R (R Z4733 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4771 u76 76),Z7614,(R u1 Z16 1)⟩,⟨Z1103,(R Z5206 u90 90),Z1103,Z1103⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z5748 u117 117),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3382,(R (R (R Z6791 u52 52) u68 68) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R Z4884 u76 76),(R Z7824 u111 111),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5322 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5988 u68 68),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3595,(R Z6939 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z609,Z4997,Z609,Z609⟩,⟨Z1659,(R (R Z5442 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2741,Z6276,Z2741,Z2741⟩,⟨Z3789,Z7202,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z853 65),(R Z5096 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z5594 u117 117),Z1888,Z1888⟩,⟨(R u121 Z3059 121),(R (R Z6560 u28 28) u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4191 u90 90),(R (R Z7434 u28 28) u80 80),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4793 u76 76) u90 90),Z7713,(R u1 Z41 1)⟩,⟨Z1128,(R (R Z5234 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2250,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2250,Z2250⟩,⟨Z3443,(R (R Z6826 u68 68) u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z404 1),(R Z4910 u84 84),(R (R Z7849 u52 52) u111 111),(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),Z6048,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z6994 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z657,(R Z5029 u109 109),Z657,Z657⟩,⟨Z1724,(R (R Z5477 u107 107) u117 117),Z1724,Z1724⟩,⟨(R u126 Z2818 126),(R Z6336 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3837,Z7244,Z3837,Z3837⟩⟩,⟨⟨Z897,(R Z5120 u84 84),Z897,Z897⟩,⟨Z1936,(R (R Z5642 u63 63) u127 127),Z1936,Z1936⟩,⟨(R Z3121 u122 122),(R Z6664 u111 111),(R Z3121 u122 122),(R Z3121 u122 122)⟩,⟨(R Z4355 u117 117),Z7489,(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4825 u63 63) u76 76) u127 127),(R (R Z7747 u28 28) u98 98),Z159⟩,⟨(R u56 Z1200 56),Z5262,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2308,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2308,Z2308⟩,⟨Z3500,(R (R Z6856 u68 68) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R Z465 u42 42),(R Z4937 u90 90),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1498,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1498,Z1498⟩,⟨Z2629,(R Z6132 u28 28),Z2629,Z2629⟩,⟨Z3677,Z7054,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5057 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1794,(R (R Z5508 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u57 Z2938 57),Z6424,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3876,Z7274,Z3876,Z3876⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5158 u84 84) u107 107),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1986 7),(R Z5682 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),(R Z6720 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4627 u109 109),(R Z7527 u28 28),(R Z4627 u109 109),(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4855 u76 76) u117 117),(R (R Z7767 u28 28) u111 111),Z269⟩,⟨(R u121 Z1277 121),(R Z5294 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2425 u63 63),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3534,(R (R (R Z6881 u52 52) u68 68) u111 111),Z3534,Z3534⟩⟩,⟨⟨Z547,(R (R Z4965 u63 63) u127 127),Z547,Z547⟩,⟨(R u87 Z1590 87),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2663,Z6212,Z2663,Z2663⟩,⟨Z3741,(R Z7133 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z779,(R (R Z5075 u84 84) u90 90),Z779,Z779⟩,⟨Z1836,(R Z5553 u107 107),Z1836,Z1836⟩,⟨(R u121 Z2960 121),Z6492,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4063,(R Z7357 u28 28),Z4063,Z4063⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5181 u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5720 u107 107),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3335,(R Z6751 u68 68),Z3335,Z3335⟩,⟨(R (R Z4742 u76 76) u107 107),(R Z7565 u111 111),(R (R Z4742 u76 76) u107 107),(R (R Z4742 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4777 u76 76),Z7639,(R u65 Z22 65)⟩,⟨Z1112,Z5211,Z1112,Z1112⟩,⟨Z2194,(R (R Z5790 u107 107) u109 109),Z2194,Z2194⟩,⟨Z3388,(R (R Z6798 u68 68) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),(R Z4889 u76 76),Z7829,(R u7 Z339 7)⟩,⟨Z1372,(R Z5328 u90 90),Z1372,Z1372⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z6000 u68 68) u98 98),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3610,Z6955,Z3610,Z3610⟩⟩,⟨⟨Z621,(R Z5004 u109 109),Z621,Z621⟩,⟨(R u1 Z1672 1),Z5447,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6292,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3806,Z7211,Z3806,Z3806⟩⟩,⟨⟨Z864,(R (R (R Z5101 u63 63) u84 84) u127 127),Z864,Z864⟩,⟨Z1897,(R (R Z5607 u63 63) u127 127),Z1897,Z1897⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6580,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R Z4239 u117 117),(R (R Z7449 u28 28) u80 80),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4801 u76 76),(R Z7727 u111 111),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5241,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2260,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2260,Z2260⟩,⟨Z3451,(R Z6834 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z422 65),(R Z4915 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5356 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2581 u52 52),Z6068,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3644,(R Z7015 u98 98),Z3644,Z3644⟩⟩,⟨⟨Z670,(R Z5034 u109 109),Z670,Z670⟩,⟨(R Z1736 u42 42),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2828 56),Z6352,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3858,(R Z7252 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z913 u84 84),(R Z5125 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1945,(R Z5654 u107 107),Z1945,Z1945⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6675,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4419 u63 63) u127 127),(R Z7498 u111 111),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4837 u63 63) u76 76) u127 127),(R (R Z7752 u28 28) u52 52),Z163⟩,⟨(R u87 Z1210 87),(R Z5278 u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2318,(R (R Z5842 u63 63) u127 127),Z2318,Z2318⟩,⟨Z3509,(R (R (R Z6861 u52 52) u68 68) u98 98),Z3509,Z3509⟩⟩,⟨⟨Z497,(R (R Z4944 u90 90) u109 109),Z497,Z497⟩,⟨(R u126 Z1541 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2635 u52 52),(R Z6160 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3703,(R (R Z7072 u28 28) u80 80),Z3703,Z3703⟩⟩,⟨⟨(R u7 Z719 7),(R Z5061 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5517 u117 117),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2943 57),(R Z6440 u111 111),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3881,(R Z7285 u52 52),Z3881,Z3881⟩⟩,⟨⟨Z976,(R (R Z5165 u84 84) u109 109),Z976,Z976⟩,⟨(R u7 Z1993 7),Z5688,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3306 126),(R Z6731 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R (R Z4671 u63 63) u127 127),(R (R Z7543 u98 98) u111 111),(R (R Z4671 u63 63) u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4870 u76 76) u107 107),(R (R Z7800 u98 98) u111 111),Z291⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5299 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2459,Z5906,Z2459,Z2459⟩,⟨Z3564,Z6903,Z3564,Z3564⟩⟩,⟨⟨Z553,(R Z4971 u109 109),Z553,Z553⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2700,(R Z6228 u52 52),Z2700,Z2700⟩,⟨Z3759,(R (R Z7170 u52 52) u111 111),Z3759,Z3759⟩⟩,⟨⟨Z811,(R (R (R Z5080 u84 84) u90 90) u109 109),Z811,Z811⟩,⟨Z1850,(R Z5560 u109 109),Z1850,Z1850⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6504 u98 98),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4107 u117 117),(R Z7390 u52 52),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2083,(R Z5727 u109 109),Z2083,Z2083⟩,⟨Z3351,(R Z6757 u68 68),Z3351,Z3351⟩,⟨(R (R (R Z4750 u63 63) u76 76) u127 127),Z7584,(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7592 u28 28),(R u1 Z5 1)⟩,⟨Z1088,(R Z5196 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2102 57),(R Z5734 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,(R (R Z6777 u52 52) u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4876 u76 76) u109 109),(R (R Z7812 u98 98) u111 111),(R (R Z296 u69 69) u72 72)⟩,⟨Z1352,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1352,Z1352⟩,⟨Z2469,(R Z5963 u68 68),Z2469,Z2469⟩,⟨Z3572,Z6916,Z3572,Z3572⟩⟩,⟨⟨Z564,(R Z4983 u109 109),Z564,Z564⟩,⟨Z1639,(R Z5422 u107 107),Z1639,Z1639⟩,⟨(R (R Z2717 u84 84) u120 120),Z6248,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3775,(R Z7189 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5571 u63 63) u127 127),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u57 Z3021 57),(R Z6524 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4139 u84 84),(R Z7407 u80 80),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4785 u76 76) u90 90),(R Z7692 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1119,Z5220,Z1119,Z1119⟩,⟨Z2210,(R Z5797 u107 107),Z2210,Z2210⟩,⟨Z3425,(R (R Z6804 u52 52) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z7837 u111 111),(R u7 Z344 7)⟩,⟨Z1389,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1389,Z1389⟩,⟨(R u57 Z2516 57),(R (R Z6020 u68 68) u111 111),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3617,(R Z6972 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5021 u107 107) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1701 65),(R Z5460 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6312 u28 28) u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3827,(R Z7217 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z875,(R (R Z5111 u84 84) u117 117),Z875,Z875⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5625 u109 109),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨Z3114,(R (R Z6620 u98 98) u111 111),Z3114,Z3114⟩,⟨(R (R Z4277 u90 90) u107 107),(R Z7470 u80 80),(R (R Z4277 u90 90) u107 107),(R (R Z4277 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4807 u76 76),(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5249 u107 107),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u106 Z2280 106),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3469,(R (R Z6841 u28 28) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z431 65),Z4925,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R (R Z5364 u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2607 u98 98) u122 122),Z6104,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3656,(R Z7035 u111 111),Z3656,Z3656⟩⟩,⟨⟨Z683,Z5040,Z683,Z683⟩,⟨Z1770,(R (R Z5493 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u56 Z2882 56),Z6397,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3863,Z7261,Z3863,Z3863⟩⟩,⟨⟨Z926,(R Z5141 u84 84),Z926,Z926⟩,⟨Z1966,(R Z5659 u117 117),Z1966,Z1966⟩,⟨(R u62 Z3191 62),(R Z6709 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R (R Z4551 u63 63) u127 127),Z7515,(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4847 u76 76),(R Z7759 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2358 62),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3519,(R Z6870 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z515,Z4953,Z515,Z515⟩,⟨Z1559,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1559,Z1559⟩,⟨Z2645,Z6180,Z2645,Z2645⟩,⟨Z3724,Z7084,Z3724,Z3724⟩⟩,⟨⟨Z759,(R Z5067 u84 84),Z759,Z759⟩,⟨Z1822,(R (R Z5531 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u57 Z2948 57),Z6460,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3995 u76 76),(R Z7291 u111 111),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5172 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u56 Z2036 56),(R Z5698 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3320,(R Z6737 u68 68),Z3320,Z3320⟩,⟨(R (R (R Z4719 u63 63) u117 117) u127 127),Z7551,(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4766 u76 76) u84 84),(R Z7605 u98 98),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),(R Z5201 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 Z2166 106),Z5741,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3376,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4881 u76 76) u109 109),Z7818,(R u7 Z304 7)⟩,⟨Z1360,(R (R Z5318 u90 90) u107 107),Z1360,Z1360⟩,⟨(R Z2478 u64 64),(R Z5976 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3591,(R Z6932 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R Z572 u28 28),(R Z4993 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1655 u80 80),Z5432,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2732,(R Z6264 u98 98),Z2732,Z2732⟩,⟨Z3783,(R Z7197 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z845 65),(R Z5091 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1874,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1874,Z1874⟩,⟨(R u57 Z3034 57),(R Z6551 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4175 u84 84) u117 117),(R (R Z7413 u28 28) u80 80),(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7705 u98 98),(R u1 Z38 1)⟩,⟨Z1125,Z5229,Z1125,Z1125⟩,⟨Z2247,(R Z5802 u107 107),Z2247,Z2247⟩,⟨Z3434,(R Z6814 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z395 1),(R Z4906 u84 84),(R Z7844 u52 52),(R u1 Z395 1)⟩,⟨Z1393,(R Z5345 u90 90),Z1393,Z1393⟩,⟨(R u121 Z2535 121),Z6036,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3621,(R Z6989 u111 111),Z3621,Z3621⟩⟩,⟨⟨Z652,(R (R Z5025 u107 107) u117 117),Z652,Z652⟩,⟨Z1713,(R Z5474 u107 107),Z1713,Z1713⟩,⟨(R u62 Z2792 62),(R Z6328 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3832,Z7237,Z3832,Z3832⟩⟩,⟨⟨Z884,(R Z5116 u84 84),Z884,Z884⟩,⟨Z1929,(R Z5634 u117 117),Z1929,Z1929⟩,⟨(R Z3118 u122 122),(R Z6644 u111 111),(R Z3118 u122 122),(R Z3118 u122 122)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7481 u52 52) u80 80),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z155,(R Z4815 u76 76),(R (R Z7744 u28 28) u98 98),Z155⟩,⟨(R u56 Z1195 56),(R (R Z5257 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2297,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2297,Z2297⟩,⟨Z3489,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3489,Z3489⟩⟩,⟨⟨Z452,Z4930,Z452,Z452⟩,⟨Z1495,(R Z5368 u90 90),Z1495,Z1495⟩,⟨(R (R Z2612 u98 98) u122 122),Z6120,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3665,Z7048,Z3665,Z3665⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5050 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6412 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨Z3873,(R (R Z7269 u98 98) u111 111),Z3873,Z3873⟩⟩,⟨⟨(R Z942 u23 23),(R Z5146 u84 84),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5673 u107 107),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u126 Z3199 126),(R (R Z6716 u68 68) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4603 u107 107),(R Z7520 u52 52),(R Z4603 u107 107),(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨Z265,(R Z4852 u76 76),(R (R Z7764 u28 28) u52 52),Z265⟩,⟨(R u57 Z1251 57),(R Z5290 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2402,(R Z5858 u117 117),Z2402,Z2402⟩,⟨Z3528,(R (R Z6876 u52 52) u68 68),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4959,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z5398 u90 90),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2658,(R Z6196 u28 28),Z2658,Z2658⟩,⟨Z3737,(R (R Z7129 u28 28) u98 98),Z3737,Z3737⟩⟩,⟨⟨Z774,(R (R (R Z5072 u63 63) u84 84) u127 127),Z774,Z774⟩,⟨Z1829,Z5540,Z1829,Z1829⟩,⟨(R u121 Z2957 121),Z6476,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4025 u76 76),(R Z7322 u28 28),(R Z4025 u76 76),(R Z4025 u76 76)⟩⟩,⟨⟨Z1041,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1041,Z1041⟩,⟨(R u56 Z2047 56),(R (R Z5717 u107 107) u109 109),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3326,(R (R Z6746 u52 52) u68 68),Z3326,Z3326⟩,⟨(R (R Z4735 u76 76) u90 90),(R Z7561 u111 111),(R (R Z4735 u76 76) u90 90),(R (R Z4735 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4772 u76 76),Z7623,(R u1 Z17 1)⟩,⟨Z1105,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3384,(R Z6794 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4885 u76 76) u117 117),(R Z7825 u52 52),(R u7 Z336 7)⟩,⟨Z1368,(R (R Z5323 u90 90) u117 117),Z1368,Z1368⟩,⟨(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R Z5991 u28 28) u68 68),(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R (R Z2502 u80 80) u110 110) u111 111)⟩,⟨Z3596,(R Z6942 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z615,(R Z4998 u117 117),Z615,Z615⟩,⟨(R u1 Z1663 1),Z5443,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2743,Z6280,Z2743,Z2743⟩,⟨Z3801,Z7203,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z854 65),(R Z5097 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R (R Z5597 u63 63) u127 127),Z1893,Z1893⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6568 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4195,(R (R (R Z7445 u28 28) u80 80) u98 98),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7715 u111 111),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5235,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2251,(R (R Z5807 u107 107) u117 117),Z2251,Z2251⟩,⟨Z3445,(R (R Z6829 u28 28) u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4912 u84 84) u107 107),(R Z7850 u111 111),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5352 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2548 121),Z6052,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3639,(R Z6996 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z663,(R Z5030 u109 109),Z663,Z663⟩,⟨Z1725,(R Z5479 u107 107),Z1725,Z1725⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6340 u80 80) u111 111),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3840,(R Z7245 u111 111),Z3840,Z3840⟩⟩,⟨⟨Z909,(R Z5121 u84 84),Z909,Z909⟩,⟨Z1937,(R (R Z5646 u63 63) u127 127),Z1937,Z1937⟩,⟨(R Z3123 u122 122),(R Z6668 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩,⟨Z4371,(R Z7491 u28 28),Z4371,Z4371⟩⟩⟩,⟨⟨⟨Z160,(R Z4827 u76 76),(R Z7749 u28 28),Z160⟩,⟨(R u56 Z1201 56),(R Z5264 u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2310,Z5838,Z2310,Z2310⟩,⟨Z3501,(R (R Z6858 u68 68) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u106 Z473 106),(R Z4939 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1530 126),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2631,Z6136,Z2631,Z2631⟩,⟨Z3689,Z7055,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z713 7),(R Z5058 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5509,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3877,(R Z7276 u52 52),Z3877,Z3877⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5159 u84 84) u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z5683 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6721 u28 28) u68 68),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨(R (R Z4635 u109 109) u117 117),(R (R Z7529 u28 28) u52 52),(R (R Z4635 u109 109) u117 117),(R (R Z4635 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨Z270,(R (R (R Z4858 u63 63) u76 76) u127 127),(R (R Z7768 u28 28) u52 52),Z270⟩,⟨(R u121 Z1279 121),Z5296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2427 u63 63),(R (R Z5868 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3545,Z6887,Z3545,Z3545⟩⟩,⟨⟨Z548,Z4967,Z548,Z548⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5404 u90 90) u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2665,Z6219,Z2665,Z2665⟩,⟨Z3754,Z7154,Z3754,Z3754⟩⟩,⟨⟨Z780,(R (R Z5076 u84 84) u90 90),Z780,Z780⟩,⟨(R Z1839 u52 52),(R Z5557 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2961 121),(R Z6495 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4067,(R (R Z7359 u28 28) u111 111),Z4067,Z4067⟩⟩,⟨⟨(R u87 Z1051 87),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5721 u107 107) u117 117),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3337,(R Z6753 u68 68),Z3337,Z3337⟩,⟨(R Z4745 u76 76),(R Z7566 u52 52),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4778 u76 76),(R (R Z7650 u28 28) u52 52),(R u65 Z23 65)⟩,⟨Z1114,(R Z5213 u107 107),Z1114,Z1114⟩,⟨Z2196,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2196,Z2196⟩,⟨Z3412,(R Z6799 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4890 u76 76) u117 117),(R (R Z7830 u52 52) u111 111),(R u7 Z340 7)⟩,⟨Z1373,(R (R Z5331 u90 90) u107 107),Z1373,Z1373⟩,⟨Z2507,(R Z6004 u68 68),Z2507,Z2507⟩,⟨Z3611,(R Z6956 u111 111),Z3611,Z3611⟩⟩,⟨⟨Z623,Z5005,Z623,Z623⟩,⟨(R u1 Z1675 1),(R (R Z5453 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2777 62),(R Z6296 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3809,(R Z7212 u111 111),Z3809,Z3809⟩⟩,⟨⟨Z868,(R (R Z5106 u84 84) u107 107),Z868,Z868⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5618 u107 107),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6584,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4251 u63 63) u127 127),(R (R (R Z7450 u28 28) u80 80) u111 111),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4802 u76 76),(R Z7732 u52 52),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5243 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2261,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2261,Z2261⟩,⟨Z3452,(R Z6835 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4917 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5357 u90 90),Z1447,Z1447⟩,⟨(R Z2582 u52 52),Z6076,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3645,Z7018,Z3645,Z3645⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1737 u42 42),Z5488,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u56 Z2831 56),Z6356,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3859,(R Z7253 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1948,(R Z5655 u109 109),Z1948,Z1948⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6680 u111 111),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4467 u63 63) u127 127),(R Z7499 u52 52),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z164,(R Z4838 u76 76),(R Z7753 u28 28),Z164⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5279 u107 107),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2319,(R Z5843 u117 117),Z2319,Z2319⟩,⟨Z3510,(R Z6864 u68 68),Z3510,Z3510⟩⟩,⟨⟨Z503,(R Z4945 u90 90),Z503,Z503⟩,⟨(R u126 Z1542 126),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2637 u52 52),Z6168,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,(R Z7077 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z720 7),(R Z5062 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5521,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2944 57),(R Z6444 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3973 u76 76),(R Z7287 u111 111),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩,⟨⟨Z982,(R (R Z5166 u84 84) u109 109),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z5689 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6732 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨(R Z4679 u117 117),(R Z7545 u98 98),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4871 u76 76) u107 107),(R (R Z7801 u52 52) u98 98),Z292⟩,⟨(R (R Z1311 u28 28) u30 30),Z5301,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2461,Z5930,Z2461,Z2461⟩,⟨Z3566,Z6905,Z3566,Z3566⟩⟩,⟨⟨Z555,Z4972,Z555,Z555⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2706,Z6232,Z2706,Z2706⟩,⟨Z3760,(R Z7173 u80 80),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5081 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1852,(R Z5561 u109 109),Z1852,Z1852⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6508,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7396 u111 111),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨Z1076,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R (R Z5728 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z6759 u68 68),Z3352,Z3352⟩,⟨(R (R Z4751 u76 76) u84 84),(R Z7586 u52 52),(R (R Z4751 u76 76) u84 84),(R (R Z4751 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4761 u76 76) u84 84),(R Z7593 u28 28),(R u1 Z6 1)⟩,⟨Z1089,(R Z5197 u90 90),Z1089,Z1089⟩,⟨(R Z2105 u42 42),Z5736,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3372,(R (R Z6779 u68 68) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4877 u76 76) u109 109),(R (R Z7813 u52 52) u98 98),(R (R Z297 u69 69) u72 72)⟩,⟨Z1353,(R (R Z5312 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2472,(R Z5964 u68 68),Z2472,Z2472⟩,⟨Z3574,Z6918,Z3574,Z3574⟩⟩,⟨⟨(R Z569 u28 28),Z4985,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1643,(R Z5423 u109 109),Z1643,Z1643⟩,⟨(R (R Z2718 u84 84) u120 120),Z6252,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3776,(R (R Z7192 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z827 1),(R Z5088 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5575,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u57 Z3022 57),(R Z6528 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4147 u84 84),(R (R Z7408 u80 80) u111 111),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4786 u76 76) u90 90),(R Z7693 u28 28),Z35⟩,⟨Z1121,(R (R Z5221 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2212,(R (R Z5798 u107 107) u117 117),Z2212,Z2212⟩,⟨Z3427,(R (R Z6808 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨Z387,(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z7841 u111 111),Z387⟩,⟨Z1390,(R Z5340 u90 90),Z1390,Z1390⟩,⟨(R u57 Z2518 57),(R (R Z6024 u52 52) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z6978,Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5022 u107 107),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1703 65),Z5462,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6316 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3828,Z7223,Z3828,Z3828⟩⟩,⟨⟨Z877,(R Z5113 u84 84),Z877,Z877⟩,⟨Z1924,(R Z5626 u109 109),Z1924,Z1924⟩,⟨Z3115,(R Z6628 u98 98),Z3115,Z3115⟩,⟨(R (R Z4279 u90 90) u107 107),(R (R Z7472 u52 52) u80 80),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4808 u76 76),(R (R Z7741 u28 28) u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5250 u109 109),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u106 Z2282 106),(R (R Z5824 u109 109) u117 117),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3470,(R (R Z6843 u28 28) u68 68),Z3470,Z3470⟩⟩,⟨⟨Z440,Z4926,Z440,Z440⟩,⟨(R Z1472 u30 30),(R (R Z5365 u90 90) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2608 u122 122),Z6108,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3658,(R Z7036 u52 52),Z3658,Z3658⟩⟩,⟨⟨Z695,(R (R Z5041 u63 63) u127 127),Z695,Z695⟩,⟨Z1773,(R Z5495 u117 117),Z1773,Z1773⟩,⟨(R u56 Z2888 56),Z6400,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3864,(R Z7265 u98 98),Z3864,Z3864⟩⟩,⟨⟨Z932,(R Z5142 u84 84),Z932,Z932⟩,⟨(R (R Z1971 u98 98) u110 110),Z5661,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6712 u52 52),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R (R Z4589 u107 107) u109 109),Z7517,(R (R Z4589 u107 107) u109 109),(R (R Z4589 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R Z7760 u28 28) u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5285 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2362 62),(R (R Z5852 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3521,(R (R Z6872 u52 52) u68 68),Z3521,Z3521⟩⟩,⟨⟨Z519,Z4955,Z519,Z519⟩,⟨(R Z1574 u23 23),(R (R Z5395 u90 90) u109 109),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2646,Z6184,Z2646,Z2646⟩,⟨Z3725,Z7091,Z3725,Z3725⟩⟩,⟨⟨Z764,(R Z5068 u84 84),Z764,Z764⟩,⟨Z1823,(R Z5534 u109 109),Z1823,Z1823⟩,⟨(R u121 Z2954 121),(R Z6464 u98 98),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7293 u80 80),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨Z1023,(R Z5173 u84 84),Z1023,Z1023⟩,⟨Z2041,(R (R Z5701 u63 63) u127 127),Z2041,Z2041⟩,⟨Z3321,(R (R Z6738 u28 28) u68 68),Z3321,Z3321⟩,⟨(R (R Z4729 u63 63) u127 127),Z7557,(R (R Z4729 u63 63) u127 127),(R (R Z4729 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R Z7608 u98 98),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R Z5202 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R Z5742 u63 63) u127 127),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3378,(R (R Z6788 u68 68) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R Z7820 u111 111),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R Z5320 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2480 u64 64),(R Z5980 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3593,(R Z6933 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z599,(R Z4994 u109 109),Z599,Z599⟩,⟨(R Z1656 u80 80),Z5437,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2735,Z6268,Z2735,Z2735⟩,⟨Z3784,(R Z7198 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5094 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R (R Z5586 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u121 Z3046 121),(R Z6555 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7419 u80 80),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z7707 u98 98),(R u1 Z39 1)⟩,⟨Z1126,(R Z5231 u117 117),Z1126,Z1126⟩,⟨Z2248,(R (R Z5803 u107 107) u117 117),Z2248,Z2248⟩,⟨Z3437,(R (R Z6816 u52 52) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z396 1),(R Z4907 u84 84),(R (R Z7846 u52 52) u111 111),(R u1 Z396 1)⟩,⟨Z1427,(R Z5346 u90 90),Z1427,Z1427⟩,⟨(R u121 Z2541 121),Z6040,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z6991,Z3632,Z3632⟩⟩,⟨⟨Z653,(R Z5027 u107 107),Z653,Z653⟩,⟨Z1715,(R Z5475 u107 107),Z1715,Z1715⟩,⟨(R u126 Z2815 126),(R Z6332 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3833,(R Z7238 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z885,(R (R Z5118 u84 84) u107 107),Z885,Z885⟩,⟨Z1931,(R (R Z5637 u63 63) u127 127),Z1931,Z1931⟩,⟨(R Z3119 u122 122),Z6652,(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨Z4315,(R (R Z7483 u80 80) u111 111),Z4315,Z4315⟩⟩⟩,⟨⟨⟨Z157,(R Z4820 u76 76),(R (R (R Z7745 u28 28) u98 98) u111 111),Z157⟩,⟨(R u56 Z1197 56),(R Z5260 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2299,(R (R Z5833 u109 109) u117 117),Z2299,Z2299⟩,⟨Z3491,(R (R Z6847 u28 28) u68 68),Z3491,Z3491⟩⟩,⟨⟨Z454,Z4931,Z454,Z454⟩,⟨Z1496,(R (R Z5369 u90 90) u117 117),Z1496,Z1496⟩,⟨Z2613,Z6124,Z2613,Z2613⟩,⟨Z3672,Z7049,Z3672,Z3672⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1788,(R (R Z5502 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6416,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨Z3874,(R (R Z7270 u52 52) u98 98),Z3874,Z3874⟩⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1981 7),(R Z5678 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R Z6717 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R (R (R Z4617 u63 63) u107 107) u127 127),(R Z7522 u28 28),(R (R (R Z4617 u63 63) u107 107) u127 127),(R (R (R Z4617 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨Z267,(R Z4853 u76 76),(R Z7765 u28 28),Z267⟩,⟨(R u121 Z1274 121),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2406,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2406,Z2406⟩,⟨Z3530,(R (R Z6878 u68 68) u111 111),Z3530,Z3530⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z4960,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1580,(R (R Z5399 u90 90) u117 117),Z1580,Z1580⟩,⟨Z2660,Z6200,Z2660,Z2660⟩,⟨Z3738,(R Z7130 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z776,(R (R Z5073 u84 84) u90 90),Z776,Z776⟩,⟨Z1831,(R (R Z5541 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u121 Z2958 121),(R Z6484 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4027 u76 76),(R Z7343 u28 28),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5178 u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2052,(R Z5718 u107 107),Z2052,Z2052⟩,⟨Z3327,(R (R Z6749 u68 68) u80 80),Z3327,Z3327⟩,⟨(R Z4738 u76 76),Z7563,(R Z4738 u76 76),(R Z4738 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4773 u76 76),(R Z7624 u111 111),(R u1 Z18 1)⟩,⟨Z1106,Z5209,Z1106,Z1106⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R Z5752 u63 63) u127 127),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3385,(R Z6795 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R Z4887 u76 76),(R Z7827 u111 111),(R u7 Z337 7)⟩,⟨Z1369,(R Z5325 u90 90),Z1369,Z1369⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R Z5992 u28 28) u68 68),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,⟨Z3608,(R (R Z6943 u80 80) u111 111),Z3608,Z3608⟩⟩,⟨⟨Z618,(R (R Z5001 u63 63) u127 127),Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z5445 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2744,(R Z6284 u111 111),Z2744,Z2744⟩,⟨Z3803,Z7204,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5098 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z5600 u109 109),Z1894,Z1894⟩,⟨Z3071,(R Z6572 u98 98),Z3071,Z3071⟩,⟨Z4199,(R (R Z7446 u28 28) u80 80),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4797 u76 76) u90 90),Z7723,(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5236,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2252,(R Z5809 u107 107),Z2252,Z2252⟩,⟨Z3446,(R (R Z6831 u68 68) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4913 u84 84) u109 109),(R (R Z7852 u52 52) u111 111),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5354 u90 90) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2560,Z6056,Z2560,Z2560⟩,⟨Z3641,(R (R Z6998 u28 28) u111 111),Z3641,Z3641⟩⟩,⟨⟨Z665,(R Z5031 u109 109),Z665,Z665⟩,⟨(R Z1734 u42 42),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2825,(R (R Z6344 u52 52) u80 80),Z2825,Z2825⟩,⟨Z3841,(R (R Z7249 u28 28) u98 98),Z3841,Z3841⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5122 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1939,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1939,Z1939⟩,⟨Z3124,Z6672,Z3124,Z3124⟩,⟨(R Z4387 u107 107),Z7494,(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4829 u76 76) u107 107),(R Z7750 u28 28),Z161⟩,⟨(R u56 Z1202 56),Z5266,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2313,(R Z5839 u117 117),Z2313,Z2313⟩,⟨Z3503,(R (R Z6859 u68 68) u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u106 Z484 106),(R Z4941 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1535 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2632,Z6144,Z2632,Z2632⟩,⟨Z3691,(R Z7068 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z714 7),(R Z5059 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5510,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2941 57),Z6432,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3878,Z7279,Z3878,Z3878⟩⟩,⟨⟨Z971,(R (R Z5163 u84 84) u107 107),Z971,Z971⟩,⟨(R u7 Z1990 7),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),(R Z6727 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7530 u28 28),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨Z271,(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z7798 u98 98),Z271⟩,⟨(R u121 Z1280 121),(R (R Z5297 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2454,Z2454⟩,⟨Z3546,Z6888,Z3546,Z3546⟩⟩,⟨⟨Z550,Z4968,Z550,Z550⟩,⟨Z1606,(R Z5406 u90 90),Z1606,Z1606⟩,⟨Z2694,Z6220,Z2694,Z2694⟩,⟨Z3756,(R Z7156 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z782,(R (R Z5077 u84 84) u90 90),Z782,Z782⟩,⟨(R Z1843 u52 52),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2962 121),(R Z6496 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4087 u107 107),(R (R Z7375 u52 52) u98 98),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨Z1054,(R (R Z5183 u84 84) u117 117),Z1054,Z1054⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3339,(R (R Z6754 u28 28) u68 68),Z3339,Z3339⟩,⟨(R Z4746 u76 76),(R Z7578 u28 28),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4780 u76 76) u117 117),(R Z7688 u28 28),(R u65 Z31 65)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨Z2198,(R (R Z5794 u107 107) u109 109),Z2198,Z2198⟩,⟨Z3415,(R Z6801 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z7832 u52 52),(R u7 Z341 7)⟩,⟨Z1375,(R Z5333 u90 90),Z1375,Z1375⟩,⟨(R u57 Z2509 57),(R Z6008 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z6958,Z3613,Z3613⟩⟩,⟨⟨Z625,Z5007,Z625,Z625⟩,⟨Z1680,(R Z5455 u107 107),Z1680,Z1680⟩,⟨(R u62 Z2780 62),(R Z6300 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7213 u52 52),Z3823,Z3823⟩⟩,⟨⟨Z869,(R (R Z5107 u84 84) u109 109),Z869,Z869⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5619 u107 107),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6592 u111 111),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R Z4259 u90 90),(R (R (R Z7451 u28 28) u52 52) u80 80),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4804 u76 76) u107 107),(R Z7736 u28 28),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5245,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2262,(R Z5817 u109 109),Z2262,Z2262⟩,⟨Z3454,(R (R Z6837 u52 52) u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R (R Z5359 u90 90) u117 117),Z1459,Z1459⟩,⟨(R Z2586 u52 52),Z6080,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3647,(R Z7019 u111 111),Z3647,Z3647⟩⟩,⟨⟨(R Z676 u30 30),Z5036,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1738 u42 42),Z5489,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2837,Z6368,Z2837,Z2837⟩,⟨Z3860,(R (R Z7254 u28 28) u111 111),Z3860,Z3860⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1953,Z5656,Z1953,Z1953⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6688,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4523 u109 109),Z7503,(R Z4523 u109 109),(R Z4523 u109 109)⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4841 u76 76) u109 109),(R Z7754 u28 28),Z166⟩,⟨Z1235,(R Z5280 u107 107),Z1235,Z1235⟩,⟨Z2320,Z5845,Z2320,Z2320⟩,⟨Z3512,(R Z6865 u68 68),Z3512,Z3512⟩⟩,⟨⟨Z509,(R Z4946 u90 90),Z509,Z509⟩,⟨(R u126 Z1546 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2640,Z6172,Z2640,Z2640⟩,⟨Z3718,(R Z7078 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5064 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z5524 u109 109),Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z6448,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3975 u76 76),(R Z7288 u52 52),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5167 u84 84) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5691,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R (R Z6733 u68 68) u80 80),Z3317,Z3317⟩,⟨(R (R Z4691 u63 63) u127 127),Z7547,(R (R Z4691 u63 63) u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z293,(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z7806 u52 52) u98 98),Z293⟩,⟨(R Z1312 u28 28),(R (R Z5302 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2463,(R Z5942 u111 111),Z2463,Z2463⟩,⟨Z3568,Z6906,Z3568,Z3568⟩⟩,⟨⟨Z557,(R (R Z4978 u63 63) u127 127),Z557,Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2713 u120 120),(R Z6236 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3762,Z7179,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5082 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1861,(R (R Z5562 u109 109) u117 117),Z1861,Z1861⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6512,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4123 u84 84),(R Z7398 u80 80),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z1077,(R Z5193 u90 90),Z1077,Z1077⟩,⟨(R u57 Z2097 57),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,(R Z6760 u68 68),Z3353,Z3353⟩,⟨(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z7589 u28 28) u98 98),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4762 u76 76) u84 84),(R (R Z7594 u28 28) u111 111),(R u1 Z7 1)⟩,⟨(R Z1097 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5737 u63 63) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3373,(R (R Z6780 u68 68) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4878 u76 76) u109 109),(R (R (R Z7815 u52 52) u98 98) u111 111),(R Z298 u69 69)⟩,⟨Z1358,(R Z5314 u90 90),Z1358,Z1358⟩,⟨(R Z2475 u64 64),(R Z5968 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,Z6919,Z3579,Z3579⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4990 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1650,Z5425,Z1650,Z1650⟩,⟨Z2723,(R Z6256 u28 28),Z2723,Z2723⟩,⟨Z3778,(R Z7193 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z840 65),(R Z5089 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5576 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z6532,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4159 u84 84) u109 109),(R (R Z7409 u52 52) u80 80),(R (R Z4159 u84 84) u109 109),(R (R Z4159 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4787 u76 76) u90 90),(R (R Z7695 u28 28) u52 52),(R u1 Z36 1)⟩,⟨Z1123,Z5224,Z1123,Z1123⟩,⟨Z2213,(R Z5800 u107 107),Z2213,Z2213⟩,⟨Z3428,(R (R Z6810 u68 68) u98 98),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z389 1),(R Z4904 u84 84),(R Z7842 u52 52),(R u1 Z389 1)⟩,⟨Z1391,(R Z5341 u90 90),Z1391,Z1391⟩,⟨(R u57 Z2521 57),(R Z6028 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3619,(R Z6979 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5023 u107 107),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1704 65),(R (R Z5463 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),(R (R Z6320 u80 80) u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3829,Z7227,Z3829,Z3829⟩⟩,⟨⟨Z879,(R (R (R Z5114 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨Z1925,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1925,Z1925⟩,⟨Z3116,Z6632,Z3116,Z3116⟩,⟨(R (R Z4283 u90 90) u109 109),(R Z7475 u80 80),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4809 u76 76) u117 117),(R (R Z7742 u28 28) u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨Z2285,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2285,Z2285⟩,⟨Z3471,(R (R Z6844 u28 28) u68 68),Z3471,Z3471⟩⟩,⟨⟨Z443,(R Z4928 u107 107),Z443,Z443⟩,⟨Z1485,(R Z5366 u90 90),Z1485,Z1485⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6112 u80 80),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3661,(R Z7038 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5045,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1779,Z5497,Z1779,Z1779⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6404,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3866,(R Z7267 u98 98),Z3866,Z3866⟩⟩,⟨⟨(R Z938 u23 23),(R Z5143 u84 84),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5662 u63 63) u127 127),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u126 Z3195 126),(R Z6713 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R Z4591 u107 107) u109 109),Z7518,(R (R Z4591 u107 107) u109 109),(R (R Z4591 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4850 u76 76) u107 107),(R (R Z7761 u28 28) u52 52),Z247⟩,⟨(R u57 Z1248 57),(R Z5287 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2364 62),(R Z5853 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3524,(R Z6874 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4957 u107 107),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2647,Z6188,Z2647,Z2647⟩,⟨Z3733,Z7096,Z3733,Z3733⟩⟩,⟨⟨Z770,(R (R Z5069 u84 84) u117 117),Z770,Z770⟩,⟨Z1825,Z5535,Z1825,Z1825⟩,⟨(R u121 Z2955 121),Z6468,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4017 u76 76) u109 109),(R Z7294 u80 80),(R (R Z4017 u76 76) u109 109),(R (R Z4017 u76 76) u109 109)⟩⟩,⟨⟨Z1030,(R (R Z5174 u84 84) u117 117),Z1030,Z1030⟩,⟨(R u56 Z2042 56),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3322,(R Z6743 u68 68),Z3322,Z3322⟩,⟨(R (R Z4731 u63 63) u127 127),(R Z7558 u111 111),(R (R Z4731 u63 63) u127 127),(R (R Z4731 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4768 u76 76) u90 90),(R (R Z7609 u98 98) u111 111),(R u1 Z15 1)⟩,⟨(R Z1102 u30 30),(R (R Z5204 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5746 u63 63) u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3380,(R (R Z6789 u68 68) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4883 u76 76),Z7823,(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1364 u28 28),(R Z5321 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2497,(R Z5984 u68 68),Z2497,Z2497⟩,⟨Z3594,(R Z6934 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z605,Z4995,Z605,Z605⟩,⟨(R Z1658 u80 80),Z5438,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2740,Z6272,Z2740,Z2740⟩,⟨Z3787,(R (R Z7200 u52 52) u80 80),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z851 65),(R Z5095 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R Z5589 u107 107),Z1885,Z1885⟩,⟨(R u121 Z3048 121),(R (R Z6559 u28 28) u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7431 u80 80) u111 111),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4792 u76 76) u90 90),(R (R Z7709 u98 98) u111 111),(R u1 Z40 1)⟩,⟨Z1127,Z5233,Z1127,Z1127⟩,⟨Z2249,(R Z5805 u107 107),Z2249,Z2249⟩,⟨Z3439,(R Z6818 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z398 1),(R Z4908 u84 84),(R Z7847 u111 111),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5348 u90 90) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z6044 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R (R Z6993 u28 28) u98 98),Z3633,Z3633⟩⟩,⟨⟨Z654,(R (R (R Z5028 u63 63) u107 107) u127 127),Z654,Z654⟩,⟨Z1718,(R Z5476 u107 107),Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R Z6335 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,Z7241,Z3835,Z3835⟩⟩,⟨⟨Z887,(R (R Z5119 u84 84) u109 109),Z887,Z887⟩,⟨Z1935,(R Z5639 u117 117),Z1935,Z1935⟩,⟨(R Z3120 u122 122),Z6656,(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨(R Z4339 u109 109),(R (R (R Z7486 u52 52) u80 80) u111 111),(R Z4339 u109 109),(R Z4339 u109 109)⟩⟩⟩,⟨⟨⟨Z158,(R Z4821 u76 76),(R (R (R Z7746 u28 28) u52 52) u98 98),Z158⟩,⟨(R u56 Z1198 56),Z5261,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2304,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2304,Z2304⟩,⟨Z3498,(R (R Z6854 u52 52) u68 68),Z3498,Z3498⟩⟩,⟨⟨(R Z462 u42 42),Z4935,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1497,(R Z5371 u90 90),Z1497,Z1497⟩,⟨Z2626,Z6128,Z2626,Z2626⟩,⟨Z3675,(R Z7051 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5056 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1790,Z1790⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6420 u98 98),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z3875,Z7273,Z3875,Z3875⟩⟩,⟨⟨Z958,(R (R (R Z5157 u84 84) u107 107) u109 109),Z958,Z958⟩,⟨(R u7 Z1984 7),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R Z6719 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7526 u28 28),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨Z268,(R Z4854 u76 76),(R (R (R Z7766 u28 28) u52 52) u111 111),Z268⟩,⟨(R u121 Z1276 121),Z5292,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2408,(R (R Z5862 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3531,(R (R Z6879 u52 52) u68 68),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z4964,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u87 Z1584 87),(R Z5401 u90 90),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2661,Z6208,Z2661,Z2661⟩,⟨Z3739,(R Z7132 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z777,(R (R Z5074 u84 84) u90 90),Z777,Z777⟩,⟨Z1833,(R Z5552 u107 107),Z1833,Z1833⟩,⟨(R u121 Z2959 121),(R Z6488 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R Z7354 u28 28) u98 98),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩,⟨⟨(R Z1046 u23 23),(R (R Z5179 u84 84) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2067,(R Z5719 u107 107),Z2067,Z2067⟩,⟨Z3333,(R Z6750 u68 68),Z3333,Z3333⟩,⟨(R Z4740 u76 76),(R (R Z7564 u52 52) u111 111),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4775 u76 76) u107 107),(R Z7627 u111 111),(R u65 Z21 65)⟩,⟨Z1108,Z5210,Z1108,Z1108⟩,⟨Z2193,(R (R Z5789 u107 107) u109 109),Z2193,Z2193⟩,⟨Z3386,(R (R Z6796 u28 28) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R Z7828 u52 52),(R u7 Z338 7)⟩,⟨Z1370,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1370,Z1370⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),(R Z5996 u68 68),(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,⟨Z3609,Z6954,Z3609,Z3609⟩⟩,⟨⟨Z620,(R Z5003 u107 107),Z620,Z620⟩,⟨(R u1 Z1668 1),(R Z5446 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2772,(R Z6288 u52 52),Z2772,Z2772⟩,⟨Z3805,(R Z7205 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z859,(R Z5100 u84 84),Z859,Z859⟩,⟨Z1895,Z5601,Z1895,Z1895⟩,⟨(R (R Z3092 u52 52) u64 64),Z6576,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨Z4203,(R (R Z7448 u28 28) u80 80),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R Z7724 u111 111),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5238 u107 107),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2259,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2259,Z2259⟩,⟨Z3447,(R Z6832 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z421 65),(R Z4914 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5355 u90 90) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2570,Z6060,Z2570,Z2570⟩,⟨Z3642,(R (R Z6999 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨Z667,(R (R Z5032 u109 109) u117 117),Z667,Z667⟩,⟨Z1735,(R (R Z5484 u109 109) u117 117),Z1735,Z1735⟩,⟨(R u56 Z2826 56),(R Z6348 u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3854,(R Z7251 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5123 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1942,(R (R Z5652 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6673,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4391 u109 109),Z7497,(R Z4391 u109 109),(R Z4391 u109 109)⟩⟩⟩,⟨⟨⟨Z162,(R Z4832 u76 76),(R (R Z7751 u28 28) u111 111),Z162⟩,⟨(R Z1203 u23 23),(R (R Z5267 u63 63) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2316,Z5841,Z2316,Z2316⟩,⟨Z3505,(R (R (R Z6860 u68 68) u98 98) u111 111),Z3505,Z3505⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4943 u90 90) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2634 u52 52),Z6148,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,(R Z7069 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z716 7),(R Z5060 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5513 u109 109),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u57 Z2942 57),Z6436,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3879,Z7283,Z3879,Z3879⟩⟩,⟨⟨Z973,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z973,Z973⟩,⟨(R u7 Z1992 7),Z5687,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R (R Z6728 u68 68) u111 111),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R Z4659 u117 117),(R Z7542 u98 98),(R Z4659 u117 117),(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4869 u76 76) u107 107),(R Z7799 u98 98),Z290⟩,⟨(R Z1282 u90 90),Z5298,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2456,Z5878,Z2456,Z2456⟩,⟨Z3563,(R Z6902 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z551,(R Z4970 u107 107),Z551,Z551⟩,⟨Z1614,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1614,Z1614⟩,⟨Z2695,(R Z6224 u111 111),Z2695,Z2695⟩,⟨Z3758,(R Z7168 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z783,(R (R (R Z5079 u84 84) u90 90) u107 107),Z783,Z783⟩,⟨Z1849,(R Z5559 u109 109),Z1849,Z1849⟩,⟨(R u121 Z2963 121),Z6500,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4091 u109 109),Z7387,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩,⟨⟨(R u87 Z1060 87),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5725 u109 109),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3341,(R (R Z6756 u68 68) u98 98),Z3341,Z3341⟩,⟨(R (R Z4747 u76 76) u117 117),Z7581,(R (R Z4747 u76 76) u117 117),(R (R Z4747 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4782 u76 76),(R (R Z7689 u28 28) u98 98),(R u65 Z32 65)⟩,⟨Z1116,Z5216,Z1116,Z1116⟩,⟨Z2206,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z2206,Z2206⟩,⟨Z3417,(R Z6802 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4894 u76 76) u117 117),(R Z7834 u111 111),(R u7 Z342 7)⟩,⟨Z1377,(R (R Z5336 u90 90) u117 117),Z1377,Z1377⟩,⟨(R u57 Z2512 57),(R Z6012 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z631,(R Z5008 u117 117),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z5456 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2781 62),(R Z6304 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3825,Z7214,Z3825,Z3825⟩⟩,⟨⟨Z871,(R Z5109 u84 84),Z871,Z871⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z5620 u107 107),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨Z3106,Z6600,Z3106,Z3106⟩,⟨(R Z4263 u90 90),(R (R Z7452 u28 28) u80 80),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4805 u76 76) u109 109),(R Z7737 u28 28),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5246 u63 63) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2264 u42 42),(R Z5818 u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3456,(R (R Z6839 u28 28) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z428 65),(R Z4921 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5361 u90 90),Z1461,Z1461⟩,⟨Z2590,(R Z6092 u111 111),Z2590,Z2590⟩,⟨Z3649,Z7021,Z3649,Z3649⟩⟩,⟨⟨(R Z677 u30 30),Z5037,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1765,(R Z5490 u117 117),Z1765,Z1765⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z6392 u111 111),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨Z3861,(R (R Z7255 u28 28) u52 52),Z3861,Z3861⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5139 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨(R u62 Z3181 62),(R Z6692 u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4539 u117 117),Z7508,(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4842 u76 76),(R Z7755 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5281 u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2351 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3515,(R (R Z6866 u68 68) u111 111),Z3515,Z3515⟩⟩,⟨⟨Z512,(R Z4950 u90 90),Z512,Z512⟩,⟨Z1553,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1553,Z1553⟩,⟨Z2642,(R Z6175 u80 80),Z2642,Z2642⟩,⟨Z3719,(R (R Z7080 u52 52) u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5065 u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z5525,Z1819,Z1819⟩,⟨(R u57 Z2946 57),Z6452,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3977 u76 76) u84 84),Z7289,(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R Z6734 u68 68),Z3318,Z3318⟩,⟨(R (R Z4707 u63 63) u127 127),Z7548,(R (R Z4707 u63 63) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4874 u76 76) u107 107),(R Z7808 u98 98),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5306 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2465,(R Z5956 u68 68),Z2465,Z2465⟩,⟨Z3569,Z6913,Z3569,Z3569⟩⟩,⟨⟨Z559,Z4980,Z559,Z559⟩,⟨Z1633,Z5418,Z1633,Z1633⟩,⟨(R (R Z2714 u84 84) u120 120),Z6240,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3763,Z7184,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5083 u84 84) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R (R Z5565 u63 63) u109 109) u127 127),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6515,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7400 u80 80),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨Z1079,(R Z5194 u90 90),Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z5732,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R (R Z6762 u52 52) u68 68),Z3355,Z3355⟩,⟨(R (R Z4754 u76 76) u84 84),(R Z7590 u28 28),(R (R Z4754 u76 76) u84 84),(R (R Z4754 u76 76) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31069 ok31069)
