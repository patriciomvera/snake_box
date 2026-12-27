import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s30660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138794) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1026932872340865100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008921229322190992) (lf 747678904554356756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765))) (node (node (lf 221195) (lf 774704900767809564) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 6051198663690790535176) (lf 7449485359) (lf 7449485359)) (node (lf 122060489244826) (lf 693636810684973078) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309873) (lf 12348604484) (lf 3309873) (lf 3309873))) (node (node (lf 936845489248239752) (lf 1026943867054456872) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1581247) (lf 7674638242969750470664) (lf 1581247) (lf 1581247)) (node (lf 107598678076773038304034852) (lf 738675005847797786) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375461)) (node (node (lf 86322065875085) (lf 112158642372660) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874766045320) (lf 7453178237092054122508) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 131407076245678) (lf 1044949469739221024) (lf 131407076245678) (lf 131407076245678)) (lf 105562176487464))) (node (node (node (lf 1204359) (lf 116553870016536) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 14228111444) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972254741) (lf 738671707312914452) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 1044926379994955814) (lf 3227927) (lf 3227927))) (node (node (lf 95118293049477) (lf 7822284264148849655836) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 675614715459846152) (lf 16040583343) (lf 16040583343)) (node (lf 6510338127) (lf 7969732112650693017622) (lf 6510338127) (lf 6510338127)) (node (lf 3506497) (lf 972891881070067792) (lf 3506497) (lf 3506497))) (node (node (lf 46732801155093) (lf 94566456131628) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 936823494653018120) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 792723697592205344) (lf 131407277777063) (lf 131407277777063)) (lf 3309935)) (node (node (lf 6375596055) (lf 868404) (lf 6375596055) (lf 6375596055)) (node (lf 51132727140427) (lf 747674508655378444) (lf 51132727140427) (lf 51132727140427)) (node (lf 958565) (lf 7969759141945038684196) (lf 958565) (lf 958565)) (lf 1026915282369413164))) (node (node (node (lf 4630618117) (lf 954868679756480536) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 15033417824) (lf 26941055082509) (lf 26941055082509)) (node (lf 7986536471) (lf 7969786154746709934100) (lf 7986536471) (lf 7986536471)) (node (lf 3440925) (lf 7969903260431649685546) (lf 3440925) (lf 3440925))) (node (node (lf 1187979) (lf 1008892085552283676) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 74771488571400) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332689952801) (lf 936849887629803542) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244363) (lf 8560289153779092930622) (lf 3244363) (lf 3244363))) (node (node (lf 18143619768341) (lf 8486457131592242069548) (lf 18143619768341) (lf 18143619768341)) (node (lf 6912811079) (lf 8191327221019652587528) (lf 6912811079) (lf 6912811079)) (node (lf 15638257865) (lf 936842186350477344) (lf 15638257865) (lf 15638257865)) (lf 3383707)) (node (node (lf 87046201075363972919820304) (lf 125357211287616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436465227) (lf 101164465569804) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 999900283352629284) (lf 1007723) (lf 1007723)) (lf 954873077803057163))) (node (node (node (lf 1237127) (lf 116555346771992) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 118759604838488) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368585) (lf 999880487445495828) (lf 14564368585) (lf 14564368585)) (node (lf 3408169) (lf 972874282441408560) (lf 3408169) (lf 3408169))) (node (node (lf 1140957193) (lf 116553870114856) (lf 1140957193) (lf 1140957193)) (node (lf 12752224426) (lf 6494001586253917896712) (lf 12752224426) (lf 12752224426)) (node (lf 6778806307) (lf 1044917583901933590) (lf 6778806307) (lf 6778806307)) (node (lf 3359063) (lf 1044957166320730182) (lf 3359063) (lf 3359063))) (node (node (lf 10671595675) (lf 94566456573996) (lf 10671595675) (lf 10671595675)) (node (lf 57730333745221) (lf 666609715362562060) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693613) (lf 972881979022753824) (lf 7315693613) (lf 7315693613)) (lf 123154362794008)) (node (node (lf 29140078370853) (lf 13422641224) (lf 29140078370853) (lf 29140078370853)) (node (lf 1071978771065200842) (lf 6051207677487115059220) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 17248821441) (lf 7969930278730879074340) (lf 17248821441) (lf 17248821441)) (lf 119853881704459)))) (node (node (node (node (lf 155659) (lf 864776894657298456) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 13691076684) (lf 11745419427) (lf 11745419427)) (node (lf 696403) (lf 81368424120340) (lf 696403) (lf 696403)) (node (lf 3326221) (lf 1044936279760633894) (lf 3326221) (lf 3326221))) (node (node (lf 1269899) (lf 1008892084880736284) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 666607516205088776) (lf 4228243495) (lf 4228243495)) (node (lf 6241869909) (lf 101165136347158) (lf 6241869909) (lf 6241869909)) (node (lf 3424565) (lf 122058139484228) (lf 3424565) (lf 3424565))) (node (node (lf 3422724115) (lf 15301640232) (lf 3422724115) (lf 3422724115)) (node (lf 35738356162593) (lf 101164197117960) (lf 35738356162593) (lf 35738356162593)) (node (lf 127558718603428) (lf 7453250302382673575962) (lf 127558718603428) (lf 127558718603428)) (lf 3506533)) (node (node (lf 103364630364300) (lf 14227767348) (lf 103364630364300) (lf 103364630364300)) (node (lf 99739700883462732043010058) (lf 76970377609228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958547) (lf 1044957166320730144) (lf 958547) (lf 958547)) (lf 123154362794024))) (node (node (node (lf 1335435) (lf 864785690750451736) (lf 1335435) (lf 1335435)) (node (lf 10920940892388331913224) (lf 125358956118106) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 102762974726246480931749908) (lf 6494001592850987663380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3408153) (lf 8560226090190170095654) (lf 3408153) (lf 3408153))) (node (node (lf 6346382602072256233604) (lf 109961632350236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055115281) (lf 7969669054559328321544) (lf 26941055115281) (lf 26941055115281)) (node (lf 105785658228184424664121374) (lf 7010510428015306260502) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195205) (lf 1044953873154637912) (lf 3195205) (lf 3195205))) (node (node (lf 83418980840614172431630340) (lf 105564659515436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 46734143692867) (lf 936823494653034504) (lf 46734143692867) (lf 46734143692867)) (node (lf 127558852821158) (lf 972867685371379744) (lf 127558852821158) (lf 127558852821158)) (lf 3252619)) (node (node (lf 14966579355) (lf 8412616123096857378880) (lf 14966579355) (lf 14966579355)) (node (lf 59928820162629) (lf 765688907164893196) (lf 59928820162629) (lf 59928820162629)) (node (lf 1040503) (lf 792723699068698660) (lf 1040503) (lf 1040503)) (lf 109960223064116))) (node (node (node (lf 10000343173) (lf 918844280247222296) (lf 10000343173) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 125352782151780) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510288981) (lf 101165002424340) (lf 6510288981) (lf 6510288981)) (node (lf 3178785) (lf 909828291610361904) (lf 3178785) (lf 3178785))) (node (node (lf 1695889) (lf 1026906485403975708) (lf 1695889) (lf 1695889)) (node (lf 12819308695) (lf 1044909887320227848) (lf 12819308695) (lf 12819308695)) (node (lf 12986944728738600517712) (lf 1071957876451164182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457357) (lf 127550328717380) (lf 3457357) (lf 3457357))) (node (node (lf 48930482233367) (lf 8265123224305089069100) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933166964805) (lf 8781650052977196253192) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 972874282441244704) (lf 61030076801099) (lf 61030076801099)) (lf 3539327)) (node (node (lf 2885984291) (lf 105561572851776) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 855760899578249228) (lf 5302214727) (lf 5302214727)) (node (lf 1711434936395595868) (lf 855774093852000292) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1026930672914726923))) (node (node (node (lf 40134926082057) (lf 14630469656) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 5534653800828964536328) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133398212635) (lf 999880487445512212) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244331) (lf 999895880608301104) (lf 3244331) (lf 3244331))) (node (node (lf 2214731785) (lf 981890277923356712) (lf 2214731785) (lf 2214731785)) (node (lf 12752076954) (lf 7674593206973476683784) (lf 12752076954) (lf 12752076954)) (node (lf 15369789603) (lf 8560226081394077073430) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 8560262142076933308496) (lf 3391835) (lf 3391835))) (node (node (lf 14698143899) (lf 918844280247222324) (lf 14698143899) (lf 14698143899)) (node (lf 48933703852041) (lf 8191020978444014092300) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 118753161936928) (lf 15906480301) (lf 15906480301)) (lf 85771235426332)) (node (node (lf 88255274378863047984037892) (lf 8486457149184428113996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396576851988690042896) (lf 7010438369321756573716) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227907) (lf 8781650068370359042084) (lf 3227907) (lf 3227907)) (lf 119855223881739)))) (node (node (node (node (lf 548883) (lf 1026906483658555416) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 119860995244116) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 999880487445200916) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 8560145025396877279270) (lf 3260687) (lf 3260687))) (node (node (lf 42334217805837) (lf 7822194192156302082076) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 8191020976244990836744) (lf 11879702695) (lf 11879702695)) (node (lf 6510321741) (lf 972859988789952534) (lf 6510321741) (lf 6510321741)) (node (lf 3162431) (lf 118759604551750) (lf 3162431) (lf 3162431))) (node (node (lf 14161191059) (lf 8456585256) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 972878683709308936) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 101165405093914) (lf 61029942616135) (lf 61029942616135)) (lf 3359083)) (node (node (lf 2214846491) (lf 14630469684) (lf 2214846491) (lf 2214846491)) (node (lf 120410282221763) (lf 972854491231813644) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007699) (lf 7010510435711887654948) (lf 1007699) (lf 1007699)) (lf 1105960))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751708696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783114616842) (lf 119855224012890) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 118761551708308) (lf 7969741118750436147220) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162395) (lf 101166478835754) (lf 3162395) (lf 3162395))) (node (node (lf 139275) (lf 8043735265026314502172) (lf 139275) (lf 139275)) (node (lf 11215908654132681310224) (lf 6272586614173472079880) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008928926708908190) (lf 7969741119849947774998) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211591) (lf 104458302816318) (lf 3211591) (lf 3211591))) (node (node (lf 954848892909928580) (lf 8265060173910305767468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 1071931485487415304) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 101166210138144) (lf 57731273498697) (lf 57731273498697)) (lf 3375485)) (node (node (lf 35736342749213) (lf 116561118134336) (lf 35736342749213) (lf 35736342749213)) (node (lf 114912724082829) (lf 8191120057635816423436) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248755897) (lf 8191147092427720228900) (lf 17248755897) (lf 17248755897)) (lf 126453166161972))) (node (node (node (lf 11074183301) (lf 13422362648) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1032298) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510288921) (lf 1071957876316946452) (lf 6510288921) (lf 6510288921)) (node (lf 3227941) (lf 1044936280431722544) (lf 3227941) (lf 3227941))) (node (node (lf 1302663) (lf 864785690750451752) (lf 1302663) (lf 1302663)) (node (lf 12752191654) (lf 828752500516749320) (lf 12752191654) (lf 12752191654)) (node (lf 141302345490641) (lf 8560145016600784257046) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260753) (lf 999917870841004100) (lf 3260753) (lf 3260753))) (node (node (lf 48929945329673) (lf 8412724198492798189612) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874311) (lf 666609712812425228) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261412394) (lf 12348604448) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 112159246352395)) (node (node (lf 11208532131) (lf 8412670170690432434248) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 76970512121868) (lf 7449731143) (lf 7449731143)) (node (lf 17181802684) (lf 8560145024297365651492) (lf 17181802684) (lf 17181802684)) (lf 981896874993221643))) (node (node (node (lf 79791760605869319544422404) (lf 123153758814232) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707655931444491223180) (lf 630578719186059272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608357357895706) (lf 7969930269934786052116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391789) (lf 8191327243009885143088) (lf 3391789) (lf 3391789))) (node (node (lf 5436088337) (lf 1026930672914726952) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 828755799051681800) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 8560289131788860375062) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 8560289168072744091736) (lf 3277151) (lf 3277151))) (node (node (lf 18143888236565) (lf 109958276907060) (lf 18143888236565) (lf 18143888236565)) (node (lf 128107668971721) (lf 828744804203675660) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826438291535) (lf 114354578571296) (lf 69826438291535) (lf 69826438291535)) (lf 954848891969896476)) (node (node (lf 125355869642914) (lf 8265123241897275113548) (lf 125355869642914) (lf 125355869642914)) (node (lf 123709085573321) (lf 8191029990041315360788) (lf 123709085573321) (lf 123709085573321)) (node (lf 3514795) (lf 828759099599880230) (lf 3514795) (lf 3514795)) (lf 15033171979)))) (node (node (node (node (lf 1138821) (lf 85770362912792) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 1035944469642133588) (lf 57727649128487) (lf 57727649128487)) (node (lf 981901281160872082) (lf 6272631656766815633428) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227925) (lf 909818389160575014) (lf 3227925) (lf 3227925))) (node (node (lf 81000834017453136398098442) (lf 954848888547082268) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 6051207670890045292552) (lf 12819226795) (lf 12819226795)) (node (lf 6241755165) (lf 6493992586751244533782) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 936859785516154954) (lf 3350935) (lf 3350935))) (node (node (lf 945840594210685075) (lf 954857684640104492) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1153027620231119024) (lf 7969849198544423469064) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 936833390257684506) (lf 61029808136231) (lf 61029808136231)) (lf 3506539)) (node (node (lf 2080595991) (lf 1035953265466703924) (lf 2080595991) (lf 2080595991)) (node (lf 981896882577490058) (lf 7010501415318493364236) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 8191102056431446442020) (lf 679987) (lf 679987)) (lf 918828887084204043))) (node (node (node (lf 2483101701) (lf 116553870114840) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 125359358771296) (lf 1417261) (lf 1417261)) (node (lf 6376071191) (lf 828759098391920660) (lf 6376071191) (lf 6376071191)) (node (lf 3293467) (lf 972870983906525226) (lf 3293467) (lf 3293467))) (node (node (lf 385055) (lf 954848890023739420) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 747672307484590088) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610177917086) (lf 8191147084731138834454) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408201) (lf 936853181466984510) (lf 3408201) (lf 3408201))) (node (node (lf 116558702747780) (lf 112161729380396) (lf 116558702747780) (lf 116558702747780)) (node (lf 97926681079912863791333380) (lf 7969930263337716285448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 999890383049900064) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473789)) (node (node (lf 53330676293661) (lf 8412724209487914467392) (lf 53330676293661) (lf 53330676293661)) (node (lf 1062963875027697804) (lf 792710504929165324) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17181638840) (lf 101166076166180) (lf 17181638840) (lf 17181638840)) (lf 12886007872))) (node (node (node (lf 188423) (lf 13690830872) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 12349038624) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972287513) (lf 8560145015501272629268) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260711) (lf 7674701315354766327856) (lf 3260711) (lf 3260711))) (node (node (lf 1695903) (lf 1026915279751708712) (lf 1695903) (lf 1695903)) (node (lf 1581241) (lf 7969732104954111623176) (lf 1581241) (lf 1581241)) (node (lf 140752589668560) (lf 1044917583901917206) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424597) (lf 972891874627551302) (lf 3424597) (lf 3424597))) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 6493920523659648335884) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 122058139484192) (lf 7315742821) (lf 7315742821)) (lf 9060122648)) (node (node (lf 15235080355) (lf 8486511190180933402696) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 7969903243938975268876) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544902398014) (lf 936838887815823396) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1026937269984591883))) (node (node (node (lf 109960357789828) (lf 15435874328) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 7969624018563054534664) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 8560262109091584475156) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 936853188446388286) (lf 3178801) (lf 3178801))) (node (node (lf 14026940557) (lf 981901273039798312) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956079) (lf 8191120055436793167880) (lf 69823350956079) (lf 69823350956079)) (node (lf 107598678076773038304280644) (lf 84667093221402) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440993)) (node (node (lf 51129505521677) (lf 981896874993221684) (lf 51129505521677) (lf 51129505521677)) (node (lf 127557846040777) (lf 6272586616372495335436) (lf 127557846040777) (lf 127557846040777)) (node (lf 16040902862) (lf 936859778536783904) (lf 16040902862) (lf 16040902862)) (lf 85770362912779)) (node (node (lf 125355869642884) (lf 981896877409255500) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085524113) (lf 693635711173345300) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227913) (lf 8560081975002093977638) (lf 3227913) (lf 3227913)) (lf 15301640203))))) (node (node (node (node (node (lf 155653) (lf 1106046) (lf 155653) (lf 155653)) (node (lf 10847144904496058220550) (lf 125358016593996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1008921229322158224) (lf 792714901499150356) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195149) (lf 936849888703545382) (lf 3195149) (lf 3195149))) (node (node (lf 352267) (lf 85765396955164) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 6124985639985762959368) (lf 3154468903) (lf 3154468903)) (node (lf 122060489179290) (lf 8559982887014198624278) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326257) (lf 111063023042628) (lf 3326257) (lf 3326257))) (node (node (lf 1204243) (lf 1035951066443415592) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 7969786148149640167432) (lf 1564847) (lf 1564847)) (node (lf 130307766132901) (lf 828753601236353050) (lf 130307766132901) (lf 130307766132901)) (lf 3391845)) (node (node (lf 103914386137229) (lf 981901273039798324) (lf 103914386137229) (lf 103914386137229)) (node (lf 1044953874766045320) (lf 7969687071156861091852) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 131407076245678) (lf 1071971067906097184) (lf 131407076245678) (lf 131407076245678)) (lf 109960223064104))) (node (node (node (lf 1335431) (lf 125351036780568) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 1008926170412744794) (lf 57727649128457) (lf 57727649128457)) (node (lf 102762974726248130400632900) (lf 738671707447132180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3277079) (lf 1071947978161831974) (lf 3277079) (lf 3277079))) (node (node (lf 112710479093893) (lf 8412580074508629049372) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 675614715594063880) (lf 1450033) (lf 1450033)) (node (lf 8523620447) (lf 8191093041535610290198) (lf 8523620447) (lf 8523620447)) (node (lf 3522881) (lf 999913478834339920) (lf 3522881) (lf 3522881))) (node (node (lf 46732801187861) (lf 7379562415175108132908) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 972852292208853000) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 101166075904032) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)) (node (node (lf 6375858207) (lf 8456585268) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (node (lf 958549) (lf 828759099465662500) (lf 958549) (lf 958549)) (lf 1035922481624170540))) (node (node (node (lf 4630683653) (lf 1026926274868150296) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 126459138850916) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856315781190) (lf 8560081965106489327636) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3473693) (lf 855785096081817648) (lf 3473693) (lf 3473693))) (node (node (lf 1187975) (lf 123155772080156) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 936823494652723208) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332555800657) (lf 972878684648833046) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260747) (lf 114354578571332) (lf 3260747) (lf 3260747))) (node (node (lf 13745439023113) (lf 954857686116761644) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217785703672605851654) (lf 8560262102494514708488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 855780690384781344) (lf 15638241481) (lf 15638241481)) (lf 3408255)) (node (node (lf 87046201075363972919787536) (lf 1026926276613275712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436465223) (lf 909828289194442764) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 1044936279626416164) (lf 1007707) (lf 1007707)) (lf 981894675969933323))) (node (node (node (lf 1368199) (lf 14227767320) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 130854232694894) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101272265) (lf 1044916484390289428) (lf 15101272265) (lf 15101272265)) (node (lf 3457321) (lf 999895880608284720) (lf 3457321) (lf 3457321))) (node (node (lf 2214731789) (lf 123151745187880) (lf 2214731789) (lf 2214731789)) (node (lf 12752224410) (lf 828753600028393480) (lf 12752224410) (lf 12752224410)) (node (lf 7181492323) (lf 8560199059796312801302) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 1071978764487606342) (lf 3424599) (lf 3424599))) (node (node (lf 10537361555) (lf 11543756844) (lf 10537361555) (lf 10537361555)) (node (lf 48933166948361) (lf 7453151215494289850380) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 1044939574134423584) (lf 7315497005) (lf 7315497005)) (lf 1105944)) (node (node (lf 55528357437477) (lf 13422805064) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 6124994653782087483412) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 8560226089090658467876) (lf 3162371) (lf 3162371)) (lf 14630838362)))) (node (node (node (node (lf 286731) (lf 900805692213133336) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 13691240524) (lf 15503515811) (lf 15503515811)) (node (lf 6107603027) (lf 81368558338068) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383))) (node (node (lf 1400971) (lf 1026906483658653724) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 666607516339306504) (lf 7449468967) (lf 7449468967)) (node (lf 6241869901) (lf 82467935748118) (lf 6241869901) (lf 6241869901)) (node (lf 3473717) (lf 130854232637508) (lf 3473717) (lf 3473717))) (node (node (lf 1812127763) (lf 125352782102568) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028272) (lf 101164197134344) (lf 175926223028272) (lf 175926223028272)) (node (lf 129757741858980) (lf 7674611231267590848538) (lf 129757741858980) (lf 129757741858980)) (lf 3539301)) (node (node (lf 846763051944411276) (lf 116556688949300) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99740291179273090748661770) (lf 76970511826956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1071978764487606304) (lf 974947) (lf 974947)) (lf 125353654517800))) (node (node (node (lf 1335443) (lf 900814488306286616) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1026940570264436826) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400518164) (lf 828753600833699860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3424537) (lf 8191327237512327004198) (lf 3424537) (lf 3424537))) (node (node (lf 7526974222789667537028) (lf 7822338307344378200092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 8191029983444245594120) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123710025195727) (lf 747680006079299606) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227973) (lf 1071975470918910040) (lf 3227973) (lf 3227973))) (node (node (lf 117108525670547) (lf 109962706092076) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042021443) (lf 972852292208869384) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857454854310) (lf 999889283538255904) (lf 130857454854310) (lf 130857454854310)) (lf 3449251)) (node (node (lf 12819095703) (lf 109964048269376) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 7453250294686092181516) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 7453277329477995986980) (lf 974951) (lf 974951)) (lf 116557292929076))) (node (node (node (lf 11074084997) (lf 954873077803057176) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 15301853284) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5973385289) (lf 101165002440724) (lf 5973385289) (lf 5973385289)) (node (lf 3211553) (lf 936849889374634032) (lf 3211553) (lf 3211553))) (node (node (lf 1302667) (lf 126454307012636) (lf 1302667) (lf 1302667)) (node (lf 12416508055) (lf 6125057697579801018376) (lf 12416508055) (lf 12416508055)) (node (lf 12986944728738600517664) (lf 855766397136388118) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178833) (lf 972891874627551300) (lf 3178833) (lf 3178833))) (node (node (lf 48929945346057) (lf 8412697176895033917484) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259987013) (lf 8781695088973470040072) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 1044931877552914464) (lf 61030076604459) (lf 61030076604459)) (lf 9059893259)) (node (node (lf 2886000675) (lf 12885934144) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 7453340366678639755276) (lf 6375989323) (lf 6375989323)) (node (lf 2105581) (lf 7674701308757696561188) (lf 2105581) (lf 2105581)) (lf 13422878792))) (node (node (node (lf 79790579942186610048679940) (lf 119855223881752) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 5682227753418909384712) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909840411) (lf 1044916484390305812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 1044931877553094704) (lf 3309867) (lf 3309867))) (node (node (lf 3288473609) (lf 1008911876090232872) (lf 3288473609) (lf 3288473609)) (node (lf 1581245) (lf 7969741112153366380552) (lf 1581245) (lf 1581245)) (node (lf 15504007363) (lf 8781587010278994346006) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 8781623070961850581072) (lf 3440987) (lf 3440987))) (node (node (lf 14698111123) (lf 954873077803057204) (lf 14698111123) (lf 14698111123)) (node (lf 57729796874249) (lf 8559955859918876213260) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307430383788) (lf 122052099473440) (lf 130307430383788) (lf 130307430383788)) (lf 85770967089180)) (node (node (lf 125905692565667) (lf 954875278302806092) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632502259728) (lf 675621312529612820) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619)) (lf 1026943869403299936)))) (node (node (node (node (lf 548899) (lf 1035913683047514136) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 123159530176596) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 1044916484389994516) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 91264163282982) (lf 3293455) (lf 3293455))) (node (node (lf 80999653353768227677749252) (lf 8412490002516081475612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 8559955857719852957704) (lf 12819243183) (lf 12819243183)) (node (lf 6510321693) (lf 999881586956828694) (lf 6510321693) (lf 6510321693)) (node (lf 3244351) (lf 122058139484230) (lf 3244351) (lf 3244351))) (node (node (lf 10403111059) (lf 1032232) (lf 10403111059) (lf 10403111059)) (node (lf 106115557171377) (lf 999900281473581064) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616103) (lf 936849887898239002) (lf 61029942616103) (lf 61029942616103)) (lf 3391851)) (node (node (lf 2214846487) (lf 119855223881780) (lf 2214846487) (lf 2214846487)) (node (lf 8043708269824413548682) (lf 1044912086343483404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007667) (lf 747687702794911780) (lf 1007667) (lf 1007667)) (lf 327691))) (node (node (node (lf 1089541) (lf 11543085080) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 14630764634) (lf 11745468587) (lf 11745468587)) (node (lf 14295908500) (lf 6494019607249497178132) (lf 14295908500) (lf 14295908500)) (node (lf 3195163) (lf 972878685991010346) (lf 3195163) (lf 3195163))) (node (node (lf 385041) (lf 8265096193911231774748) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 828747002958528520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123160269373598) (lf 8191102048734865047574) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227975) (lf 936853181466968126) (lf 3227975) (lf 3227975))) (node (node (lf 116558702747794) (lf 8412634126500250615852) (lf 116558702747794) (lf 116558702747794)) (node (lf 55531042086981) (lf 7674755336560062316552) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 91264163037216) (lf 57731273498665) (lf 57731273498665)) (lf 3391869)) (node (node (lf 35736342732825) (lf 8412697187890150195264) (lf 35736342732825) (lf 35736342732825)) (node (lf 130306155323533) (lf 828759097855049740) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638143161) (lf 8560081973902582349860) (lf 15638143161) (lf 15638143161)) (lf 425995))) (node (node (node (lf 738671712145571973) (lf 109959619084312) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 97318390292621) (lf 666609718516678668) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286937) (lf 855765297624760340) (lf 5973286937) (lf 5973286937)) (node (lf 3162407) (lf 1071957878195994672) (lf 3162407) (lf 3162407))) (node (node (lf 1433735) (lf 954857684640038952) (lf 1433735) (lf 1433735)) (node (lf 12752191638) (lf 738665110243147784) (lf 12752191638) (lf 12752191638)) (node (lf 141302345441489) (lf 82468070260758) (lf 141302345441489) (lf 141302345441489)) (node (lf 3342673) (lf 1044953867785797700) (lf 3342673) (lf 3342673))) (node (node (lf 48930482233353) (lf 1008900881645305900) (lf 48930482233353) (lf 48930482233353)) (node (lf 44535120453641) (lf 6051198665889813790732) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 111063023042592) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85770966892568)) (node (node (lf 11476967587) (lf 116561655005256) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 936825693676290060) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 90164651655204) (lf 69826438225983) (lf 69826438225983)) (lf 112157300195339))) (node (node (node (lf 79791760605869320014209030) (lf 1035953265466703896) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488486540) (lf 630578719320277000) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584816600607743361050) (lf 8191291198819703324692) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440941) (lf 8781623053369664536624) (lf 3440941) (lf 3440941))) (node (node (lf 5436219409) (lf 13422362664) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 765686708141637640) (lf 12953559197) (lf 12953559197)) (node (lf 59930430971973) (lf 738675003700281370) (lf 59930430971973) (lf 59930430971973)) (node (lf 3318163) (lf 8781650096957661364312) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 13422362676) (lf 18143888236557) (lf 18143888236557)) (node (lf 119311039013001) (lf 7453160222693544607756) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826438291503) (lf 118753161953312) (lf 69826438291503) (lf 69826438291503)) (lf 1035913685531148316)) (node (node (lf 1026915284114751620) (lf 8412697194487219961932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085556937) (lf 8559964871516177481748) (lf 123709085556937) (lf 123709085556937)) (node (lf 3383707) (lf 792724798580326438) (lf 3383707) (lf 3383707)) (lf 15033524320)))) (node (node (node (node (lf 1204357) (lf 94560953106456) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 126458065109076) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 6493992585651732906004) (lf 1744981) (lf 1744981)) (node (lf 3326229) (lf 936839987327451174) (lf 3326229) (lf 3326229))) (node (node (lf 95118293082253) (lf 1008892084880834588) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 6124994647185017716744) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 828752501456273430) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 972888582535184458) (lf 3375425) (lf 3375425))) (node (node (lf 1220629) (lf 1008900880973856812) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 8560145008904202862600) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 7674755346455666966554) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162479)) (node (node (lf 4228112411) (lf 15301640244) (lf 4228112411) (lf 4228112411)) (node (lf 981897982089117834) (lf 7453223273088327909388) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395718072385586) (lf 8560036937906308562980) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 954857684640038923))) (node (node (node (lf 4630585349) (lf 125351036878872) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 126458870415456) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973270551) (lf 7010555462912068419604) (lf 5973270551) (lf 5973270551)) (node (lf 3326235) (lf 936842186350706730) (lf 3326235) (lf 3326235))) (node (node (lf 647199) (lf 116558702215196) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 792708304429383688) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843297) (lf 855785094336987158) (lf 1843297) (lf 1843297)) (node (lf 3490121) (lf 1044939574134489150) (lf 3490121) (lf 3490121))) (node (node (lf 1237015) (lf 918828890439909420) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 8191291192222633558024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059530792) (lf 1044926379994693664) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3506557)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (node (lf 129756131049612) (lf 7453277316283856453644) (lf 129756131049612) (lf 129756131049612)) (node (lf 15571026104) (lf 101166076182564) (lf 15571026104) (lf 15571026104)) (lf 12885426187))) (node (node (node (lf 319495) (lf 112158642372632) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 118755510911008) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287234073) (lf 81368558632980) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309863) (lf 7969849220534656024624) (lf 3309863) (lf 3309863))) (node (node (lf 1695919) (lf 11543085096) (lf 1695919) (lf 1695919)) (node (lf 12819341467) (lf 8191093033839028895752) (lf 12819341467) (lf 12819341467)) (node (lf 140752589619408) (lf 936831191234428950) (lf 140752589619408) (lf 140752589619408)) (node (lf 3473749) (lf 999913472794427462) (lf 3473749) (lf 3473749))) (node (node (lf 10404098780955983101962) (lf 1026915281496997932) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 48933703852101) (lf 828743704692031500) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742797) (lf 127555697704992) (lf 7315742797) (lf 7315742797)) (lf 109960223064088)) (node (node (lf 15235113123) (lf 123158724870216) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 8191264172823892541452) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544365527102) (lf 972867685371658276) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 116555346771979))) (node (node (node (lf 109960827576454) (lf 868376) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719403) (lf 5534689829625983565832) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 8781623037976501747732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 972881985465417790) (lf 3211569) (lf 3211569))) (node (node (lf 11879456905) (lf 1026937269984591912) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956063) (lf 828759097586614280) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280612) (lf 972862187813208090) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490145)) (node (node (lf 10478164982626875818004) (lf 1008918473160097844) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 118761216090248) (lf 828747003226963980) (lf 118761216090248) (lf 118761216090248)) (node (lf 16040902830) (lf 1044946171204288544) (lf 16040902830) (lf 16040902830)) (lf 94567060045864)) (node (node (lf 1368103) (lf 1008918473831350348) (lf 1368103) (lf 1368103)) (node (lf 1008921229322191048) (lf 7969687075554907602964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260681) (lf 855785095410728998) (lf 3260681) (lf 3260681)) (lf 15435874315))))) (node (node (node (node (node (lf 286725) (lf 1032203) (lf 286725) (lf 286725)) (node (lf 10847144907794660253702) (lf 1026932873683042380) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1008921229187940496) (lf 101165002129428) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244301) (lf 972878685722574886) (lf 3244301) (lf 3244301))) (node (node (lf 614411) (lf 864776894657396764) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 6493920521460625080328) (lf 4228243499) (lf 4228243499)) (node (lf 120410617757850) (lf 738672804677025814) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375413) (lf 114361557975108) (lf 3375413) (lf 3375413))) (node (node (lf 1543675923) (lf 15033172008) (lf 1543675923) (lf 1543675923)) (node (lf 1564831) (lf 8560081958509419560968) (lf 1564831) (lf 1564831)) (node (lf 129757943210210) (lf 765696603612069914) (lf 129757943210210) (lf 129757943210210)) (lf 3424613)) (node (node (lf 86321998758028) (lf 1026937269984591924) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663051) (lf 8559982881516640485388) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 999917870841004064) (lf 974965) (lf 974965)) (lf 109955994943499))) (node (node (node (lf 1597575) (lf 327704) (lf 1597575) (lf 1597575)) (node (lf 10920688686960707141640) (lf 123159932829786) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 102762974726248130400632852) (lf 7674584206371291693076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293463) (lf 8781559997477323096102) (lf 3293463) (lf 3293463))) (node (node (lf 112711552835717) (lf 105563585773596) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622121) (lf 7453160220494521352200) (lf 35737416622121) (lf 35737416622121)) (node (lf 8523604059) (lf 6494001593950499291158) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 1044949475108126800) (lf 3547567) (lf 3547567))) (node (node (lf 83417800140907063963435012) (lf 8043645201829859950636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15235375299) (lf 999873890375729160) (lf 15235375299) (lf 15235375299)) (node (lf 130857454854370) (lf 90164651393056) (lf 130857454854370) (lf 130857454854370)) (lf 3482023)) (node (node (lf 10671579287) (lf 1032244) (lf 10671579287) (lf 10671579287)) (node (lf 42336231399437) (lf 828755799320117260) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 7010555471708161441828) (lf 958517) (lf 958517)) (lf 11543085067))) (node (node (node (lf 4630814725) (lf 12885426200) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 1035953267077333092) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856315781142) (lf 8781442893991406600212) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3490077) (lf 101166881472560) (lf 3490077) (lf 3490077))) (node (node (lf 1302673) (lf 1008892086894460956) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 972852292208558088) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332555735073) (lf 999900282413105174) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293515) (lf 118753161953348) (lf 3293515) (lf 3293515))) (node (node (lf 48929945346069) (lf 116559775957036) (lf 48929945346069) (lf 48929945346069)) (node (lf 1646665) (lf 8781623031379431981064) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 96761721258016) (lf 128108541542600) (lf 128108541542600)) (lf 3441023)) (node (node (lf 1335331) (lf 126456722931776) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 936849886958714892) (lf 6376005711) (lf 6376005711)) (node (lf 1007725) (lf 1071957877390688292) (lf 1007725) (lf 1007725)) (lf 1008916276754251848))) (node (node (node (lf 1122313) (lf 116556688949272) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 999917872384557144) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159866671304) (lf 936830091722801172) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162411) (lf 936845484885590064) (lf 3162411) (lf 3162411))) (node (node (lf 3288473613) (lf 426024) (lf 3288473613) (lf 3288473613)) (node (lf 104466222497946) (lf 747672309497905160) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504023779) (lf 7969930271034297679894) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 8191291228506517274698) (lf 3490135) (lf 3490135))) (node (node (lf 120407060603027) (lf 1026926274868150324) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259970569) (lf 7674512144379207122956) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 4698177568) (lf 15906676941) (lf 15906676941)) (lf 196619)) (node (node (lf 55528894308389) (lf 8043735291414593568844) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750395977) (lf 6493929535256949604372) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 8191327236412815376420) (lf 3187075) (lf 3187075)) (lf 14630469643)))) (node (node (node (node (lf 548875) (lf 954848888546885656) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 8265123246295321624660) (lf 15503581351) (lf 15503581351)) (node (lf 745555) (lf 936830091722489876) (lf 745555) (lf 745555)) (node (lf 3211535) (lf 855775193229410342) (lf 3211535) (lf 3211535))) (node (node (lf 1663115) (lf 10469310492) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 7674512142180183867400) (lf 7449600047) (lf 7449600047)) (node (lf 6241869853) (lf 82468069965846) (lf 6241869853) (lf 6241869853)) (node (lf 3506485) (lf 111063023042630) (lf 3506485) (lf 3506485))) (node (node (lf 10134659219) (lf 15435874344) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028256) (lf 909828288926007304) (lf 175926223028256) (lf 175926223028256)) (node (lf 129757943210148) (lf 7969759136447480545306) (lf 129757943210148) (lf 129757943210148)) (lf 3408231)) (node (node (lf 103364630315148) (lf 1026940568519524404) (lf 103364630315148) (lf 103364630315148)) (node (lf 99740291233317385788735498) (lf 909804095509102604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 6494001601647080685604) (lf 974931) (lf 974931)) (lf 126453166161960))) (node (node (node (lf 1597587) (lf 954857684640038936) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 126458467762266) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307530389) (lf 7010510426915794632724) (lf 119311307530389) (lf 119311307530389)) (node (lf 3490073) (lf 828759099868315690) (lf 3490073) (lf 3490073))) (node (node (lf 7527046280383705464964) (lf 918820093004709916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 8559964864919107715080) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123710025195679) (lf 747680006213517334) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342661) (lf 1044957171689521246) (lf 3342661) (lf 3342661))) (node (node (lf 117108525670533) (lf 7822338316140471222316) (lf 117108525670533) (lf 117108525670533)) (node (lf 46734412161093) (lf 999873890375745544) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387704486) (lf 1044925280483049504) (lf 130857387704486) (lf 130857387704486)) (lf 3187075)) (node (node (lf 14966579351) (lf 112163071557696) (lf 14966579351) (lf 14966579351)) (node (lf 100344827939109294114947140) (lf 7674611223571009454092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248887001) (lf 7674638258362913259556) (lf 17248887001) (lf 17248887001)) (lf 123154362794036))) (node (node (node (lf 10000375941) (lf 1008916274136809496) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 15435907174) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5973385241) (lf 936849887495585812) (lf 5973385241) (lf 5973385241)) (node (lf 3244321) (lf 972878686393663536) (lf 3244321) (lf 3244321))) (node (node (lf 1433739) (lf 10469851164) (lf 1433739) (lf 1433739)) (node (lf 12819161239) (lf 6272631650169745866760) (lf 12819161239) (lf 12819161239)) (node (lf 12986944727638820388896) (lf 855766397270605846) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211601) (lf 999913472794427460) (lf 3211601) (lf 3211601))) (node (node (lf 18143619751945) (lf 981879283881033772) (lf 18143619751945) (lf 18143619751945)) (node (lf 40136939708425) (lf 5534689831825006821388) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 104465953177632) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85771235328007)) (node (node (lf 3422871587) (lf 112163608428616) (lf 3422871587) (lf 3422871587)) (node (lf 7449731147) (lf 7969849200743446724620) (lf 7449731147) (lf 7449731147)) (node (lf 2105533) (lf 7969849213937586257956) (lf 2105533) (lf 2105533)) (lf 13422911560))) (node (node (node (lf 79791760533807327459983364) (lf 1026943867054456856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 630578716770140168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 104576584825608357357961290) (lf 7674755343157132083220) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326251) (lf 7969930285327948841008) (lf 3326251) (lf 3326251))) (node (node (lf 5435957257) (lf 1026926274868150312) (lf 5435957257) (lf 5435957257)) (node (lf 1548461) (lf 8560036922513145774088) (lf 1548461) (lf 1548461)) (node (lf 15504007331) (lf 8191327228716233981974) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 8560289163674697580624) (lf 3473755) (lf 3473755))) (node (node (lf 8043492070650799079562) (lf 981894675969933364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57730333745161) (lf 8781316788803793485836) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 127550328700960) (lf 1957999) (lf 1957999)) (lf 900805696709787676)) (node (node (lf 125905692565637) (lf 116561923440716) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912858317001) (lf 7674521155976508391444) (lf 114912858317001) (lf 114912858317001)) (node (lf 3318163) (lf 765703200816054310) (lf 3318163) (lf 3318163)) (lf 15033171975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769020735512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 8486529211176512684116) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698569923) (lf 1071938082556870676) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 972868784883269670) (lf 3326223) (lf 3326223))) (node (node (lf 81000833945388945089052676) (lf 94568469331996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 5682272789415183171592) (lf 16040468655) (lf 16040468655)) (node (lf 6241820749) (lf 1044917583901622294) (lf 6241820749) (lf 6241820749)) (node (lf 3277119) (lf 127555697705030) (lf 3277119) (lf 3277119))) (node (node (lf 14161207443) (lf 864785690750517292) (lf 14161207443) (lf 14161207443)) (node (lf 141300197695665) (lf 1044936277747367944) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 999900282681540634) (lf 57731273252903) (lf 57731273252903)) (lf 3441003)) (node (node (lf 4228128799) (lf 1026943867054456884) (lf 4228128799) (lf 4228128799)) (node (lf 927853687049044106) (lf 6493992581253686394892) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 7674593222366639472676) (lf 811091) (lf 811091)) (lf 1138728))) (node (node (node (lf 872488965) (lf 94566456066072) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 8486529217773582450784) (lf 11611234467) (lf 11611234467)) (node (lf 14497259668) (lf 7453250299084138692628) (lf 14497259668) (lf 14497259668)) (node (lf 3244315) (lf 999900283755282474) (lf 3244315) (lf 3244315))) (node (node (lf 647185) (lf 8412670146501176623132) (lf 647185) (lf 647185)) (node (lf 105564995961004) (lf 7674539163777948139528) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008928926708908190) (lf 828759098526138390) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293511) (lf 999903577189679166) (lf 3293511) (lf 3293511))) (node (node (lf 116558232961156) (lf 8486421102795223040044) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042021381) (lf 7969903241739952013320) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273269289) (lf 936839987327189024) (lf 57731273269289) (lf 57731273269289)) (lf 3416479)) (node (node (lf 53328528777241) (lf 119859653066816) (lf 53328528777241) (lf 53328528777241)) (node (lf 129756332400842) (lf 7010555458514021908492) (lf 129756332400842) (lf 129756332400842)) (node (lf 17181769944) (lf 8781442902787499622436) (lf 17181769944) (lf 17181769944)) (lf 900825487650652224))) (node (node (node (lf 1105927) (lf 954875276826345496) (lf 1105927) (lf 1105927)) (node (lf 130304007577771) (lf 666609718919331852) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287332425) (lf 7674701299961603538964) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 855780690787549232) (lf 3211559) (lf 3211559))) (node (node (lf 1695879) (lf 981879282806915112) (lf 1695879) (lf 1695879)) (node (lf 12349390998) (lf 738665110377365512) (lf 12349390998) (lf 12349390998)) (node (lf 1153045214564909264) (lf 936831191234412566) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375445) (lf 1044957166320730180) (lf 3375445) (lf 3375445))) (node (node (lf 10330573011789929414664) (lf 123156845821996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57730333745223) (lf 6124985642184786214924) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176132714901618730) (lf 114361557975072) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 85771235328024)) (node (node (lf 15235063971) (lf 119860189937736) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 972854491232124940) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902529118) (lf 972867685371641892) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 13690830859))) (node (node (node (lf 79174032212100) (lf 15301640216) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709974640019669132) (lf 7453115184498247565320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584825607806998102042) (lf 8560226080294565445652) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457325) (lf 104465953226814) (lf 3457325) (lf 3457325))) (node (node (lf 9731940489) (lf 981896874993221672) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 7674611221371986198536) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 101165404782618) (lf 57731139018789) (lf 57731139018789)) (lf 3375457)) (node (node (lf 15944730714125) (lf 109959619084340) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107132035209) (lf 7969669056758351577100) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503516619794991923246) (lf 122052099489824) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10470088732)) (node (node (lf 125355399856260) (lf 981896876067078220) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724066449) (lf 828747003763834900) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178761) (lf 7674638259462424887334) (lf 3178761) (lf 3178761)) (lf 1035953267949748324)))) (node (node (node (node (lf 1335429) (lf 3489988632) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 14227947604) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734814781461) (lf 828752501322055700) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 972868784883286054) (lf 3162391) (lf 3162391))) (node (node (lf 112710479126669) (lf 1026906483658752028) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 6493929528659879837704) (lf 12819226791) (lf 12819226791)) (node (lf 6510338139) (lf 7010501420816051503126) (lf 6510338139) (lf 6510338139)) (node (lf 3408193) (lf 999910180299456586) (lf 3408193) (lf 3408193))) (node (node (lf 29139004497941) (lf 94565113954348) (lf 29139004497941) (lf 29139004497941)) (node (lf 4765294659) (lf 74771488866312) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 8781650062872800903194) (lf 131407277777123) (lf 131407277777123)) (lf 3244399)) (node (node (lf 6375596059) (lf 125352782102580) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 7969732107153134878732) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 6494019616045590200356) (lf 1859795) (lf 1859795)) (lf 981879282806915083))) (node (node (node (lf 1409392645) (lf 426008) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 15033253984) (lf 26941055131661) (lf 26941055131661)) (node (lf 5570617367) (lf 7453277320681902964756) (lf 5570617367) (lf 5570617367)) (node (lf 3375389) (lf 972870983906541610) (lf 3375389) (lf 3375389))) (node (node (lf 647215) (lf 119857237147676) (lf 647215) (lf 647215)) (node (lf 3557187619) (lf 101164196823048) (lf 3557187619) (lf 3557187619)) (node (lf 53332690018385) (lf 101165136642070) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162443) (lf 8560226103384309628990) (lf 3162443) (lf 3162443))) (node (node (lf 10256524826167014998022) (lf 8043735273822407524396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97926681115943860034904068) (lf 8560226073697495678984) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257893) (lf 93463186325536) (lf 15638257893) (lf 15638257893)) (lf 3539325)) (node (node (lf 87045020344130017658339344) (lf 1008911878103760960) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129756332400780) (lf 855785093665898508) (lf 129756332400780) (lf 129756332400780)) (node (lf 140753059381432) (lf 936849888569327652) (lf 140753059381432) (lf 140753059381432)) (lf 105561572507659))) (node (node (node (lf 581639) (lf 1008922871206674456) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 101166210785318) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709622493385) (lf 936830091722784788) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326247) (lf 8560145030894435418160) (lf 3326247) (lf 3326247))) (node (node (lf 7600842271574581133446) (lf 94566456066088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12684976283) (lf 8560027915313891016712) (lf 12684976283) (lf 12684976283)) (node (lf 6913040483) (lf 972859988790263830) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 1044949469739221062) (lf 3490133) (lf 3490133))) (node (node (lf 85232590831888008332066826) (lf 126455380754476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57729796874309) (lf 7010429357724455305228) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 104458168549408) (lf 7315742765) (lf 7315742765)) (lf 109955994812427)) (node (node (lf 1017906985415508131) (lf 125357748158536) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 16040714443) (lf 8781559983183671934988) (lf 16040714443) (lf 16040714443)) (node (lf 2105569) (lf 999889283538534436) (lf 2105569) (lf 2105569)) (lf 14227767307))) (node (node (node (lf 1138699) (lf 8456585240) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 5682263782215928414216) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 8560289130689348747284) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 999903583229689918) (lf 3244337) (lf 3244337))) (node (node (lf 14026940553) (lf 14227767336) (lf 14026940553) (lf 14026940553)) (node (lf 1432179870104141854) (lf 792708305771692040) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 107598678058756990325784612) (lf 1044919782924877850) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3514795)) (node (node (lf 10478164982626875817996) (lf 112157300195380) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127557309112456) (lf 693631312992616460) (lf 127557309112456) (lf 127557309112456)) (node (lf 131407076245678) (lf 972891874627551264) (lf 131407076245678) (lf 131407076245678)) (lf 94567328481320)) (node (node (lf 56627600613411) (lf 123158993305676) (lf 56627600613411) (lf 56627600613411)) (node (lf 8265082710607389065360) (lf 8559982885914686996500) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293449) (lf 101166210383910) (lf 3293449) (lf 3293449)) (lf 15436177510))))) (node (node (node (node (node (lf 548869) (lf 774704900767711256) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 126457528238156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 855765297221861396) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 999900283486847014) (lf 3293453) (lf 3293453))) (node (node (lf 1155211) (lf 954848888546983964) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 828743704423596040) (lf 7449468971) (lf 7449468971)) (node (lf 6510321755) (lf 792716001010778134) (lf 6510321755) (lf 6510321755)) (node (lf 3391797) (lf 118759604551748) (lf 3391797) (lf 3391797))) (node (node (lf 1812111379) (lf 1035953265466703912) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 855785093397463048) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040484) (lf 765696603746287642) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457381)) (node (node (lf 103364630364308) (lf 1035944469373550644) (lf 103364630364308) (lf 103364630364308)) (node (lf 58829979623499) (lf 101164465258508) (lf 58829979623499) (lf 58829979623499)) (node (lf 958563) (lf 1044953867785797664) (lf 958563) (lf 958563)) (lf 119852807553035))) (node (node (node (lf 1204363) (lf 94561490010136) (lf 1204363) (lf 1204363)) (node (lf 10920940888539839889416) (lf 1008926171754922074) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 102762974708232082422267924) (lf 7969732111551181389844) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326231) (lf 7969930279830390702118) (lf 3326231) (lf 3326231))) (node (node (lf 112711552966797) (lf 864776898818342940) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605737) (lf 7674521149379438624776) (lf 35737416605737) (lf 35737416605737)) (node (lf 8523604047) (lf 828753600967917590) (lf 8523604047) (lf 8523604047)) (node (lf 3178821) (lf 999917876880851032) (lf 3178821) (lf 3178821))) (node (node (lf 83418980732527781374738436) (lf 8412580083304722071596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 42336097181763) (lf 1044909887320522760) (lf 42336097181763) (lf 42336097181763)) (node (lf 1071984270166999206) (lf 909817289648668704) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359091)) (node (node (lf 12819095707) (lf 7822320312737077985344) (lf 12819095707) (lf 12819095707)) (node (lf 51132727140421) (lf 765688907030675468) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523800679) (lf 792723698934480932) (lf 8523800679) (lf 8523800679)) (lf 11543863340))) (node (node (node (lf 9463472261) (lf 105561572507672) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 15301689444) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 855785094202769428) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 101166881488944) (lf 3522845) (lf 3522845))) (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (node (lf 12819308711) (lf 999873890375434248) (lf 12819308711) (lf 12819308711)) (node (lf 53332287299617) (lf 1044936278686892054) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342667) (lf 122052099489860) (lf 3342667) (lf 3342667))) (node (node (lf 18143619768329) (lf 954857687458938924) (lf 18143619768329) (lf 18143619768329)) (node (lf 44535120453701) (lf 8560289124092278980616) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084363) (lf 936845484885409824) (lf 61030211084363) (lf 61030211084363)) (lf 3506559)) (node (node (lf 2617548835) (lf 12885770304) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 999900281742016524) (lf 7449747535) (lf 7449747535)) (node (lf 893021) (lf 855774093717782564) (lf 893021) (lf 893021)) (lf 1026930675263766600))) (node (node (node (lf 40133852209157) (lf 1008926169741606936) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304007577741) (lf 5460866824533992112136) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 972858889278636052) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 972874282441424944) (lf 3195179) (lf 3195179))) (node (node (lf 5435957261) (lf 8456142888) (lf 5435957261) (lf 5435957261)) (node (lf 12617859226) (lf 747672309632122888) (lf 12617859226) (lf 12617859226)) (node (lf 15369789635) (lf 8191291199919214952470) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 8191327260602071187536) (lf 3359067) (lf 3359067))) (node (node (lf 14698127515) (lf 12885426228) (lf 14698127515) (lf 14698127515)) (node (lf 57730333810761) (lf 7969660049559096819724) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 114354578554912) (lf 15906676909) (lf 15906676909)) (lf 8455913483)) (node (node (lf 55528894341157) (lf 8265096220299510841420) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553310987325458780586000) (lf 828744804740546580) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 8560262117887677497380) (lf 3195139) (lf 3195139)) (lf 119855828156506)))) (node (node (node (node (lf 286739) (lf 1008892084880637976) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 981901274113589332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 972858889278324756) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 7969849215037097885734) (lf 3244303) (lf 3244303))) (node (node (lf 1155085) (lf 774704901304713244) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 7969660047360073564168) (lf 11879702699) (lf 11879702699)) (node (lf 6510321749) (lf 936831191234117654) (lf 6510321749) (lf 6510321749)) (node (lf 3522869) (lf 114361557975110) (lf 3522869) (lf 3522869))) (node (node (lf 10403094675) (lf 868392) (lf 10403094675) (lf 10403094675)) (node (lf 175926222913568) (lf 936849886690279432) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 101165405077530) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 1302559) (lf 119853881704500) (lf 1302559) (lf 1302559)) (node (lf 120410416455883) (lf 936825693675978764) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899)) (lf 9329000488))) (node (node (node (lf 1597603) (lf 981879282806915096) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 14630600794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14497259730) (lf 7674593213570546450452) (lf 14497259730) (lf 14497259730)) (node (lf 3522841) (lf 792726997603581994) (lf 3522841) (lf 3522841))) (node (node (lf 7527046286980775231620) (lf 112160655638556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 693629111553441800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123160269373646) (lf 7674593214670058078230) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162439) (lf 1071978769453793374) (lf 3162439) (lf 3162439))) (node (node (lf 85771907383428) (lf 8043699245025388494892) (lf 85771907383428) (lf 85771907383428)) (node (lf 55530505183301) (lf 1044909887320539144) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 792724797103849504) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 14966841503) (lf 918839885556187200) (lf 14966841503) (lf 14966841503)) (node (lf 130306155323595) (lf 7969759128750899150860) (lf 130306155323595) (lf 130306155323595)) (node (lf 17248886969) (lf 7969786163542802956324) (lf 17248886969) (lf 17248886969)) (lf 125353654517812))) (node (node (node (lf 11074117765) (lf 1026930672914726936) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 15436071014) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510288969) (lf 999900282278887444) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 999900284157935664) (lf 3277089) (lf 3277089))) (node (node (lf 1695883) (lf 10470015004) (lf 1695883) (lf 1695883)) (node (lf 104465954029718) (lf 6493992579054663139336) (lf 104465954029718) (lf 104465954029718)) (node (lf 123710025179345) (lf 7969849206241004863510) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244369) (lf 1044949469739221060) (lf 3244369) (lf 3244369))) (node (node (lf 48930482233365) (lf 119858310889516) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933703852103) (lf 5682263784414951669772) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 12348588064) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 9060024331)) (node (node (lf 6644097059) (lf 8265096218100487585864) (lf 6644097059) (lf 6644097059)) (node (lf 6375989319) (lf 8560145011103226118156) (lf 6375989319) (lf 6375989319)) (node (lf 1941693) (lf 8191210142822503530532) (lf 1941693) (lf 1941693)) (lf 954875276826345483))) (node (node (node (lf 79791760605864921497911300) (lf 15033171992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 828739306377019400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584825608357357961242) (lf 8560199058696801173524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375405) (lf 8560226095687728234544) (lf 3375405) (lf 3375405))) (node (node (lf 3288604689) (lf 12885426216) (lf 3288604689) (lf 3288604689)) (node (lf 1548445) (lf 8781397851398063046664) (lf 1548445) (lf 1548445)) (node (lf 1035953273856082082) (lf 8560262110191096102934) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490139) (lf 8781650092559614853200) (lf 3490139) (lf 3490139))) (node (node (lf 1286173) (lf 1026930672914726964) (lf 1286173) (lf 1286173)) (node (lf 99135754527527676485861384) (lf 6272568601973985820684) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438324327) (lf 111055641034784) (lf 69826438324327) (lf 69826438324327)) (lf 918820090991050763)) (node (node (lf 94569074278532) (lf 954875279644983372) (lf 94569074278532) (lf 94569074278532)) (node (lf 123709085573325) (lf 7969669061156398088212) (lf 123709085573325) (lf 123709085573325)) (node (lf 3350935) (lf 8781415882289246978086) (lf 3350935) (lf 3350935)) (lf 15033491552)))) (node (node (node (node (lf 1106053) (lf 10469212184) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 125358553464916) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 6125057704176870785044) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 999890383050145830) (lf 3195157) (lf 3195157))) (node (node (lf 81000834017446539126980612) (lf 864776894657495068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 675614713043927048) (lf 11745452199) (lf 11745452199)) (node (lf 6241820701) (lf 6125057705276382412822) (lf 6241820701) (lf 6241820701)) (node (lf 3309887) (lf 130854232637510) (lf 3309887) (lf 3309887))) (node (node (lf 14161240211) (lf 918828887084269612) (lf 14161240211) (lf 14161240211)) (node (lf 869299194305118384) (lf 1071957875511640072) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808365639) (lf 7674701303260138422298) (lf 61029808365639) (lf 61029808365639)) (lf 3457387)) (node (node (lf 6375612447) (lf 15033172020) (lf 6375612447) (lf 6375612447)) (node (lf 981897982156300426) (lf 828752500785184780) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 7969741127546529169444) (lf 811059) (lf 811059)) (lf 900814492534374444))) (node (node (node (lf 1409359877) (lf 109955995041816) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 1026943867457142880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376071239) (lf 7674611227969055965204) (lf 6376071239) (lf 6376071239)) (node (lf 3277083) (lf 909820588183814186) (lf 3277083) (lf 3277083))) (node (node (lf 253963) (lf 8486457122796149047324) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 738665108095631368) (lf 97318457409680) (lf 97318457409680)) (node (lf 123160269275294) (lf 7969786155846221561878) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342663) (lf 1044939574134472766) (lf 3342663) (lf 3342663))) (node (node (lf 954848892909928580) (lf 918828889097732140) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926090784102505085681668) (lf 8191264170624869285896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139051561) (lf 972868784883023904) (lf 57731139051561) (lf 57731139051561)) (lf 3441021)) (node (node (lf 53328528777233) (lf 981890280339488832) (lf 53328528777233) (lf 53328528777233)) (node (lf 114362968260748) (lf 792710504794947596) (lf 114362968260748) (lf 114362968260748)) (node (lf 17181769912) (lf 855785095276511268) (lf 17181769912) (lf 17181769912)) (lf 981890281211904064))) (node (node (node (lf 73735) (lf 1026932871938015256) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 792714906532446228) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332377) (lf 7969849205141493235732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227943) (lf 855780690921766960) (lf 3227943) (lf 3227943))) (node (node (lf 1433759) (lf 1008900880973791272) (lf 1433759) (lf 1433759)) (node (lf 12752044182) (lf 7674584199774221926408) (lf 12752044182) (lf 12752044182)) (node (lf 140752589668568) (lf 972859988790247446) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391829) (lf 1071967769371164742) (lf 3391829) (lf 3391829))) (node (node (lf 10330573015638421438472) (lf 1026915280154820652) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933166964745) (lf 6272559594774731063308) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 118759604551712) (lf 1941613) (lf 1941613)) (lf 9060024344)) (node (node (lf 11476983971) (lf 8412724213885960978504) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 1044912086343794700) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902529086) (lf 1044925280483311652) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 981901273039798283))) (node (node (node (lf 900799099506311300) (lf 125352782102552) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 7674476113383164837896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245066955) (lf 8781587009179482718228) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 104465953243198) (lf 3522861) (lf 3522861))) (node (node (lf 11879456909) (lf 13690830888) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 7969759126551875895304) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 84666959003674) (lf 59930162274341) (lf 59930162274341)) (lf 3408225)) (node (node (lf 18143888187405) (lf 954875276826345524) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107668906121) (lf 8559964867118130970636) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503584176538181550126) (lf 127550328717344) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 10469212171)) (node (node (lf 1026915284114751620) (lf 119860458373196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085556881) (lf 693635711039127572) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 7969786164642314584102) (lf 3211529) (lf 3211529)) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 109955994943512) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 116556689129556) (lf 57727649128485) (lf 57727649128485)) (node (lf 51133264076869) (lf 7010501419716539875348) (lf 51133264076869) (lf 51133264076869)) (node (lf 3211543) (lf 999890383050162214) (lf 3211543) (lf 3211543))) (node (node (lf 112711552868493) (lf 10469408796) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 828744803935240200) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701915) (lf 738672806824542230) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440961) (lf 1071967774337515594) (lf 3440961) (lf 3440961))) (node (node (lf 46731190542357) (lf 11543150636) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 909801896486141960) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 747687700647411744) (lf 128108608643239) (lf 128108608643239)) (lf 3285391)) (node (node (lf 4228112407) (lf 15435874356) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 828753600296828940) (lf 44535388921925) (lf 44535388921925)) (node (lf 1851602) (lf 828755800930730020) (lf 1851602) (lf 1851602)) (lf 1026915279751708683))) (node (node (node (lf 2483134469) (lf 900825483422728216) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 123153758896224) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375923735) (lf 7674638249566820237332) (lf 6375923735) (lf 6375923735)) (node (lf 3391773) (lf 1071950177185087530) (lf 3391773) (lf 3391773))) (node (node (lf 81605370723245044590002182) (lf 8412724189696705167388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 74771354353672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690018337) (lf 101165136658454) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 8560262132181328658494) (lf 3195211) (lf 3195211))) (node (node (lf 86871553228934) (lf 8412670155297269645356) (lf 86871553228934) (lf 86871553228934)) (node (lf 5302198343) (lf 8781587002582412951560) (lf 5302198343) (lf 5302198343)) (node (lf 128108608659657) (lf 909820588183601184) (lf 128108608659657) (lf 128108608659657)) (lf 3359103)) (node (node (lf 87046200935750735069642768) (lf 8486529200181396406336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1695823) (lf 101164465553420) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 972878685588357156) (lf 1040507) (lf 1040507)) (lf 918844280247222283))) (node (node (node (lf 1122439) (lf 1026937269984591896) (lf 1122439) (lf 1122439)) (node (lf 103915728511141) (lf 101166210834470) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101272277) (lf 972858889278619668) (lf 15101272277) (lf 15101272277)) (node (lf 3375401) (lf 96761721421872) (lf 3375401) (lf 3375401))) (node (node (lf 1187857) (lf 105557411659816) (lf 1187857) (lf 1187857)) (node (lf 12819194011) (lf 6272640657369000624136) (lf 12819194011) (lf 12819194011)) (node (lf 7181475939) (lf 999881586957139990) (lf 7181475939) (lf 7181475939)) (node (lf 3539285) (lf 1044953867785797702) (lf 3539285) (lf 3539285))) (node (node (lf 10404368998033136959498) (lf 11543593004) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 44535120437257) (lf 666609715228344332) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 104458302767136) (lf 7315693645) (lf 7315693645)) (lf 116557292929048)) (node (node (lf 1351717) (lf 126457259802696) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 675621310113693716) (lf 16040845519) (lf 16040845519)) (node (lf 2105537) (lf 1044925280483328036) (lf 2105537) (lf 2105537)) (lf 1026940568519524363))) (node (node (node (lf 106507) (lf 1032216) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 666607513789169672) (lf 4228259887) (lf 4228259887)) (node (lf 122060489244874) (lf 6272586621870053474326) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260721) (lf 1044939579503476798) (lf 3260721) (lf 3260721))) (node (node (lf 14027202705) (lf 14630469672) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719620923834398) (lf 792708305905909768) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 107598678076771388835266596) (lf 6493992588950267789338) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539297)) (node (node (lf 10478164982626875768844) (lf 13690830900) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127557845983368) (lf 693631313126834188) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040706222) (lf 999913472794427424) (lf 16040706222) (lf 16040706222)) (lf 9328558120)) (node (node (lf 10846892702916925472774) (lf 1008918475173527628) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 941365585509941392) (lf 738671705165398036) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326217) (lf 101166210400294) (lf 3326217) (lf 3326217)) (lf 868363))))))
set_option maxRecDepth 524288 in
private def p30660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412613f80ef06120aaa823c5e105e23c027e7c56907691a5e0cd805b1f9d1a4e310869286331bcc34b43178632173418b46c78d321b1a7b3c6010c631cb4318465b84fa03947b3823d0cb5411603f80e5048200fc049413d820a050409e504384ea410607b82b8a07f02240d49036a07b031406484b89e6b012c79a503b8536160a81cc05f009601da308c34507d502fe30880be9ef3011c02f8f78a06f03fc81ac3d701b901d6011801d00e9194e3298096a0670a5415c4f8b80ae3e2c05f501787ba405a7c5c0571f1540c611c82ac9eab0c240de460b817e3d54305502f8d5e17d2816c057010a17b4805502b873a0ffa801c321200540a61418f66a04f03fc81150258d621afe39786bea047022c14780dc872f02341cb502180ae02fc305872d0bea01bc0028ff8a03f03dc80d439b811a0e6a80ec90d121e15bc489501b80c60a4406e501986be0f9a80bc29f0afd40561eb84b8a01340241cd5013806a025a309c0bf0c261bcc3908576a023032415c500f8bf219a27fec0eb07923ff2805c3c100ae0c84805500d80ae402e1a983428c1f183c05f5009804a0372803c3dd0afd401614d857e8c1f183c2fc806e8c2b185405f50038a960e32800c4c11e2d3ffe2fc86ce9ffb088c1ac86b380ae1aca34ac0bf0c221c7c34a82fc9f93051c7e44ffb8c1602fa7fcc1f904013f0617b82d68cb7024c7e0865a9fef01440974ff580ae084c01c806a9fe7051c074821704fa3dda7f8c50f0b053fbe02b803b06ca01b27f6c30905613fae26083ea9fd3036406b8f958a42160a7bbc0571f2a1bcc32d81ff001e00147bb4f9580ae17f43128f949fcf08e41594fe58c4218d2335c6f30cd53f8e0868fe180c204fc0d582d09fbf04347ed4fdd89820f1478b4fdb80c206b409f46ab8e521aaa7ecc1d304e51ade34c86b69faf0c4415c46538ca602fa7eac04f04ae3f4e0e981ee8c1b183405f4f7d817e3df40ad4f17817e0fac78b860a9fa317e43024fcf821604f27e6c487081a12742374fc781ae3f1a116c08304593f2e153830e9f93015c0748193037a04f4310864c9f8f031415c4f3380be01247994fc58da61a643044fc38cd63f0637986069f7f03dc13082b29f4b0a4415c4861810e03dc1308fa4902b205408e812111712056430812310293ef613082b68cc71c943314fbb818a03447c846e98e6a1ba27dcc613017d3ede37286fd0e8d1b5e39a86d68bb316a425185d89f6b0f642bf46178c2e1cbc2fb4fb387b203722f7c0f50bdd3ec6150857e8ae3016c3088659017e15c410346658e5a1992798c04b1e613ebe0e58519040d195e39486569f5b19342fcc7290bf13eae02d82171f5519ee02c813c8c07180c33d82ac9f5700dc0354fa98e5e180a7b2cf6505593c1e2cd85c91e0e1c9a7d3c5f30bb13db627d859b1eda1c027d2c04f015117ae05f860f0bd6195c1024f9b8106016c0e58f9b045e1954333c72f0ccd3e8e02d8f9a9f1306440b980bf012a194e305872d0c0117be0438047015117b635b80bf0bde18522f2c6530cb617942f685f50d6a3e227d0c60f017d1ace05f860b0c1e17942f585f50d663e267c4806e9f3f1ca43594f9d8cb61bcc35a4f9b839608027ccc87910fe3e5e2b7887a9f2b01ac001813c9e3b012c78e4f9381260aac301867b8e5e19ea7c8c04900e93e3e04683d501b93e367c580be8c431ca43104f8b8c22188c09e46818bda1a027c4c00706851876396861c9f0f079448f4f8580d63d8e05f8f630be918de38f86369f0702fc30785eb0cae07fa7b9cf730ca53e060cc813c9eff1cb432946338e5e18ca357c72d0d5d3df6319872f0c193dee32481be9ef303d403a4f77827a01ac7bac61d1ee71cb42fa4f718c963dbe39786169edb1d043934f6b8bda196a7b4c7430e271cd438941f98cb602fc2f6861283e307c400e81f89ecf072c0ff4f65817e19e47b1c72d0c1501e602f80789ec3018c14e81d1041d3d7e00f802f03dd1cfe2d385d70be71cfc2f987318e6217220ecc1d90b3d3d762308f5b8a8216d27acc493036a132a7abc09d07791a1e39a86869eab179436583e89ea7036c25b4f518bbe0b642dc4f4f8d420c327a6c1d5006107ce02781f29e9706ec1864f4989923c9636b87350ded1b9e2df85d88d130b042e48f250d111b6639586d88c5b1b9c3a0863c8be317c43164f478daa3d163a086e68dc31d043704f4389de167a7a0c72b0d1113be015802d09dd3cfe04e81889e7b0a5c11b44058aca0ed21fdc3fb0192101279dc5a3089610242114f3983a60b9a79bc2e305ce022c0e98299046d3cd602f8f3381f601d2798c05f06ee01e2797c12f005607d2796c2ad0ca61cb433c4f2b85da0b9a348c72d0d21188e38f86229e53033c06a80309e4f17243828f258e561cda0eac1d50b3d3c8e1ef80dc9e43017c03a4f1f821a04c278ec05f06ea01da2dec4630b793c6e1eb84029e33017c07d80769e2f1cb43654f15852a1602789c4d10ba112ce1eb8403018a12d2257c4b301b212ba788c5c906161ccc39a869c9e1f0bd42e84f0d8916170c1c3855b1e1711b4784c5c90dce3c1e3a087308e071cd43814f0584963c0e2e486750e4a1ce2780c5690ba13bfe2e1848b070e11ca77ec48708dd0fc61f883f901b93bee3a0873e9df3045c0b64ef78822104c0184ef5890e170c24e840d08d9) (ReplayFast.packedGroup 6 0x3f0e11e8fc2a27b014409a4fc381263f0c116513b8a960e2a0adc1990216056a89cc6fb0e6d417e021905ea26f022c14c80dc8c2f0d8c210861700d944d6082810b169d185e30b8126a2671a74186500fa01e08b2898c23d039608b2897c4eb0b3d44b613d81c9047608ba895c3d10a220d0a894c54f224f0bdc11582e0a24b099c15dc0f701590ad615d80c70569448e7a0869ea2430c04170511f814e063288ecefb0ba9446e26e84faa23310242248424a22f10dc2125111881244427b6c4dd1ed9445625185d90996444e37d8746a22311242ec84250db21d1209cc5df0ba104ce09c801b0265443e878842ea21b103c21750fb88be43ea885c3df0b01442607c8400a20f1c1438a51058586165c27f510381f202b2880c6dd0e6d43fe24f90fd890e132a87dc40f086143e62ac90d288eb129423a50f7881e10ca87ac0a702ce062a879c7270e2e154a878c59d0a0919be388866ea1df0bdc17150ed8c8a1cda875c6f7099143a60b38480a1cf127c23850e58db21092871c6a90d9943860dd84cca1bf04b421950dd89d2139c01850d18926434286dc40f08fd436617685d0a19b122486650d78e2e1c9a86ac1d3046d434e0428083219d4346040807f037205f2867c4df0aa543362058472a197016c35a8f9f1ed643267d0800b0401431e04283cd0df9431600d81eea18701440fa50c19f521ac2817c343205e01ba85fc03d00b2038c85e813d0c3a180285ec177012542ee13f830905f942e601d80eb04460d94037469584fe0c2434a50b780760d341a1902f00d942d68598e6706c6397a859c34d06ae3982858c047015542be14a90ad87b215f2855c569077511e623c8ef8a1530324063857ea0e7024c83981bea14f067c33d50a581ce01041d58096a147012c1bb8076a143036c1ff509f86e601ea84ec0ff056d426e23384b0a1330f5c25b4f7d81060a147be4f739ee6080284bc2930622424a80cc267203142564308261030e0bcc15d509381fe0ae2848c1730379423e1e286fca11b01840d580dca11700ac097508986261742843c03506be0eac842c06d21073f4404a508180363c8283fc2ef05cd41f614a82b2a0f70a5415b5079852606bc81b5077835e3c8a83ac4c707cd41460d5806120a141ce7d4864aa0e308040098342a0df0f7c8314f2385423c8a836c6190c0941ae0d58f9ca0d33eb40df4ffd8bf218647fe806ca0cf0eac04a5065898e06fa134c26b04d217427bdc6fd1ef507a627a81e8a0c70a842c05061899e100a82fc421024d417679c81eea0b7008c0f750598bf201ba82bc04b1e41415628a902d863a0d0a80cc3b3015909c635185c884db09c42e7826ca0271b2c1f3500d9e4e13fa801c02b03ed3ff622581269ff717247fcc6a306193fce0ce86fc9f0301ac7ba8f809fdb0f1c1f44feb80923c827d7c7370df613227d3c10d1f7604fa7c9c0e5007e09047c94f9d821a04fa301c60301253e6e7ce83429f2701fc7c9465b80fe196a329c07f0ca53e4602d8ff88bd7016c2f54f898b7e3e9a2b8c28b0ae13cbe0718f889dfb02147fe4741879240b22f2c05d0bc91cf607690188e770f147f5473984fe3fb239ac08520051cce02e8fae8e5f0144797413d832604f2396c1931fe51cae1e1900c8e5301fc809472585063e6a391c05103dd01be02b806e80d7015c035407180ae01c2036c05700d901ce02b80728aab17042aa45518b8215422a9c5c10aa5153e2e0854e8a9b17042a644758b8611d2238c5c308e111b62e1846c89fb168427e44ff8b4213fa0adc08102b507fe02d81fe812f01fc04b422f810608ba0aec08102b9057e040815e868701741a1409380fe024a1c5c0850715080e02d8202840f016c103420180b60802102c05b04090e260428388812b01fc04a409980fe0262161c5a505850b062d282c0858b169416244278b46109a215c5a3085510a62d18428884b168c21242bf8b4a0afa1c6c085071917562df85d488e7170c239446f8b8611ba390c5c31df9108e2d184228baf16fc2eb45db8b7e176a118c083046114062d0850089f3168427c44fb8b4213ea38fc0611f211b8e39586e28c571cac31547058e561c1238dc7350e6519c639a86708c7f1cd431f40158e520052328c7290ca1186639486188dfb1cb47fd45e38e5a178a35ec72d0e351a9639686bc8d471a94351468f8d4a1a3a33bc6a50ced191e35286468c5f1a9431746fb8dfa1bea377c6fd0ddd1b9637e86e48dbb1bf436e46bb8dfa1aea322c6fd0c891c5e39287168d931c9436447078e4a1c1a2cdc7410b351c463a087108d331a6439146d38d321b4a356c6990d591bce37987208e1f1bcc38746f18e3e1bc2327c71f0c9d179e39785e68d531cbc35445c98e7a172239bc73b0b911cce39985c88e4f1ce42e445e98e6e17222cdc7270b3500562f480148bcf179c00a45e38bc60052829c19b050a0bf2814c05b20513e0608580591f01412e0c8904a9f9b170c7e645d98b7e176279ec08b1e790e4e0468392815f021c05740ad810e02b21cac08d07290e660468398841f018c1074237811608da03dc05f00f502ae04380aa8153021c054413f80c204fa03bc05f00ed3be60448ef882db02240b64f1980963c6278ec0fd1e3941461508fb2a09f15942e8504d82a606fa825c081020e05c40ad46758e4a19d27d5c0eb1f55)) (q (ReplayFast.packedGroup 6 0x1e0624784ca8ed7004c002902e81a3097c3dc80d11cd21d8c1c080d500c21dac25b8c928ed7018c0308021002e47bc0a68461026a2fcc5f1821b0f01097e3dc8e6901861d8c1c080d300c6018402f8021002e1f1c5568a9b152e47bc23081350f0229ec10c82150ed62a7454c82b304be3efc0c647c781a2035402f87c7096e2b1a3e3c7b91cd2030c3b1838101a6018c02f8021002e47bc0a08461026a2a4c541878104320ae454247b981a21fac06a84b70f711e5e0ef81e503c21f1c8f08796a3e30bbc8f851fd86721aa42fb51978ac2465a8cfc35f19a52a26544835306be316a544c05f15160d1c54450b780c2017c8fe4e6980c20e043e285b300c60b523fbc35306be3a023e2c2d9233d1ee602f87ad1dc20dac59647ad86a60d445a3478986a63a4a3acc5670ba10e067a887ad0f121d643f583e300be1e443dc838123de48046c247b98ec6030c0698017004632c410982170f8a07d42a191ef057235223d6c75900be48045a047898eb21fac7a887890ec6017c56287ef03761ee23c4c76300c20d4c66e8761828e35ca3adc40908451d663c88f510fd60f8c031805f002e008c3ad875907021fdc0f2854303ea39a468f8789098e1d823acc75908a21eb23fbc3e300be0e042a187f69cd3079406180d30572018402f8e69159e32640a587629cd3018402f82171b272a6421d8ad4992f10ec64b4d37863a42da676c06300be2b9c659cd93043a37ca5f8c21104262c0a3f5d20117e11f16030805f19422b640a38d288f13005c01181f519621f1422887890f5a07943f54cb180c6018402f8aeb1962051c69b47c580c6018402f8acb0296325a3adc75b08a2114c3e2475b8ec2113c3ad4bf1a4060b645f88cb300c233b477392051b0a051c0318e2b01a61d5c10b8e1fa12639c2659cbf100c2387c6738e69196532e635483369967481403080631966034c64981530eae085c8498cb89cd30b649014e1fa4060b6421d8edb17e248143c880631c3e034c10b90931cd14816030805f16822aac21d8b2ca4072fc49008ea71d26018421d8cc4a403035406884b697e3035406884b717e147f65f391fd150e018402f91ff82822a7a8fec06117ce017c55e4be7a3fa051c0a68be6a3fb3014644c143191147665538141151934e6010801702692fc63b18bf123b216cc02f8d3923ae2cea69cc06300c234e48fe8cb2a3b32fc48ec4d75828e356269cc1471a7236246ba83590f0547f60308cf119be0d6410d87828f031e240dd878097e3034406a84b70ec6118402f80610042005c8fe8aab1926053409a8bf0a3fb034406a84b70ec611848fe80d101aa12dc02f8021002e2b1c0a08135152147f601080170286051c09a8c10a23b447437a51fb8afe14aa8fcc30b23ef1a8c3a451f584222c128f9c017004615942b481f6a23f0bd488f51f182ce061a8f7c7c50eb606ec3da51ed828e05345f651eb8a2a2a0a8f4c219159d479e06980c3057134e6031805f1a722b1c10d8d888ebf1dac3af51e580c2017c65f8b0b028e35428f1c2170426368a8f0c5670a19477e02f8b0b23bb084c6dd51db842e391a8eccea323af03540618402a3ab048488c51d386ee01ea85dc1952175474613e8f90a39f179410051cd8b3a07728e5c23723930bb417151bd834a04fa7b3c0e7033a05d423590671ece46f28e3c1c7238b0a2c100505987ce41643674d4b808e197269dcd4b042e34ea8e1c29704aa0ada8e0c0c9237f031c2c151bd820e05d40ae51bb850203947d051b9815246de17785d0a36b11ac0af4fc384f63f0a3d7c3250b3d1a6614182068cbb03d403b42a980ba1464042854b03960aa410086990cb90aa6154822f0cda1a6634c857485530aa43d78574a3671c5c3765121827e0b5a3d5c2eb22411dc63b887ab1022048445a47ab823a048c42f47719076227408f89848ebf1d4c3af81230eb11dae3d5876b02421dc23d5c11f023a1eaa316c063041e00a406e417d8c5a05f28d8c04900f146be2a285b4a35b118421751058662441421385950b3213fc8c482c0a20b1b6c36f87070d1e44128d5c3312353137c27c5111891e44428d3c5cf0312061c02680aca33713948cd51a5890e127c23651a395c646866fe834d1bfd467e2ef85b69ee73dcc037519d892e047c8bf519b8a7e14128ccc2411749465e0f18500a32b02340448482a32744e4265519187e6136a8c7c3871de92fd66028bf502e62d6a8c6c087011609cc136856722d5462e27d91898e0e1a2a3d7c6f31f711e2e3d781e103ce1e2a3d7c77f03c61eba8c3c4df09f5461622b9183881610928c0c135031545fe204844d084945f61c38552a2f710948bcc2c122ef1a3c36f5175810e02240c45173803200a40f7451d8a3a167a8b8c7270e0e13e28b7c27322db033406082b8a2d7006401481f4a2d3435c2a747a7900215743d3516784c60ada8b2c49f08dd439687285e8a2c74404211516182ea2e428afc29703ae083a8aecfef1eeb3dd433d515b8522454a123c5a50d0e1c6c12382c48e7f16fc2ae856f0e7d45660ed859ea2af167c0ed82e6a2ab020c13d8fb8a2a707441075151a2060bd4055514f896e45360628400a29703fc200514980b6071c2f15147810a0f2c37e514581ee094c05651438b4e175a8a0c4df09fd31161d1839f16bd30f661e8c450a9630ca89fc46b0711) (ReplayFast.packedGroup 6 0x2e847d582eb05da2f5a8f9c4bb1956073c0a680e917a206fa5ebc2b317712f460e78cab0ebe05dc5e08bd106c60d945eacbd50b662f5a3afc16f23e6046c1a28e21086a1d7a8f9c0c302de005c17680a8a3bf1304068506982ee41a28ebc0830396179a834c0e301293d9e0218f669c63188409e4cab80be018455181cf15822a2e0a087628f5300f407187a88ec31414329c59d0865073e1a280d50186073c201865300be1d845858b09068e2c3a3b0c65323e6017c3b08b1d16520d7459747619cc62c9c1a38b3c839f194c0e787611515319e16f8ab29517017c5858061087e2a7a3b0c6530ec2017c6558c67151538862698cf90ba132ae3b08653039e10fc6554cf981aa030c1d983fe9957018402f8c6195420d2c2d98aac97d70c5484946538ec2018c5f58cab06ca194c6ff85b31c41194e655803b06ca2fac3b081cf0ca633e471884bb09a641a40cb91d7189617449038061197e03a400b802302de0bd463081ef23bd475e2d98c6718d5459e10b8f76a0d3008400b8c0b23ae1742718c59b19f332ac1b2835f17d61d8474785b31db931860a3906900d5194e8b38cab00760d7c5f581cf068a035406980c300c201540118cf9197e31840d083ff1d1a35441ce856907660f2c0748237178238c41418653047a0adc723516799560d945f5806123e633846bb814701a6030c3ab8217042639ac8b38ddea3e716cc3b04cd58482025a655cbeb1aca018466981470ec5327e272850497d701841a68beb1a761d841ac834d039e10fc645c0610b6633625f5d20506a60d340e78761068a10fc06a80c300c60184010801719aa2fac65584030976134c64580e9032e04bc0b781bf0c9a0bbc2fc85d11fea47cc64f5205868a0d341a980d50186018490283ff19a9481621f81cea113479c18ac3152111480e18891e69dbf1a3c162476180c23b7c3b0834d06ae335c0e7843f0ec33b7c030876119ba0d8c66947619dbe1d8c0a587609dbf073c030805f1dbe2cac21f8aa89dbf3b7c0e7435586aa0d8458e4edf80c2017c21b8439154531a66348ec506da3b22634c36306ca3b7a3bdc34d06b20d5c76941cf81a231a43bd85dd039e480c26d8345069a0d5c2ee831381aa034c0618e8721260c4c1ff520398d21dec0e78357069a018c0308d6919ae385439690b2a403072c7c851f58ac2079c16291890a013e8e1ab834d1cdb0d4c76541cf98d21dec0e78e6d06c60da47614e6d9db20d7c762479785063e8a0e7c77b18d201843cb8cdd01a2073c6b9814701d2018c70e8e910bba480406980231d8a00ec7368ff500d6376c10b8723218642d42b3920d0ba139b60308cdd1ae6064c0a380e900c6387406985fb0c9e070c18390930e5a399a3cbc7970ef60d8c0688c690bba0d1406a80d301860ffc6b28e6d216a424c189c3131e020ada736c06119a6018c3968e129c3f0a8c10b8cec8bc31784069835306ae387c26891e71cd9387e70f8ee699cb01842688ce51af91dee634805f0ef647d45958b2906b62c728fac05f23ea2ce41a38b22a3eb017c56fc34f06922c823bdcc6900c2017c3bd8b0b153e10ec588477b868a0354061877b07fd2b365978349164d1dee06881cf18d24814901839d09a20d1406980c300c2017c02a80230ef62cac5548ac515b22c8c0c9804523ea1744630856907662cd415b823714f20f245818adf01c62b3432951f580be2b640318aeb01a648349048b028ef7480c26880d300be47d456a877b1e26482c57f920d8626424a905c06300be2b9c904c2110f211dee02f8ad500c62b9c06980c3004615a41d982b7046e29cc57f8acd04221dea8fac34501a6030c031806100be0d241aa8ae515422afc5698b27038e064c8fa85d118c215942b483b3163e151415b8a71010a0f242878afd01c6474610891d0a40f008400b812ea407008400b802323e61c8c9018f1295bf018c02f827d04f62b7a901c2f5025d2b3611e8241159947d6010801723af0bbc097518381a6030c15b506196660e9453b4eb582ce0b8a731c35123e934e6244918298f316cc5974c6981a2073c633c45f1a71318606a80c3075e0ffa62fcd6506a6359a62dceb5212e398a544ce85099e3a220e7c1cf18b62a246324c5b80be073c5458c690b36133c633836318b5166e1a291d6839f0d1406a80c3039e0d4c1ac83570b3631e463a906118f9166e0e783450b36475c1a6835318b9166e0e7834d06ae0d4c630859b152331342d98c708b37133c62f41cf80be2a44068805f00c229ec21d8a8f099e2a2454641cd839e07342cd5201897603428fac34b164147be26f855909f52bb68fa8aeca3cb13942854f2f81023cba836c6bf0ca940be1448f7699cb1cb46724fbf8d0e0b12734c193169934ee65e81471a9d33e67478c93869a3a123d4c1770f512dfe5bf8cf902ea2e2a5bfc17702e22dfa5f1c61d0cf52b1e0308c8d0286302a557c569014e0ef253ed025071129b6190838894d71a1c15f47eb8f7229fc533817314f91ee63dc8a6d02ea2aba3dcc17702e229aa3dac1e70ac214023d4c09520da049a3cbd1e50ec51e0e1a9834716110e063fb8b0a81a30e0406885b304bf018c03082d481a339a43b1838100c61ee412f80d1028e050c3f584610f6a1ea43c18797058a1a1c34e830f0546088c69d47eb87021fac1f1805f06fa11923e3c6d70dee))) (q (q (ReplayFast.packedGroup 6 0x158488d4227844e446c3818660825310840944c618056006c0fa42038ed6080a62fc147205d316e0758bd697d70f7481d4bd78ed6473a34cc1cb0d312f56028813697a70ccc8a04bd197a2291c2af8a0897a3156c2ac8a028c3f187c8b08cfa978321d442c833310c52ee61a982fc976f13942924b8b81f60ae25c1c2e704a23cda58cc05f01ea3c8a32ec04706ea1972578c3731a952b1e0e3828903fd2a2e07a90b09513012478f489d881e1202445c4ed0061220618f839f07111fde0eb8f3c8ebf32cc10b875e8ea301141ae84f506711d2e1ed847b096919a6334874b111e0794449474b83c2078c44e46699102222c0f388828af7023403081d90b3e0c9401845798af2036c2bd44f98b3a0764269c291041d12867f2815e867f09fc0798f1686530f0c18e835b07560104073844d08a20cdc87183e6864f03ec8e942678abe13e20e7c5192389015603081cf00aa099c1938357069a335a193c06100be2aa41a48aa0862705dc19341cf80aa0ca413381cf06b20d3464541cf80c2017c02a826718c20ca209ec34b154101561338751069a01543348c5e80ab099c3a581cf0ea2050c133834d027a041419480d300c6015425d84d3099e1fdc0748a891c2e0c4c250833e951310fc13347f7887e35aa3a8c13d039e0ca4133876302821d423bac34716751d4602f85b30ea20d2c55f47538912102c211475180be2b223a5c43f01a119a654581ce8c97071c8e84621a2721332303c4cf2135178623d816c89a3134c2e8433f8326041419f86210c9a06fc0e18177060e424c5db44a18976064c07480d30186005c19f86210c4619342fd81bf03863fd40b7830701520ae41348da6867f10fc8538c5a8627064c0748fab042e09f42fa85f91efe0d0419f90c8827b1284133813d06a60d5c18980631c4e10fc77384db04ce0d4c1ab8ce50bc10c4e25081cf027a050c133843f0c0e13443a5834d06ae0d140318055067e38541898d69216603a40c987528c3f05dc0b88b828c0f099c1ab834d1da112861a280d50186100c1338fa3027b04f421d8266827b099c19f84a100be073c562832904ce1d2c0c9805f00c62bac08280d30186015409e861f0c0e3e3407180ef14f22c0c591831d0086475c57b8253056d181e031805f15d609f41448b0324062c622cdc6fb0d41128602f81cf02822b12194c1cf023642dc194805f09422c3c13383c3039e018454f8055157a1d2c0788bd11c62017c0308a9f0326018c57180550c9a3e840df8289050605c45838c6715e112861a280d50186100c02f806106522a7c133843b162210fc2678b128653099c1a9834d06ae01847438cbd065210fc544432984ce0d341a9859b1d090c9e120809285fb0bf41af83651db90bf6761836b1d91099e65581cf094235441948d4505fa460c133908885fb0184646810500c634cc08d8ac7006e01545c5807f01c20bf430386050126025411c8beb1a4a3fd40e385f7064e179a303c061191a041408d8ac70c42429c6af90971aca0d7c6b842fd971603840308c8d020a018c699811b158e00dc06980c316fe192c6af819f0512429c7bb862504260c6469282fd060e0acc11c82510c0e34f2325c0d301860c4416f8d3d1fce181e0318d3303960a0c070807f00aa08b4334866b002a181c3948327864e3592194c1cf00c21284646810500c634cc08d8cab158e3eac13e85f50cca18748538d5f0652192c5c58b7f05be44c469e464b839e32ac250832902de046c56380631a663eac2fe868104fa085c07580c3002e40c4054432980c23234082811b158e018c6998fab0bea17dc7b78fa901d600dc02a81270c9635c46b2832d065202548eb8b8b1a7a3f546929149010a1d441d88d6e8c970f8c1af8c5e894332ac030864b0eea1fdc2508193233e336a250ccab039e053403180611772386c66d8e651f56085c13e874f09412ee665581cf029a03a4031835f17a206fc32685f91cbe3eac70947f799562f045dc87f697a312ec8ef4bb9839e32ac3ba8bc106d60da45dc806119ba16cc6704bc18eea192c65581cf00c2336c5dcc10523ce0c1c7e444a18326053407480550bea17ec37e864f037e12ec25080d08eeb192c65581cf029a03a4061806300c2005c0b7817702e22ee470d8cdb17a634640c980a904721dd443082531bb238ec7fa81c70506403a3bac06119b6018c70d8e650eea459a5dcccab00c20d7c6698cab06be018c70981cf02de32ac1b5836902ee2ee45ea8bc0977332ac0618017015602a42b48bb921121fda5dcc35f0e5a397a3bac27d05120a0c72b82df1c5d1d4e7d5827d1ec5192e030864b032606440ca8c81199a0b6c325819300c2065c66f8cab039e053408d83450b363c4c5e88cf9031a1d4a325c34501aa030c32584028ebf084c6d4464b9956073c0a680e9006e046c061801723e619342fc806b0c961d7c5dc91510eea034c06180170046447c15b81ef19d92ee63af85f9029a03a401b834500c601845dc8cad020a3ff47108e1c97731d7c0a6811b068a03540618fab1c421d4c1ff80d30186447c15b90b48c9732ac0e7814d0236192c0c68bd10ea5192e65581cf029a03a401b864d0bf2192c7d4834501aa030c5eb8bb920560252676ce1f19da3fd46d44beb802e416a5dcc5cf01a6018c5e08ba11f562fac5dc4bd7829a034c061806302ee) (ReplayFast.packedGroup 6 0x17a436c8d32a1631bac8588ce599a63394917c565245d42c63758a3d2162493493d4f098b4a3c22858ca3d0aca28745288c9f05de0e145178a4d093e42c42d386ef0e8e1b9c17b925d85c60b840b0816324b949ee2d283851e1349e450e8a2f1e12294293cc48f090e283a93ac59d06463cdc1cc92738aca142a375ca510dd6103c219811b085e32ac2408a3d02b249cc22388cd24ea191c43d86ff1eb3128c7ac527784820b1293ac8cd02f606d443d527389262332926ca090ac6257a4fac493092222b2375c6eb147a27d451751b9836a464a4fad26d0b4a0e14243924c8dd70e1451e86eb13ea28bc2d28a0912be158c92646eb947a28bc2b28385237210bc2238a51193e118424f8a4d13c2169c1a0840d1dea110c37186eaa3731594012808d0b3a10442858505073603241ea83bd009e02a477b91b905de3ce40c092718b5a10d2937c159140149362e1924ca4db291c2b0895ea4b310cc2b284e9064a289c1cd810f01b20f5492c816ca4d70b341745269809a02a2933cecd1db60d3459d49f58922121c4fa5265836a05ea931c1e5058949862d286410c8e3d042e4859305813fd62498ff493e7124424389f291af079c0f288d6a4bf127c91d525d8fee448292dc7f705c149661de81810865289e17382e3053208da4fcca27090e12444fc4a2793fe122c51342e585ee0b9292bc1e11201462e8c582c4a4ab0c0c170525380a210ca928c15921dd3da62b78ced1ed2450a927c55b2495493639b86ef1de9492e6768f69247549262b0871a91a3079c0f288d0a48f3c9c8d452458de61ad2921c121084949062af833322c548fe382869ea47b1d1c91dc56f0b4e175291cc40b22c527c62448495091e27c291bcb61246b10fc5b448fb83c223ea919c70f0d6946062f48f412301485e90b8708a44b1eac18082d9244923760f288dca463128c2ea48d383ca234a310c1bb0c41429e37d86e50dba16a420484a3214d48be177816709021674916cf370a1548ae3518fcaa2c7168c8b152238b46488c39b522985ee3e22913d123058948963fb82d0a4471b746465179a2f23232910c15902f5487e36f862f02ad25062e0892d1282156c90e4cd385de334a3d7c3230f5d3b7e76f85c8a43b1c9c38b8cec85d70bac09c518183ce0b12499c559126533b6271856f0a99245e2ae855b122d33966728ced19f20bbc0b3918094030bac18082e292af255c2b0855f126d255e4ab8563140124ce2ae855b12653396015802d19c9486e0dc8ffaa4331c24385868f0dba0b0c2cc8428a42f1b742155215882e05ac240521383ca446a908c3d50729483e0478276a4171a3434786dd0b92164421452099faa10a23e3c4a30f8e34ca903c4a323253fe67fc8748a40b0c1417052038b82137c2ac91f39e4e13ea8efc323022e3ca41cd4ffd8f663ff43fc51d787aa10bc208840f073547561ea8402a3a303241cd51cf837206cc43651c59dee10ba8dec12b006146ee252846ca36b16a42528f88a367444c26451ab8b7e18828cfc39b07aa0ef2421c8431145461617881388e2b1c5438291a88b37166c1875183805a007c09a515187ea0372012c02522a1459e2ee85d0a19f156486751618b320afa8a8c0d5073540c6192839a99bf1b74384458999be161c2c48553236611ca66fc73120623d1466f514f834a044c0b651499dea3d1c699514185ee175a784c5bf1e1144e617b81592391446629e8bb6a20306e40bf4c9f8a7a327a87ad10108513c2678490b0a1e716cc55e4ee3894a3b8a873c30505a53b8e1a08ee2a1c73d0416250d78ade277a869cf2106f543262b78a3aa17b15bc50d50b78246048440c50b38ade267a858c40b2349429e2118443068e132284ac12302422022844cf2106f91bd67a286f4a10f007c0fa455589c615bc2aa50738946132a834c3311e75419e0698030a0b70fcc23184d4a0b317644d1504d83da142a818c5c121e5210e0da8842a03310ac807d17705893f262d08fc89ffb16947e44ff5837205ea7f2c55914713f262e085591f913f562cc82c09f93137c8794fc3933615644d04fab81da4162154c27b05513e8e07190729efb066c7be4f3d81ee425232dc05b0cb504a60218128862703bc1894f2381ca3f0a78bc07f23750ac607982b09da303a48264cd587ae453a3a0c0ed0e812f4e2ac8bd297730f8c5dc4b19810e2c6201fc03f19a93b2624791d4991305346444e6380b6475a634c3591cc51dee3bd8c689ccb12248c24e3b833a46d2718c559235538be07390669c4300f485e4475881a11d270fc48721cd385e17790f49bb3039c8434d6f850a08b239dc0f10e751ce607787388e6b0f2439a4733850e1cca440c3c111011d2e0d4874a9ad706a42f04d5f807a41a26a2c559228134f608991bc9a67123c88c4d2581f2454268cc0f920311ca607087288b7b17742de44f98a3e13e223cc1a908f133ee24384910fa133e66668ced015907ce79c81f299db007400f8ce5846e036c1ca4ce18a322f5a66fc59508e5335e0b3848299a7059c1734ccd818e032411b802f072919d63ff86750f6532ce1ef829b01b919d62d28cb30b82155c3d2872700fe020c33a824d03c21e4a659c5c10aae159c3fc90d721a532b60f3824c9957059c44e47c988c6117c3e483330f813236090917e9917172c2dc4c8188be16e2633c53303c6)) (q (ReplayFast.packedGroup 6 0x24c62d28a2513fa102c51147538b7e24c4175853d0ea61c6c39887430e222764672849b247628ea4ecca2513fa28ec1c38cec8ea70bac87744e39482279c51e82ef0aca438c7b4875313b248bc24d84e293b3028c4f385db85de159492c905d0a15138e92c859f05ce0b8c68e840704561fdc17b85430a7a16bc16a90c90276176c3a187450e261b8c2a7858b09c6276422584449b6b15e46da49e7a5321d4c51e85a502ce279c87187370dde05645128a4108161294237529982ce4a643a952a385de401c8d392a1819212da937c71b0e86175267cc71b0dee059c17784c9093606241738cf9090545961ed8394a2530cb479d50ef942643ae24a89fc9d6b0bbc75a4ce582ce339424150cd892227b2511c4a51e1927c62e5850c93cb074c937497d89ca142239fc73f0ade138c89447e783760c3a3a9c2eb14251b264f889e4875b102c19683e5075a1d4c1c386d70fce43aa211c455075b0cb41f28423075a1b2436d494388aa288a48ec91d0ac6156c4a1491d93d61574496442585de102c866842502b243ba48bc91712fa2472866c953219a26041c389a294470cb491c4a0d88163bfa4f3c5c30b82288a4f2c9e70922121c4f249e793ce122c5064a3189ca167a4fdc5c11461254e20591649263254c2ad855d1261254e4fd856312a54a7e2c982bea52313a42739290a53b28742ae8944941f170c2e08a0ea537141428684e903dd028e2b2801f0146467a94cc489144949662748a26a49f04d494a51a5854e0c2a88cc2c724b543c601581349e1300ac20c887c818702240148a26804b030c0124a37827e0b3a012c0d5004a100c1da47e79346127c4c74471870e121c26486f508e10bae177925905d6265c51b8447085e167441b85430fce172c2824837889e114441b4a37a23214bc51b8ee588c21f9c21785cb21e128de1758a37132e493425783fb25264694784897f132226844b983871dc944661758997252612bc88c84610a863bc288cc2eb146e265c92684af07f6493c88c5293894612744c9524f932e14f48d2c97f132226844d2899f093a493a88cc97f132226944b984a507ca3bb2771c991134a25cc4cf90b31dc528de2b28f69146e446420283bb025a4a4c04e842f235a100c2d680d5234a141294bd24d12fe26444d089f913494a561778186a5271594177859d0822142c79b8181233d25f62b1897ca5230bbc0188163144d4a3e02a87caa51b13a40ee528b9a520c246d751a58aca139c8d28087233d1a262d28688a513170c3988f451f994a1e24e8f0ca33f467c1dd527f877603e4201526f851e08da093c1271ee206fa175c2ef05d649662078cab02ce3bd624283db200e12da175c4af05d527e61c382e490fb13a42cf47e788c21e9e2a185b485d71e9c175846994a215744b142eb8f4e11a417589f9146616943f3887d088e10bc203849d08a23c3442d487d88a221f23f3c5a514a21f9c2e187311e8a49bc7e647e78b4a170c3988f45093a3bd48c98387135e06ec42d42eb85d615941dd87e7090e170c2d287370df6127492c47e78146021c7b4856505de1f9c93f524da49a156c2ae8938a50b0f944ea462188b618827eacfd508dd4a0e1f289e0a4fb138c2b7912922851e9e234927d0f4e4a06517855d129d1e9e2ab82ef0ba2446409687a70b8e127c06891a50a0a142c2d681ef085e3ce40e9840702b20b8423782f70dde1d1c2ec527da4fa11a494085bf0b4a27dc248927aa5030bac2b283bb0146021c7b4856505de1f8c93fd1a52232142c0c0905ca4fb11a424385bf0b4a49ee3988efb24b949d629e85baa4bb1bac2ec525985de159420283bb07c61324223842f086a16740c0922c9dcb0f94772524f870e492a234c469148146f60ac82e288d311a451251bba3f2175a8d2c59d09d2139c8de8432947f078415f4469947a0bac23490e30b4a16fc4fe838709161cc47a28a3e88d316942b283bb1ed2438c2344d1d9e6e1432234c5bf193e15e48648a3b094a492c91d87430e3611a468e8181223310d421985ad21e1438e2ae895485d70bbc17583db0e9612d4803c1af05c53da62b291b69e13139429e8f088dd70bdc46042eb85d60e1465586eb1ed228dc1cb83dd2232258c4a7849f1272493c4ae4a3785de159451b85d10a0a16b48eb842f086a0ef40c0927485cb121c1724f6985d63da437542e58b821cc47a287270e2e127c70f91a502b216542c685531f1208ac1724f698aba32ac2e085a5070a230417b8303200e3da43988efb1e8a176480bcef514653da62438a33090e44642ae83851ed228b2375c6eb05d528de2ce92588dd7255465583850dd628da784d119202e14a251fc40d237528de2e085a50aba1cc47a287270e2e28945208ced147613942cf840723751bae2ae83850dd52306177925c902b438c33946eb99562894520848b13fa159464f8a3b094a492a175d2250dd60bac7848a1d102a2302518c5bf0b8628c240ac81514a249ec46648c1a4da16944a98a3f118228dc2df849702464602877c11b030d3c261c286eb05d649b451e8a1d091e0bbc2d28a511e1216fc0b387311df643bc2ec52398b8648e2858c71b13eb1a7418746d9837249840bf42eba1621bac51e82eb0b4a28744fa924d0db10bae51e90b10dd6159450e8a5105d6233440a927b938e06e43e3c4490f8d1b6640a8a510b7e) (q (ReplayFast.packedGroup 6 0x21a440ac1bb08a2464a1f6c9b51f9a1bbc3a3925c83b702742d081590ea6076c4fd87311e8a3f3451941db890e28ca04ec025102a3cec40a929502360bbc17182f705ce1fdc513802f1e6e1d4c25789fb004a25d47a4842d013a076c8d785cb233e352c1f641db85c60bdc51382e703b61fdc00e8f3713f620dc0648f2107db263c1f6481585de289c17381db0b3e009478480250ea612bc17782e305ee4a54513802f00561064216809d0b42253440a811b05ce08ac79b89fb141a46bc2e5919f011e09342ec883b0e861d24351871b1e96121c4174a0d804a1d4c25782ef05c60bdc94a8a27005e00ac20c842d013a16844a6881502360b9c11591af0b96467c047824d12c520562bc8fc31dc620524a6c5a1252a046c1778a2705ce076c3fb822b0056007479b8753095e14a4297807907da20dc06c813f05aa06242d7808f0ba2155c126895f11b6253c0f28a3e9247137c2a7483b91a2248c492844f094a379241bd0050a590fb641b929316823794715821311c9027694a875305de289c017802b083210b408d82e305ee0b9c11589fb004a405c04e83ed076a0edc2ab85cb011e16d47ae852f129a20ec4c7c5a5131e128c5068487145128362d28f890b1e1a224c7c9c310ee256c5158a0d121520ee257883b2526263c2288a64929b27ec2d0898f049a258c2ec87430e0633944a684870e3533966729186931f15e42579293102a26948598eef1b16131c779409d8ea60bbc513802f05c60b9c0118305013920564fd898f20b2121c2f9424d83ce20541265017805e00741cd91d70192434a7a4d157144d1d4e3a98f4782ce0bbc77a90e89e7749b42ae89589e1315649364e65891e251268ec5c1248d1d4e207875299f3123c9174ced9e8e399240ec1e3103933960f288da8c5f18bc37f4a3f890e480a506c487084527e67a591230581279e8bc8a2693b30f6c258499387da45424c1c52f09f502761cd9137013a0fd41db497b8852337c8d4497983ce253a384c33124711aee38486bb06dd255e2069286926724cc4ab4975944e0b9c015802f083245624b8c5a1240525b666f8500928f17042d18f2717a5245e0c38189109b013409a46c98896113442640259e120092234c3df09610bae34e8fca814705042654025804a11a44cb4025804a11a417580a30aca0bbc2a18d1d0a0a0224948929301a1108e0dd922b0b910bae23482eb13120bbc2d19296875b0f6c1cb42e587aa0e5a012c46905d6108c012853d08d20bac1728f690b5a265c4c489a513420ad42bc90b312e61154739891f12ce0a9c4724025804a0b961728469075a25ea212cf4508dd0eb617582e508d225dc172846912f2168c17586c905ca27ec23483ad08aa245c39887371e8a1b7421249438376464a1d6c46912d10b9623482eb05de265c1ce89170d9227ec4a1839d0d9226241ce8917075a0b944b849439326260c4b685a308aa429c39b44238bbe3da44cb897f122e1b24211897313120eb622a83ac88471b244c9898312da0cb41f2845509463d2479d42e5870e168c20582e5084625d2271c01d21e111a623487c508d2177c7b484e30b4a0bac2a1853d1286339424d894713b2124492685c10e361d0c4f3844919f20f944f1923b13bd279e510923b143527662489283249a294450e89e10b7e115467c49478b4a493450485c1141627b4503923b091e17ca4a1c2eb0bbe3da436485430a7a0bbc92685a513f61c6c3a18947128616944f389d913aa27e44f149d988aa27624f3ca2113f228424ecc3e50b4a1724347871b0dee13244ec832d2472458c4a788ff0b3228fa4ecc4a31441250e50e89e1128628ba4a3ca09141627dc92f8a068ea7059c1778752925b113c4e9462187ca274a2edc3e50c4111a678485db125a11a24a0c387202d11a623484e30b4a25044fd924d05d61b2439887110e6e1bbc38d874305de27640ac8fcd146649f45164941814615942ed929a804b0bbc06180a30aca00944a044698bb611a4271492d89ca327c2e585b711820b1c294473f858e0b82234c2eb24f227ec2d282ef08d249344ec873702b21cfa234c2ef0aca34740ac80a301860bac49684692502127c0688941a5221412496d27913f61cdc39fc6ef143a28bc4a98a508bb73c2417585db0d92279c29e84e30b4a0bbc87785c1249a1cdc377873f125a282c5068a32925b493c4a3473f8b821cdc377892d0e7e4a8a496d24f128224b41c3893c8bb7176c177816724b2159491645db9ed216bc2d6854313ce14f427182eb05de176c0ac8cec8bb7028c2ed4ced99da171c94e8469250215744a9849f12ba1bbc91e4ced8b82169494c848f0e6e1bbc67689632547123c4a9894e99db169415a873f1396244c67689e28e7f170424787310e221cdc377873f12a628b294cc5a5245e2514927ca210b821cc4388873f143548be2438a1093cf279c784c2ef02ce496417587530b3d279e784924d09c616941758a1d13ce43be0ac90eea2f30074015924ea1df0bbc92c82eb21dd3c2627182eb1ed216bc50e85ad0a863c22877c2ef144e167c015802f08313c2615a895f138e243c4f08ced854e115472649e793f6123c39b86ef14a2123c4a98a2e926304848bc4753882e289c00e924e89c7290427189e70b4a0bac51e87531262339417792a31a3924c6175893114252766513802f1e11) (ReplayFast.packedGroup 6 0x40d607e805f035e40d2917c08b052e0372842c363074a4212916c4bf032e3b42915c1131ad5185e01b8616a3370c741a48421066d2f960a6814717c932860a38ca0a2ef45dc69948038ace466a3f7c06300c20b6416a40d190061fbc25180d0a4530e741ca522589221c6a6baccc51aea2c4a901c2ef05c5110e2048442a3ff0d347674f279e4e099a8fcc14302822b228f1cae30a322c2a8dec06300c20b5a8dac5670ca6142a8d4c29b22b2472a189c03d06250ac614082b0a157029c855454d8ab21532491c559124546662ac91a8963306bc58c403f81ca00fa710c0e31c4145862b391609f1b01647c64695832a1a527cdc5191f36073a4fac35f007601b22e2c04b1e99091e8cc82458b8a091412389f4a3331c6c2f4869d1e8249dc18751978b424922889c4c922261b9a8c9c04900ed33760a38cdca253125489451918372124c265518f810e02341dd50038ef62c8c8018b42a3170224045907ea30f03d405644e789ce1412833c0cd20cd45e60a681411539458e31985f69f6f3edc018516189d207ac2835157831a06248a8c10f2279448e018816305c53ebe2518fae97cf2f9c55e91ff150d447620884329c5b022404582e69b4317340c64d9f9c5a46646cf4b9d973a08ec1208bae973b2e7411e8da0a1e342642414bd381820334159416582ca2f4a877c4b7090543167218bbd048236da717c0411c5d324601590c497df139c2854aa99552303c547814717dd2aa68698aa9029a3242869c14102862b12864c54b045d429e19183929fc33f8416a505b9622393410b8e04a0b316742425017853a083a804c3910769400e1a58b2a9f8339ec75385d31d553ca620b81651e5245942424f2988fe12041ca81651e513ede09581632529176e24885da9dc73b8c56891e31b1d3d2616a8f3f822a167a79dcee10f5a3bb2791c35106d62c2a771cf231dc53cde14f820e9e4708741088ae29e132c5472882171c113bce05383b89aaf39ec72683091aad3bbe0908c0e90cf128c2528866925b1124496486b893a21aa771cdf123c62bea167c1ad059d38ae4f183e51415362e088859e9a8b04843e34ce5947e37c410d8afa99af122c8da4bd3882e120251fc21904462b8a4d3c97f07ca25ca41fc9a7089620fa4d3c9a708a6210241fc44d107d1c2606184470e11287e0f3918a93f7112c4b9482b889a112c41548c182ce1212255c411233d030e01282ef22ce15ac2ee80c309551c2601282ef22ce15ac2ee84ab91820c1418184ab0e12135a061c0c308be00924f9c0411e45153626f854c91a716fc2e08a1e9077284424589ec8fc7059c48b474583ce234a061c0c313e51a163479160884b1094398446f8b5226dc2ea40c3a44a11bc0618489143a122451089b1128a16a4252840d0d0a274c3f1874503c623f23f1c5a910751a1601284a5128a17742318863118216e44c481e70d09030e4fd8a2f147e009417789fb0bba030c5088a2b129e1f8c4ea85a908122304181830505ee268c26c849b0dce1d140f38990947f28cc4fdc2ef02ce0b8c181830509551c2625c83ef09b511be177802503b627ec51f8a2b0e1216842e1846e8e131c244f14a658bba118c7ad4a3f8b860bbc2d0846f144128ae2ee8a0d88c646424fdc02503b6283446082f706060c1425589fb0bba168451985a908123e248b1849b0662416c4ea4a0d91820c0c1828a1109570bbc061802502ce289c79f802301ba0e3c2558cd6940b0cbc29b919693e70bbc012856b22cd268e1fb83ef01b911be252846e929b1674294488b89d6222a3a2c5590e861d1438186e3230e268c6a246858b52103417b82c70dce27cc3a286850d361b8c162894d061911be2068737236a1bbc17b91bd08dd27ce3708efb081a129422286e7139304ec7e049b79f6e111241bc8371f9926be078860a93470d2c221498f881e3d1a4c6c333242e2f4a4bacfc507cd258607983e892af1a9430047158e2a248a3a4c3330662273204ec3d70961009604e80250e9228e23a9d25b05a11d26912809d0ea6230417b89bb144a29044cb895503ce16a420684a50dce1d0c3a287490d0e1b8c351886f061a0b144ab894d828211124a0ca250912284a497c4a513fd23d6046900891bb4324520424b83ce092a04ed225013920de0ac81868cef0144801424b91ba248204ec753004a027412589f3126627ec33b883724f616944cd4837940a29244ce840d093a169478646779456128c2d4898d0b4a20da125c025013a1d4c47a893313f60bbc4a6892f0496121c2d0927a8497121c2d089fb0e623d14125918f12c1092e24385a113f61cc47a285c90cee25044d181e71f9a0564173891104560a9c125492f9266253424389750b4227ec49749758b4227ec4ba494d8b420bbc4a6849f090e16842d48f8924a24a2247ac025013a1d4c4fd89b5146623d424885a1125f24cc93d48f5925e230417b88f50bb20a9c8fc4975890e216c24e881492af053c162494d935e26dc4ab89c8813b00940ed809c8b1b123c0908ede83b749b42ae855912b1027604e81590ea627ec01281db0b1a128c51485a91f9a1bbc3a3883b8dd61b9a2c6ca2b1f9a121c37787370b4a26721f6d11d0995076e0ed85a1013a05643a983ed0b1a121c43481bb11820bdc417cff90bb116364fd87311e8a128c41787210b1a20de91488c0905f))))) (q (q (q (ReplayFast.packedGroup 6 0x48c4134ae19a762c22565cacb18da0e945b24acb87560e7c5b14aab863a44aa552c3c3098e0d3c1f54105820a3e323b4c0830ed12a86026813694fb0e7c92348eb8516086c81048899f8a0fa2442c8851b8638241098b14910b221410d821515a122166c7822115c520066728f088ffb1ff40dd81b511091ff647581b311111e2e25a878b01b904f65768801027a1ff45768801027a2b3a539c20f05ad29a607e919291bf237c46888ec90032bb410f8221042a2b823fec2191595166e0dd859b09951fd61a98347164d1f1607d807a8f732cec1ac8eda8f6315fc5db47a383661cdc322817a8c3f187c5fd478b819e032c046808921dd1dce2e691748ed30a147c642fd847e08f460d42b38ad23c3a117c493243507be297835905f904d609a80cd018208bc3b981ef057246320f7c795045e030406682b30442088c02b808d010e01f400c808b005202240f787691b4636ac67f8da9172a367410782cb058e0f24190835901c2143c64c8da50686066414285ec8ee71e54117852f0b9a1dcc2db477f8366047460147738f1a022c0448769058e0ba23b4c0cd0182006401482b303de04f2117c52f0f8904f610d82230442363209ac77300520334107877f027a021c0138019011214bc0fb822f247a33dc09a87fd030a1e2c3b4422f83ee033c066857d045e1e862b2918e845f00a4066820f019e030420087fd045e1e84577422f81161e8c0468c09010e144c288822e8f471e8c28985111bd91e8e71f85151bdd1e8628a8b308f1b022c0448f2a8f17021c04487b923d61db23bfc0cd018214bc3e282b88ee704f42978773003200a429781ef12f91df624a92228ee71394927476d96fe2fe23b4c7690ee614d43b646c196a613d45af413d827a07de06080191e4104f609e8a73019a0064045802901123cac0fb86c10a2a1df43d0878b041e2b2a3beca730a2a006401481f7027a14cc0668029041e1dfc3be81e715951b0600c80290116022479581f70f56033406087f50f621e8c0f3820f0f1a0acc8f48aca827b29a45e9813d14e60234360880114fa10fc59b4a7d94fa152c21f8b4894fb022c57c4a69811a022429784850b3a1494360c0cf019a15fa09ec50f14e60234043813d0d8229a45528bd308ce2a8419083c906960e9453e83428d834aac29786c0952b05cc0df46c1819e032c046808909720b3482c8528827b04f495580cf019a14bc16691fa827b143c539808d01122a545558aa508d60f3c19092b107121b047cf813d06854ac60468aa5010e29a41d28aa0a55f3e7c1a152ad819e032c25b52ab8112022c1744af9887e2be25e9c0cf019612e2539c087019a030400c808b005214bc3e281f515aa29cc579c2b904d929ce0438a7301162bcc11f8bd30efa087c57f525788c210d2329c65324e54136176825305260b9c0d380dc895712ac8d64a6b8ace41324cac4e903d649ca273c56721b2029c55790ab23ae26548cf85ad09cd2656053895185da059c0c4491b94d6165c27e48e391c626540f1891a91af235c92b8950a553165c15f52a783c6246293cc3b101f249e2100c27d04014a967d48d5ea3371abc353500781da27d268ec5591a39388e0d784d690d7010c8cd486790ce21ac4384e1b864611dc1cd4df985a20b540d58f49027d37ce11a8f2a9b37159c2834ba18352401a576cba115da2b725d0cba1042e084c6d94ba19b3608746fc422f9c36388c6f9822f17412a8e02b805900ba2a8a7c9c30904fe3e4a951c5cf03114a6e17782e0a533074486149b7881216a42ec84a3089226da093c1050326049a8c3c047230d4a4e027910299eb095415a48398b46169441c4b7ba52633d45bd4f2d8482039479652978aca1432949c17716f533861e88ce0a3fb00ec18f83a523fa03840374ed7832a03c430a4e519dae370c72882111c113b5e76b821f042a37c276bcda30432363a712c32f04cd38662d184970e3533de2ee845f0b6930266048e190a223892604c5150a263b5a5c4cc0902ea05c45c44c0996fa05dc67b4bf997f22d825fdcb6717f605cc6074bf797ee05cc6044bf9981605cc5fc4f9b96be2d545b083d1038e0c741a48f9a96f72e1c0b88b7a99eb05d467a4cfd98262dac0b98bfc996f05dc0ba8cfc8cff00e403641c18382193c33f4ca19942054c0a38cb699434a4c54e4a999532054c650529382922c0a54ccad902922a62948c03501254a260ea90c2a50f042c0ae528183ae1484107527b88ce05b293cc3d507fd49de19083c9068549b601a806ca2f3031406c83fe97cb2f948bc8a8496f3020c0408b78a4bf05045ad525d838e080292cc3ab1abe1d44304c6ad0c11427e07e909ea4a3012c0fa81ef249f159c282524981fa0dd42018d4b07f60f541dd50cb8bba136a832c0f120c93e4607d8fa4937b012409a48c5a1960d0c00680131f21206640c89bd108e06d44534819903223140d98870903306ec0dc8818a48b0a548088f14a0eb0d3c83a4575a48a15d287ec49d21f9491e1e083e8864b16742408485064a459290fd21f085544261d89108a47b177423185b4a47711ac6814c5b84fa316a362c55b11ed18061198024845f152c14083cd0746180411e8007000a0e2c117866b0d8918061d1823d0a960a0407980970c021994118460f80ae183a8b1c037020e05c4074815d22c601b291cc39f0ea1) (ReplayFast.packedGroup 6 0x3c545b64ac780ea2d540c780d7205e2b1c81480eb16a62d5c5ac905784a24272309c6131a7703a45a846138c2601d45aa821b031e2d8428a8359118a0a240d3c1a716b9317e5a881471699184e03a8b55043602d430992c116d1184e03a8b55031e06b40d78b4d16ba317c5a8453981de2d420d3c1ab035e48d45a6407597f2069c5a680c516a201d495c8d3a80eb184c5b68075018a2dac5b085110a7234ec5a8861316da2d3471f8b5901de4adc9234d3b8c262db45a68d3b16c1208e1ab8b608c272d3403a80c501ae184c10788230a1e14845b085391fd34aec533453996d62d34790807b16a2012c1a2814916be1b045b3909f063a2d941e185388c27031400e8f21034f2d445a68a67028e069c5b6915d1fd1069e5338147257a069c01c92b516a5069e0a3807501d2063c0d3806b00123dd20d3c8eb00ae01d40c780e91f023e145a7828d034e2d7203acbfb00ea299c95d861280eb01d45a880c520ae14845b68b611a764ae60a4807b06ee2d9a69dc0c516a234ec07892b716ba06bc91a505782762dac71f8b59043e415c5a94075818a035c03a820e8c27035c533861322a62d4c7e292b91699184e9618b6b14ce015c0c7850f0a422db45b083d125722d340d581a5035a2d745a78b6916a20a342e9808101d2184a95cd2b116d206bc95c8b50a58b0a3492352c396b60b2c961482381ae083c2908b6b16c2031441192c525972da4964cbf9258f10fc5a652c5835a4b0e5a6915d16a1208e5b58f21009625f43608822a5830f3c5b04fe99fd22daa475c8eb257f2d9c0a98b5091d723ac784cb6b0b662d6a475cb5b257a23ac5aa92bb1e114af61e88b6091d7086c145818f16a203a48fd88eaa577051c5a852b9a2ba2dac53380e916ba3fa45b68b61256f063c14683d1087e2da40d48b4f226a02047c652b5a2ba2dac53380e901ae454c5b0850f0a422db41e88d3716bd457653380e9031e2d8421f8b69035244d48ae52b3969e06a491b52b1887e2d82955c251056d45768ae8b5ea5033c84533525d826a48cc923cbd316b948e65fc8e3ea46709fc1468b5916da03fc1ec901a84070d6410d8515040538fe07d8f21169a2dac00f803300961b049198b5f16d62d941ae80fb16c20f0c18e8e3f0d621aa419c839d1596459491a5233a13e13e65b3843b16c103b627c83c301da0d4c91c8f0f246548e602e85f50bf21abc1a1850f22be2d5c166859f16ba409c0d1819b16d22d3c94d8478a4670d4c07683c300ba339469e8b4f0102486c287852106862db47cf82cd16ba0a340cd8fa0a437456c7e28b529f370f0418f838a954b2d44078834506ee2d9c5af8f9b154a480618e80f10786017436786d31f3e0d0c287915f16ae020c143918f0c2947ee1b28b5ea3d70c7c91c51e9842649728c7c193169a06541668b5ca31b03fc5b2915516c22d4407d8a67028e064c041805701fe2d9406f8353087e19fc5b485f50bf21bf4813828716ba41bc5b6515587862d82895cbd316a901de00c808d018204d45b18b6b00ee0dd45b28d9d16c143be02f80fb01b941665ab904984a20ad281ac19504fe1bf2813c083050a3e82810c27d05062d648138b56a0030f6426784b69f8b084c7b9cb5b05962d52787c03b16bd3c261658b4c9c7f0d0c895850f0a2a2db45aa80751e6d367638e8e3f1b3a2d6271fce3f16d203ec1938f2116ce006c21d8e6d9fb62d3271fc437064e2d9a6cec3c101e201740428ded1b3a2da40cb90009b3b36740c98191169a37be69e8b4e9b3b37b402e8085078203c430686bf0dfa1b2c6ce80f1154a2d9a6cec37716c2367425d807b16be0314064909b110137b613c827b04fa0a045ab8b5525022db26d5c27d0786017407983df07ba2da45b1808516a2065c26086fd1b3b1b2c38e83c3188b31141f342ad96b20874079828122be0ab411d8b569b1b0c445ad48d996ae2d4c5ac826d0476087c46c4961879e25845b44d3b96ca33fe1ba807a99cb03b403745398a720d0a604c0f307d51c761a38b5e8de7182c5aa80f30e3a3e7c37983d100ba2fd4287915f22a62d5c14e915516ba067c5fdcb4d17f30b2c5ad4bf58d7a1caa29cd2330a712f7e1ed8e1a97a70b1c5ad4b7f810648025bdc083010a2d5c5b183d5226d2d2610c8211042e2dac5a98a670c163c745b2460b8a320f44079800d16d62cdc5338f3116ce2d44552834f0c161b3a59bc0f30516085c598c35319c12be61a68b5e92c30f241e18b6316ca023481a48eb8a26002c475470f85922d6a005c00100163dca20cc47708311a0e177818c8c173e7c19fc6bd06850ac65ae82cd16990abe8af8b56801b0a0407983c300ba0d44341870f056208645ad8b55058e2d445ae8195055e44ac18d800d06420cfc3058b6309820e7457c42af8d061c3c1588b5b16a208645aa82c716ba06540798281055e08e41e1805d1f3e3e8404187f716ad1c3e387821916b62d541638b5106122d72387c5110a770d441e186bd06861ad4387853a8d7b0c745af46838a220d4414080f3078619f433c86831f3e1af4369912b0aee25841f5831b0642128c1ce8b6315f345945b44aef842a3cd45a941c1a0920c240ca81c095db0bd404d818c923324647368b2292330d1c1a68b38911f2dec5fa482d829605440a98bde900f201c41688910242223a416c11d023e2462403c82d100e)) (q (ReplayFast.packedGroup 6 0x6445a8419ba12e2d6a05ac0b50e1e2d7205ac113169e040c05a84a90c6e066c1ef83dd0afa2da20cdc4a90c6e02d40db8113169e0bdc5fc8b55022a009c01585830a1e14745b08b6b0cb2398c0cd82af020600b45bf86c382be0f24233839b16c5196603a821904362d648778a668b07160c05a457d9c762d8a254c0b5036e044c5a7819b17f22d5402d8081055e02fc8aa80b502262d3c0cd8081055e2fe45aa805b036e02fc013802100ea0efc06e92c116d2196417b802b16ca40dc07e8b5914ce085c2be850f0f2e398a0dbc021004e01d406f818f01ba0f645b240b582262d3c0cd82f702060084013802b00ea2db47ee80df031e03745b283d707aa2d845b48b630ba611ac05a86c30e6a398a05ac18f16ca0f5c5b483d516c611ac05a86370de2057425481b716a13f765b692bd16c22fe45aa851900b6044c5a78081055e066c7dc8f6b05ee00ac34c8e63a3962d5a31dc02b041d0abe31d82af258a2db2157ce6307be2d845b492c70c76044c08a82cd16ba46a41574e6384f218ec0158e631daf083c291859e9cc701d408a8417169a2d8421f84b916d11fde8e487f705d118ee13c8b5505162db42bf8b5505162db41ee8b6307be2da40108e6316ca0a0c5ab828916ba040c16f8b4f08d638ec31d86c711022d7a731c28b16da01d41ec90208c4f105c2cf42b1827e2d320d1c1a103460ac230ec1971fb90abe1428b568023067c2fc8059031e409c5ab85f50d5e04ec00480110dfa0a2413f8b5516b20abc5338e6322bd0abe8af85211c7d001e0cf8059031e051c00385f50bf21abc30e867b00222d841e1872b204e143c1574007831e069a001c19f000e000c01c867b16a6189c8ad86b71cc7143c3958b609c372d746f7c19f169a066c6f749f580ea04fa116c5f50d5e0d1484b8b5d16c22d7c144831d0af62d5c0e5822d052a2db41e88519068508b62bd8b570bea199484e8239045915ee147905681db2d841a280ed0a322d54900873a81db2d8418e83c3068a0d0c7cf86cf0e75014e5af8b61063a0f0c02e808d068a063c03a83db13ea2db45a8805300be03ec877901b20460a4c5aa8b5716ba14640ca92af204d014e04683db13ea2db45a88b6116be0d141f1807514ce0df4076850f0a322d548ad829120362d4c029915f041e2d5c015918d1c3615ec5a640ed863a0f0c02e818f1a6e0d0c0a386b716b62d340768d3d16aa0b245a7828b16ba020476b49f587b62d845af834507c601d414a90ef06fa2d4403a83db052a43bc53383c3031e27d42878d37028e2d347ed81150a3927d601d831d078601740c78beb20de2d5c5ae8083032a0a143078fa10c1a17e44fa8147169a486c7ed8b550206398a906c5150b662daa8aec37501fe01ea7d9c2951f654326108821916a63c745b5505596a2411e074815300d92bbe5778fc5832e2d42577c353031e0f4402e828701061bf42fa8aef1f8a14645aa915b16a600e4037921b258d3f16041828707a22bbc02e818f1f723dac1a986b3087e2d3490d873316a92bbe0c7835300ea143c359843f169a04fc08a8fc5146231845a9423185220adc11c82b907b623ac5b1900b0d62199c5778b57050e152c1184aef87b62d8c80586b70bfe0d4c0c7825116a600e4180806f16ba3f141468b4d033e1d02563c287219123ae4758b5505220ae416c8b5a91d7143c28c8b6d07be3c5233cc08304763d92312c0fd00f5188e31185fb034d0cfe7d085f9034f27d45af418f81e22d4203acb61034e2d9403a8b5500b6063c06c80d7078619e45a681ab034a2d745a78b51051202040788fa11f3e1894533835311d62db47f8833e91d7069c5b2862514ce0d4c03a8b5500b619e45a68b5101e20f0c0d28b4f0102063c0d58b5d05123e842fc8f9f11d6146403680070685189617f81a716ca0f0c33c8b4d034a2d3c040818f00ea2d5402d8b5101e206ac5ae82891f423e7c0d68b690c4a10dc5b34679834e2d941e1807516aa016c0c7843b16ce2d44078843f16d206bc0d48b5d169e44d414480811f423e347cf814714ce0bfc312c34506ee2dac82a8b5e8ae340145ab41a780ea2d540d38a670ae22dac33c8b5915de18940d38a6706e62d9c5b08437158d19e62b88b6b034e299c5a8807516aa063c10c827d01de19e41a2837316ce2d8428a88c5079e2b1e5b481ad08762d3234bc51516c119e603a8b550ae22dac10c8625834e299c06290390ae22dac3609179252e2422309c37501b2031406b82b72126100c82391788ae3069c533837505ff031403d41a796c2069c3098b6b00ea2d540c780d9018a035c14482ff169a06940d68b4f16d22d4404080e90ae219e45ac8ac70c4a192434b462580ea2d5402d818f0c492b1e18390928cf315c417f8b4d16a203a40d68b690c262dac0c780d9018a0c2433c8697838612ec25f840306e22d9a33cc2ff169a2d4407481a5169e02040d68b6900ea2d54144805b031e1924312d2c10df915c617f8b4d16a203a40d28b4f010206b45b4807516aa0a243098b6b00b6063c47592bf16da2d6c5b083cf0dfa19e42b88b59042e1ce22b8c37122f20364062840301ae483483d856909a10bfe95d807516aa0bfc34b92b285ff01d45aa8289031e036406b86250c460c647b58ac70426085c5a98b59213a424c128830716a22d5c17f80e90106072c34c85710a1e) (ReplayFast.packedGroup 6 0x2d9c0ff90a314cd0abe5b683df16d201740c783bf03a2075c5a98b5704f6068c33c40b580ea0abc80d400796b6134c5ac82910962463c07480630596001c5a68b65016a1da489a903f246d02d607f8075077e02d480d44d3896203a427c8f0f00da134c5af44f98bea1a4485d44d3869a2d82258c14717f50abe5a880ff045b2d94103cb5b000f0b2c1638b4d000e2d720fccb57032a409a0afc1f901fa299c0af8b5916d60f641038b55042e09f429c822d0a1e2d84157831995f22f5a157c01325822da40108e6c845b07e41ec91be840f031c7ca41f987b22dac03a820716d60f64009807503f22d9c1b88403099e2da45b0843f056107e65b5815f16b207e467f8a6704fa016c5a8853907b201d40a9882300e617f43408b5f007608b439c8b5d0eae0374157808903222d3a157c3d900ea03745bd80b51f0908b6150858283f30f6403a81f916aa085c8648a66840f2d540fcc29f0a4218b20afcb6b07b203fc14a90af02be0ffc0e6cb5b01fe424c18a8569056d057e2908b5522ba299c287834506e22d9c5af803b16b6425c5a88b5d208e0a242fa822d1efe47a45a94119802627d208bc197228d040e07f8fb2816b02345b183c916c100861df8075096e133c27c4013805a2d8408c8b4f00260efc1e783c90c4e2da2009c11716aa07345b48b61016a2d3403a843b16ce004c0c7853906322d945ac80db099e0a5414784b116da2d5c28c869920da134a009c0b5169a12a45b080b5169a10ec5b381cd16d207e40108b6d02be0f7c7f880b5169a0abc0818f8d00b23e8432b8f9f022e2d545b080270bd6081c32c8013038e2dac1a18b5300d23cc4533402183f2045c5aa81cd16d204645a78b61016a2d3402c82af004214643038fa10bd63e7c32b8b49040e2d6400981c7207e0d0c5a98b6506a63cd45334607839a2da408c8b4f005a02145b183db0c0d07e60e68b6902322d3c01680db03f20214313cb630c0f11ec1cd41f983f22d64063811716aa02d45a68059055e006c7d086570c0e2db414d863716ad181e5b082af0a322d2410241f9822e2d545b080b5169a01641578295051e2db45ab8519010607e434c4117839a2da408b829716ae0a7c5b68083055e0a445ac8539016a2d3402c829d16ba067c30a86c709a6036c03a84b889a704645a78b6108ce11ec39a8b62822f134c05a8b4d0c0e045c5b686271fd1045e08c8b4f022e00ac76b460789a607345b48319016a2d3415781030c0e299c5a881930c4e2db40af8f8c8c4f04645a7811716c202d4015820f0b3e147c5b58e3f001a2d62303c0b5169a134c0e68b6906320abc08186071f16067c923460796c20d4c0e68b6902322d3c0168075010a00045b1806d07b611ec1c985ff09620e7436984bb07cd134e0e68b69063204645a78b61016a2d3415781030042009c03a8b6507ae2d4406e819301fa299c0a3843b16ce133c258847b16c602147c543198042009c03a80df031e03741eb8b6482bf04645a7802d02bd073605a92b1169906de34990ba82bf02145b183dd02d60e6a08cc1b716ba04645ac815f09a62d5405a8b61169a073404084d316aa02d45a6819902322d6429c86070a1e192c5a98b61055e17ac21d821704322d9c5338f3116d506de08c831916b1046608c8b6d016a2d340cc808116c20abc0818021004e01d414a81b70c4e037487780ff14ce2d445b2814707863e32313c11916da02d45a68b6107be48d20e6c9610399181e5ac831916ba04645b680b5169a2d8421f8441a0de2da218cc15f0a72134c5aa863916c202d45a68021004e01d41df83c301ba2d9407e81cd94ce1cb45a8415f8a7204645b684d316aa02d45a6819916c20abc081802d01b60a8414d8b5d16ae0c643618638823304645ac85390399046608c80db16c2134c5aa80b5169a06640818075051e2d5c21f843b0e6607345b48b670caa063c3198b650c0e057a0e6cb6107a202d45a68199055e020402c86150d6e3ee47b584d316aa14640818f8d0bd6081c5a48013038e2d641a18b53068a01a478c8a6682332d841e884d316aa146405a8159169a06640408059055e040c010802700ea294c52a8119080e189c7dc86151f1a17ac7b586b7087e11045a4820716d22d6400981c7039a40dc1a1865f16ca01a41a882288c4f2d8405a8b4d0042009c03a80df031e03745b283d72469134e01586270c7614e42698b588c770564387863b053a0a445ae863916b118ee313863a8e1f2d8405a8021004e01d41df83d1079e2db45b4829f01ba046420b903c8c4f2f4c31346f19a76299a313c62716d62d8405a8b4d08762d9c2d982d28cd7014c5b14639816a2d3404080590d2a2d42313c0b502b214bc31c8523169a2d8403a843f16d20f7c31384b88c7314942ce81188afb104c21941ff80de001600281fe8953064c5a8400b8436002c2f543198c720c6433586350cae072c6b781ff054e414a05acb61016a15f45b6829f16aa12a414d8b570036031c14a8b590c6f40a410b9280895302d42be8b6d053e2d5402d8113169e0a545ac85390952036c04082af020600b432a86570c661b0c7d0457d816a15f45ac811305260a3c174457d9ee615f45a48b608b071ce45ae457da57a016c29c84a9016a044c5a78081055e3ee43408f6b0afa2d7439c8b508afb0a645ab81cb039e2d82254c113169e))) (q (q (ReplayFast.packedGroup 6 0x63c5af831d02be2db41e8807700a6299c02b83431f3e066c15c8b5d16a20a3c07481f8831f03545b0807700ea2d940c78b63039e2d5c045902320362d541318061169a014c53384a90e820a2410341cf839e08ac3d541cf831e2d8c5b08b65039e3e945aa41cf80ee014c533900b0d62199c0e582830e8240cc5b68e1b158e0a4c7f3418f96c22d941e1805314ce063c06a805700ea023480d8b55039e098c5ab82b920660a4c5b68b5d1c3608c2131c07523ce408a0e7c0d500ea023480d8b5516c201dc0e78b6d0ae20f0c0298a67031e015c5ad831116ba386c81386570d31073e1e1805314ce063c02b828b039e084c5a98b5b06222d445ae81950a562d5c118d0270cae1cca103cd8d16b9073e0298a67031e2cc2076c20716a1035606d80d5056e036c0298a6701da0ae412a826316ae2d4c1098b5516b60c44003cb51000e2d72076c0db0461035603b8b6100a6299c06a8b6501da41ec81983dd16c6402c35b85ff016a00e45a98263034503b61df8b6100a6299c03b80d516ca063c1a985e50ed6036c5b681cf16aa03b45b183db16d22bbc5ab91c304630ae40d1c31516b503b61df8b6100ee014c53380d516ca0d4c0c7876b0bca2db40e78b55070a08c41f040d5801601dc06d80d5019e01d40af903707aa2db415b8b6916c608e484992c916aa03b45a9857b16ae152c39240ed8472471c0e386550cce2b1c8c2825516ad02d61a98ce480ef01dc5aa850f16c214642bc8b6c80ef143c0058b6b0522456c8af807716ca424c15b82f104ea159c2a283711ea101de287915f16ae15e45b68b6100a6299c57788eb16d1002e0298a67026a002c03b8b55016a2d8428880d396da0f7c96540778d2e002e5ad800b237a034c7eb400b826a014c53380750016086c5aa901b077e34ec5af8b611a6e12c45a8400b80ee2db409a805314ce01d40d18b55051603b406e86f105262d7414f8119169a067c95e800a853f014c8fd8a66834704d403a901b077e2d8429d8b6507aa0f5c92e8b6316d2014c533808506b2068c69d86b283b3076410740ed8516014c53383bf01da2d84101c35917ad03b602986f080ef04d403a829501ba01d409a810316ca014c53383dd16c62d8480586b70bfe1ad47b583bf06d6063c03b8b5501da2fe462f806c81db014c7878a6680ef014c1018a6680a713e4287862700a6192c5ac405396c2004c03a805316ca427c5b3843b0561014e31384f90a1e2d840298b6d00ee2dac09a805f00ea0f0c1a880ed053e03741ee84d316c61b3c19092ae8c4f01dc5b580fb16b203f45b28b6106a20f0c27c850f0c4e30243678f9f0c0e2d7a313c0fd16ca03245a880750976130425b8b6889f32d8403b8b6b026a2d4431d8b550a2a18dc06380c901be03ec07e865916b22d9427c827d07860d443138e69118918de5b0807716d618ec5aa851500a62db409a8b5100be01d4076863716b103b65aa805316da01dc5b5813500be01d410c80ed01ba0f640ff8b6481db01dc5b5821916c214540298b6d16a20a6c1508b5716ba03b43cb464b96c2014c5b6807716d604d45a8805f00ea18de08182950c6e2d9406e8b63031e0f0c1a883df06422da41a184c11f3e1b3c622463b80a62db45a8829f22be3cdc8a9918f16ae00745a98f2101062d8402e807716d6037c07d80fd16b22d9413d823b043e0f0c7b2461586ba29f2102c04b1fa503b632b867d0e71014e03b8b6b00a614445b0405380a62d945b083d100ee2dac5af834b063a0d0c35a8f6b01da2d5414580fd00ee2dac1028699043208545ab8b5916a614ae14792aa81db14ac3fd8b6107a201dc5b5805316ca2d7c1a5831d06861adc07e805d16a2457c5ab8287231e185429c8b590522456c10780ed22c20ada295c07716d615b409a805f002614ac31d804b03a200c427585248c7715b403b852b16c20f445b58b5f06960c741a18f9f00ba2d445a9923916b214e410f8793231e160e1408fa081db01dc5b5805316ca1b045a98b6107a22d7c1a5831d06861ac433380fd026a01d45ab88d90392406c14883d516c60adc11c8ac680a72d8403b8b6b001a2d643e28b6100ee2dac0068b5906a2063c5a88b5f0c0e03b47cf8b690d9e014c53e8b6289f309f41e183510a2a30243678f9f0cae41c203bcb610b062db403b8b591bda18e45b2818f16a204645a6819300b20f0c21d8b6706ee18ec92f8f3116be2d4c1a3864b1f423e7c27c8607241a2d52325c0830f0a2d5c1088b550a42457a31dc63916ca2d446ce8b6302322d34009843f16d218ec0408b4f0d0635aa31dcb5102322d3431c8b65031e01dc5ac8ded08762d9c1bb83c3032601647d08f9f0c76207c27c8f3116aa08445a9463b8c721c745b2458380ee2d6408c8b4d16c2160c21d8b668b0718e42c18b6480ef2d4403b864b0c762db2325c63916ca2d4403a863716c236745b1463b8f8a2d7c31c8b6516a22d840768d9d0cd62da231cc3750c4918de1ee829521dd189e5a880130982182e7ed8b688c0f0f0c1a3902c8b072d840068f0889f30f0c03d8079018e2d7c00e8347063a083c287834289a72d441e183df16d21c742608c0883ff2d840648b5503fe2d4c6d58b6d166e00345338b6b154a01ea0ffc27d00ba063c1df80c90c162db41ee83df16c62da4042871d1f8a23147dc86fd0a2a3dac2fa8b6b086e) (ReplayFast.packedGroup 6 0x477a316c0511e99189e0718a948c4744340994617847a4a42307c051238a44f214dc29b21a9180e07286028c170d2c55540b5816a24641ab8ade816b02d4305836306b62ca2305cec306d22c7205ac0b51d890e061c08e8e8c13117c2f6c5dd09a917ae24d8caa8bcb128c889458d85660092283c20f22b613a428345839c4a0cbc35d457b88c244322bbcf1b07ae031425b457198ce48fc7e541dd8416077229dd1f70dcd14e622f813f021a0454218452b85ea029c8ab827689fb15a486c40b5816a3b6227dc123092e05ea27cc3d90805134e1088f2c8123024424c8f03049d12c60f081e3133512a649686c9139e114c42e446d892646e214ec2d305aa0a740ec44419a62329c0a38ae287db168c87243e983ca0e2a1efc3c307d10efe02083370c1202521c5c5a50e4e1724383868f07150ebe2b081e70e061a1c1c5d2a909f50cfe2d2858c833f01740cf43198e92274c19789ec862b0dc41fd4311828e052453c42f1832606fa15bc14f20bd0ac60a69162855f047409088a0800b0f3400242ad96420e8c58f42a1811e08f46cf429f92d20ccc4b5420584a2081214bc3d507250a3e1b1922d1f5a411a141c14f20ca3dc482f4267820e185a131c3cb227d08c606c914c845b06240268186840f0144027818a84070ccc4bd41ffa076418c170416d821e05b20fccb93074a35b20e7c04d0155073624f83ec836f132c37a846c834f4a144fb411983ca046416241a38346069c55d82131a5d069e10e82111571068e6908ab7042e347a0cfcaab07a217b20cec04b00f1066e1998266831f139429f850882bf0bd40c34119a31213f2076c02d003e04ba06ac11f0242226a069c0d3023e048444f40d3917604744c440bd93ee157c51440bb944a128c51940b99476127c52740b592320d7c59540759a7a0b4a035c56907fd014e2b3850a807306bc25b40218ad20092009c5691de500460998be6801b03bc2c1400b81e2423a002c31f2275000e006802116aa491c00280ff16ca00845aa801302322d340298a6716a2051c00580bd0172037c146800316da01ac2fa801117c500865ad8119169a014c5338b51028e001406f802116a600e4005828916ba0a0c5ab80131f020b7c5a7402180160a245ae827d16b20c4414190588027002c0298a6700262d5413e82890506084c5ac8b5d16ae2d4c5ad83112091004e5a8800b000a03040298a6700ea2f4c5ae9233045900365ac800b04fe2d7413e912a8017002c5b08119169a0f0c1e7802116c9002e0068b5517a6002a006c119169a014c53392bb001a04645a6800501be014c5338b5103263dda006c119169a001406f805314ce015c10b8b5901fe2d945a881470326003437e85f50025003608c8b4d16a2064c0298a67028e0032009c00501be014c0d38a6680172d740058b5516be004c004800102322d340cf800501be014c53380b516b203fc5b28b5106be051c7ba806c816b004c0048119169a067c0298a6716a2051c0db867a8027004c00280df00a6299c02b8b6501fe2d4434a8b588027014c0768a66801704645a68b5d033e001406f805314ce015c005902f042e2d6407f8b65067e003600280ff16ca04645a680df00a6299c00486230cf5002e08c8b4d00a63fa2002c00516c1001e01d835f19c900160098075000a02ec0064005800a2d940298a67001614e40038b5504fa085c05a8318801b04fc00640b58a3214540af8b6c801b00145b2800b000e2d5413e805314ce085c29c8b4d001a143c05a8b6d02be080c1e7802180422da205ac05314ce002c0038b55169a00145b2827d042e14e4670834506ae10fc5b38b6900ef133c78d400d8016001c5aa827d00a6299c10b8539001a2db428c83d10ff617aa006c00516ca002c0038b5504fa014c533821702be145477e8b6317d62d5c3cb8f7f0bea0032002c00b000e2d5413e805314ce085c29c8075166e07fc1a983c316da2f5c287807716ae022c14d80dd00c22d3405a874f00ae3e843078657000902d60cf80d316b901de0038b5500a6299c005821704fa0f0c29c835317ae143c59b8b6d03fe004c03b8b5d054202d40698b4d211a02245a7819d0c15034e0d08440816b001c5aa81cb01060f0c0298a67001609f410b853900ae3e0a03bc00716aa072c04183c300a6299c005827d042e14e402b8def1f05003685c8b5e800f014c533800d052e2d5c14e8006801b018c005853900a6299c02b8075001a2d947c78b63010a2d8403b83c90642088c10e815f16a62d6c5b69153058e0b2c140850f16ba2d340cf8fa11f3e2be41a14077801a2d94031807525922da41eb922f01ba2d5c09a815f00ed0036031800b00ea02d45b5813501ba2d8400680d2816b002c0298a6700ea2d841e180d50a1e148428f8b6d0502063c05a821d16a62d6c37982c7059615dc5ae8b4d0ba6167c0cf8b690e822d8c1ed847711e902d60298a671e1e02d20c7c05314ce17d43578bf481ab2d8400582a300a6299c03a915316a600e410e80b50bfa1a04156820f055e18b2005c00b16b101de5b6854b0f1d002e03b800b16d62d8406a818f02be2db40cd81cf07fe1af40e6839d07a2014c533828f16ae068c1d78b6316be152c1a6838b204a0d0a0e7cb5f063a014c5338b5f00760dc45b3834507a20d0c35b85ff20a9066e5b0805314ce2d7c1a68b610016)) (q (ReplayFast.packedGroup 6 0x22e62b2910e915b33fc45c8495115933fe24b849913d524462df891099e333c445d8493142533c624784971185339667289ed093222ea0b4c169090931a6388927c8bd717ac47f4b1d893212344fb41ef83de31a458e835d165133a67918b0f06b23a3a672c497092a22ba293c88b0a4d338e17a8758995b457c6564ce1822a0b4a2f9c4910be61bc266cd2971415334e43d855d1065331e66390cd1425331e24790ea996f16fc2e08a50996712544fb4cb185ae34f41714ca58b3a0a74086813f01ae06ac65249118b822442656c20f052209ba655c0c701b610023d8c4e50a5208343d844f9a15213e2282cb630a093296274820f05a132360ce850c870f13bc6c541018ab60e1c90e40af815e0402642c55f2449320e06292a098bf103c2cf45218a420df2622c303060a0372614c399014b02948cf4bfb896e2fe60d4848497eb33040a38b0e97d7104421747f785a201d43fb4be384de254c1394bd7835e03725e9c2f71d6a27521f8c3f109b52f0e7fc85d68123158c0484bb98236076c88f8bd0976f34f416b4ba983723fd432086450c561a840ab8223061d2e5e1108156972748848e44a498b7e170452441278282049a5c2c2f51703029c0c44b4f969e27725bfc27303aa254a5bdd14f05ad2de62d0917088e71584211417d82fa11ca491c7010e22248a5bbc5570ba12db606390a095332a645b68d29029632125b6ca99156d0e8e5b68b7707460e7c5df4b779d060eac5e141a3834641841cf83ab14e92db65e28e99074a3a125b5ccb51936087454f47ef85ea1fba5b4d04304dd273e69e8186802f005c4e748f5802e23d24c6c017131925ee00b897a8c5b005c316460f802e183a445c01711152d9e00b8f8e8207005c0814b65802e41325b1c01721b91e2e00b878a96c3005c8e24691802e1a425afc0171f6d268e00b89a29327005c4c94b5d802e408a5adc017226d2d6600b907696af005c83c40dd802e03721f8c01707e100c600b803096ab005c77b4b53a01e32325a8c1b3061d21261998848969f15844954b1f89fa1b0a538c55913c11fbe2b480a704e915361c3854c8f9705ac19247918b8227823b1c01719a643a411a897a8e93170c78542ad81fe406a12fcf3f027d068e1568a70802f1fbc00b4145863a0cda031c40907d901867488e050a323aaa02fd10d097101566148a850426306a011c44d0eb5005e12f80550b66005c030879100be008c56c8b1f23ce2c0a011c0230f22085c8f387ca804701846588762802f008c947801703ea150c02a4061a51e01543b1806100be008c0318b4f0e920512031d1e70ec61e44031806100be068c650815302922a641088a9a969f150c8614b4d9576321c0a58d488f971d8c3c880630f96052c6d782131bed1f2e0318061193203461098ca480ab01543e5805f01a20dfa5a4c2f70f2d2cde17b8eb48727119c1c9414580c2017c4168a97028a29fa598c1871a4a061258fc06300be08741088aea95f30bd4053856904ed2bbe17a856722cd2b7e2af84dd1e4d034623180d0957308745754aab881e3be2364c6c9167a47fc76e46c997721b245974aa59b4616cc6d747618aca1d8233cc6790582164c2cc90f4952b150c77248e38b8e40622a6d199220e153246bc8d711c517be7e785ee94f717340c3423b84762e5a53cc521033929b61d58041068e0c74303919b0671246648c860694cf01fc0428b8088ef11dc1ed90a6822f130408b4a5592c60a9c4e54a5385da0b820fcc1f91af527d6041807f010a2eaa4e7cef708650cee210804306751876078861c931b167c4bdc417082a00c24b5c04b03ea1394928452399b233a45bb8c8317e633c47b38ce28a43012c79080c722a607444b585210a4649424b5c04b1e42031c8a981d1124207d24b4c3c707d5258602581f49137424c06d889a92a7013c0fa49479472128c525492d8b4a125c0918ede91bb237451e49218a7e2eda1eec3dd0729185607986149233430485248f5811632ca475c0811fe5045e1e080f1022e404a473c0c501b2100a125c24b11ce078c0f2892091b3034c40b812310790bf617e8002918b28c410748a1856a392a44dc0ff08052176041807f1751208e7fa849321d9066e24a8333242e066a40fc0a70ad2467a405c413025d1fd6217859d24e51e5e2d3849f0dcd1e4e2d08d1c8f1f06cc392445588ae11544054785996e2e4c0b88b848ed728742ad89ec8ed336fc72682111c091d5e27280528e9f137c08c4749905a053c3a0c14914f51ce6107915f052209b239ac027025d01be1a2806e82f712340bd86410c7a3d047a28fd489f7125c091926109f51cce6638c9b09ea32f2396cefb22851c966098a7f0446300a38ecc1323f2325238ac8750ab221ea144cc471a9a050465d428585120a146f5470f90de21140dc88168c4f0644313470984fa44c2158c19105610a3e01d828e8de706bc80046f18b5248c2364c3510fe919ae015866a8d8713c438440c389e2030a360c3c914d91af61cf8f9a8d7703fc83e46b5810e407a359c0e124d91a661ea91088d2f018c917469586e629a2349c07f16f1171602f85c48b13170c2c4469185de448a33ec55f128d19e62d1920a8cd7006c794465f892a263232cc561195909362b0824c85530f441544657828a434a32ac4490d91192e2ac87148c7712244a9463788fa) (q (ReplayFast.packedGroup 6 0xd3471c4abf9f9624aa1accd6506b22afa035c2b5212603fc0354fb999263e941a48afc9f6f036c8084fb38c72432a035c0db00d53a567bc8e9500f53ebe03d80fd09b53e965738da89f3730345618143191d3e561e983d11d253e3e69e81849f1b2b4427a8b088f131e245894f8b8b9a3dd27c3cd3d24d53e166ff83cf1c0d3e0e29e85b69f03242415389589eff34f49514f77854e02420eec23503b93c962308f5085c3457c80b82e08eeb499c3ba835306be3b1a274c56709d207ac2854a6b8b3a29ac5aa4d39a1fe3c9469c4ce199c2167a79dc5dd0b6d1eb63d68f3a9edb0e447b6455d8aba271a7bac07505c53dce2d185a513113dc62d185a513093db620a9009213211fa642c5a119091bd67e686f521f90cfe0f3833e990317746404f6b83ca4a9a4b8c1e512e125b60f2896c9ecf44444e54d339a663c947364f65854e247a7b0cf611f0e236a7b0c1e303ce23927accfe11ec2454c16980d7027d0eee1dd83fa9867158446d48278a3e0b5217ec00305fa0904619481d8b7e481a40dc81d103607944134d499f3a273a277c25f09de04fa500c3011a9228027abc0ed22393d363d783989e7f16746fc4f2d866225da56fc5a1092a2b7a5afd0df16bd3c9e2b08f269e5316fc7d74f2783ce2a0a40ec1e710393c8e2d08f6c9e1f3f8c16a48d189e22342785d0b313410ef607e83bc9e1308d494d4f0392e22682405c42f101610d24bcc97913213bf61fa8f569def460c8cf4ef3821a245a774c02f210d3b9613491569daf227c24b89889da7158448f4ecb9d96121c24688c29d97289424988bc8e5b446c396870088530ccc214485782460b1427b920890ab3b2c4cd484f90ae217c196884e909321544244ecf82422d4a0eec4ed03b904062e081009853007c614417d891a05f20cfc34b033d09162e382448bcb16a42f24203892a080a5b2c0f716c92ede39f8bb69d97157c4bf4ec58abe282a5d0cba1096d3b0e17b9202995b3f6c26b4209841232b24cac99509b50b3e25b8039059d2b563af8ae715a93ae62ce829c9d6710d40968b609d634a0c51e48d9920a124447b405380a623648da4e9581f609da104d15f04122da25bdcb7b23911cfe8af873e9cdb11447ac4e659cca2552734cfe514792dd65ba890e95e72d8c4c640cd8116021c06080cd15e5398e655909295cf1d7c573821115fd248e49191ee8577013c15d4e159c2a242270ec55f13d92b7e1998ade9c2b157c47b4017a1ee005a2b1c8db0ac623da6fbc8330ac621626abc2a3241d33e600e80a8990f00e46ab4bf78b4240325c4cb8917ee000a5f2d1ed23b12aee5f28c031576050c6434ce999d2214260cc2fd1831194e3298497091222f24a0ccf91281365e49485611381361e2af85c89ac712545014cef892a490258dcc5919a205046b1436786ce33bc549484b9636358c0a68c589093212c424884e877747541dd4bf394422e4685e8a1c965b2cb45c88eb106ba3ae2596cebb17e63af23dcc5bf24dd1eb63dc836b0f5a2cb265dc14919752fce1a38eb697230d441a58eb2959b17742dc4ab990b2157c43a4a838b4247ca3bdc8330ac221d238ece6f1c5208446f1436d86322c9a1b3c71d029a051c5f9436197222ae41b6836106ce2c821aad0030ef60d545664a81950208445414b9195722e441b1835b16792e4659383691d9d2dd62ac890886232dd41888b90994b13946524ab99572361c1ae835f1685361e59c83651dd133be8fc8aac99d333a44374cb399662b8a562cac513c133a61f2885895cb2b9c1a48ae48a2b33a428985151d2d33a66ff85111c1532ce6ff83531c051dd6592877516592fc66c38b43028e33ba55cced31d960dac59142a985522fc456c82171b5d0aa66fb8ab91b2d06860d082a895d72bac70a834d1c39279612889e48d9300dc01a8002838703a40e141ef83de1b22566c77b1599324e223836306ae42d410e8dd2932b0f5c26b478399d226521c0c3810f06324c5874995962a3a941a98e948177265405d4ac5a1ae278a05dca41094a02ea4cac49d01751e263c48ea292db0cc44b6906892f7198c11448c18cc208a2317c62f02ad20ee56490f31589194e508848d11751016659883a802f194c3d08565223a467c0278017132a02a406480f907361012116c16705de2304116897a9c7f222c2cf4ded9bda46d271dc08b010e45ba2cac5950851386e0b383249bdf194c4ca8ded83da005a6d5cd4b15c536768d2895e9b1b1fc486887769af706cc42147e3805a1f8a420cd4b23620632157d095055e21026b7c01d00f12366096812b16c5234646888df03c624522aec55d1251034e46c80d310c534ee2ad885893732d5411a91cc908722940dd88c2902320448e78843137112ae2bd84aa92d3038469d4763a32a1d8a45fc0f312d1185e07086168cd703c445f402d805a19aa533c08114cd091e2d2824689a709f42694d4d8b8245a26a4c2d900e9080e2af8202836f121c0db41cd890e07325b2c08716c934ee02090848a0f0a4428342a185460a82133c15104cd316e07790348017065c00541c181de070245fc3c320e9228e10b8c5a8cfb125433e4811914620440dd88be814b007c052485586620cbc42a4d2f96ba0b824f3c16713cd34861158f2a9a3f172c2e6826e996712246594d1d8ffe43e43fc42bb84c20aea67fc55b145d) (ReplayFast.packedGroup 6 0x1e44428897311e607940eb89d302420b1434587170512294c4f08a71045619f4867892d139a0e1485588a883af28044d5885112e60b640ac809113ba23cc0f285a10f22278453884df03ae22a408e8823058a276c3458cf70e0e260a0ebca01135621443fb897305b234f416b828914a6075c4f082ed012227742d089e30f9a3ad44ea840d094a3c344e68f010b623aca144ca01135621444b982d91a7a0b5c14488a905de496a16cd1c9240622a4144c11d03660a22048c85112e6278c16c89db140226ac40d80911f160b4c1688f830efb457c7c342d98bba0b644e9877d024202447c188f31d9e07844958aef0af22b140998c508efb125424b89cd1ed222a216ccc81012322cc16c80251086024429e885112e61e442ee8cf722ce413c4e985570efa273216cc8b3012213942cf853d10a20b644d5897313c61f3449f916115de07b45aa89db13a623b60dd8d4491670244272859f0a7a214416c89ab12e61f34454811d03660a2449f916103be07b45aa898d13a6194c767428991e624ac144885783c2489a421c0910b9e327a048c2d9135621444798973108624ac15381e101220bbc29388a8812325cc16c884310ae276c2ee89ab13c623cc49582a703c2277c2d385a50f22413c4e6809111522784562810117a646ea42bc2d91356278c479892b03c2277c42881bb05121a7434d86871df60b1408d811d11520bbc8f8873f13aa2d24658484390a20b644d589e30ffa276c176857f10370bdc7a591f70bb11ff62b385dd21b116f634386d70b791d4636b86871c32125c42b46038ade156439645bd85821664921457f8e7e32c2293c11d244e2d42276d1271e09134e7c089c086f3206c43a4317929e0a9c47f4289957e23ca100c1ed03d600c20e3c147200d035602e808507923e82060c0c101aa071c73d814f1f4e311a06ac0c1040203f473c8f7901aa03ec8628bbd1b6e39d485283ab0c0a1aac14491b106ee39fc73b831d0ea10a2606082011ef203ec18b80c5051204fc00d811300f2061423181b4840303047bc8bbd01aa36dc79080491cea311c0a78e7b213e474c73c8e7f1cee0c7492c40d581823de479a804b14f20674790834501fa035429785bd190639e47218bbd1bf639f403f8526838f32ec73d40d580963c8407e80c11ef2035473d8bbd1cf239d41948e7681ab3cc473f40c1818203540ce854114f214a4276896a81ab3de406a81c7213e0de426987c5236201e400d80330402372c5cc8da51b8e2acc03f835d05963f6c6c88dcf0a4f016c13e861c840313d472a8c5317920804120821f02ee0b2c301827d1c19134e1bc82d9018203540e3909f026a143c7bc8a6508c2134c0248133230626f4015869089a7134c6e58b991b8e372460f83ab0c0e43046af44d389ea08041658d3d1c1a061410a87fc86f30b6406080d50a5e071c4be909f0a1e3de42698a65102215fc42182150a4e3ccc0c28d3d1f220de2421cdcb1732371c5368dc88a4f087c2938e548aff23b40dd89008a4f087c72c8bb50ebe395a269c2d90182035429781c712fa427c3e284d3165a275c0dd89a889a701e400d807b018a46c42978cf7027e2acc59688f113a225bc10f812118750806665814118a5071e06a81350a5e03047bc85b50b9a17742ef81b51b4201240e3820b16c225920e3c0d50a5e03042da85cd1ef217742ef81b51b423fac06480c70312043c02481350afe149a06ac0c10a1e3de406a85410b6646c403d884301f60b2c10084d3029e26145e681c71b99134e0018c3b038e307a100ce0f029e30b206ac0c10a1e3de45e78dd101aa397412081c71c22134c1008eba89a73afc0a482cb19a108067bc8bcf213e3af448c8eb681ab3de45e780c11e6603ec58d8c5900f63c840a7817714ca006c75f909f1fb6118475e8ec11a7a13040c280d51165071e0e384d304220802289c51304322432060cac101820bce1778840818303042d98ac11ef2118c23089650b9e0bd41798b0d1e42031c57389bd1f4e00ac5394ae79ef2061469e8ae714f20b5a573c50d15cd2c3617982f50b9e3de402580490a1a061469e8ae791be2aca1f8c6d307bd0de66168141195103065608f7901823fac57340c195823de407e80c10b6a36841bc91b081832b040608f7901fa03140638f510b5e2c342a183f1176e06224b2c18d0312043c4de43f185ea0fc40f88b5d11bf235c0dd88d191a2237c4b281e1124d2d766e58dc91732371c1948dcc961b3de48d88ae79f1e210a560cac115ce118c03d8079018e031400e801b041e4482573cac10bba16d47d98ac185b206d2559cc1f02823272421c8430282052462b484397d2053c66741b5908606d46bd89ba955317342e582b51f8e2d7413a49858b66396c0a78d42927f14f46cd48fb927e23ec4c24a9b961a2c4c2358ab291471464451446f8292052c564435986b20d2c1b28ac08203122c08040a38892128c24784090de211bc3a187470dae1bec051917e952f169476f426b809e3494949826b1e2520b60998c0487830f041cf873c8ebf181c3588fa9214a078c53643df868e0f7a3a0ca9d1c7220a2068c0d10e82364c1088ae708762a6a3a0c75f043a085c64b4657955220b43a08657029e2a5a3a0c82d0e8229fa71cc2a7106532664a282a713612a76153884481a33e9421d8c9901a22a7257bcaf71c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x468c074803b013201b40a2cdff0bee1aa40a24099813234c208bc0690121039e1b58090812b039c4448094813f18a40ab4099800e0264571809f194e05047f58c2a81db001c790409f9a7a02645718007013e30ac0a780ed1c0903d600380eda10237f46818c2b02e23f6c70380ed068a0dcc7018f8501e2130404b8f79173d03b6003807a813f026457180070e3d026603280991c0e05346158441021a03a46ff809f1a0603d408b8133083622746fe91a300760c7409780ed009a2e7c0b98263077e0eac700839d052e380a08bc1ab240503d603281b0813f019469e8440812f0eac4ba8e2e807f0ac4681400d82e6119c0b68d02800f001c04b8e0301be37fc0068b9f1a6237f41d5804107be1b3435f8fa9007e119c81e403f81be03146af80950d821782006c00701ea02646fe80f515c637fc28e80df007600fc03685ff0bf21b4c04b8e031a6203dc6f883c300ba147406f8a7d07d6380425d874b1a0602040c8800d07a6382a04ccd3105562b8a01fc0f5012e14741be8090800f001c04b8e031c0e130469840079c0e37fc0038b9f1a6201fc02e80971c06147430e80971c060f1404f8ae301f637c413f827b1bf637ac49f86cd1f52025c70180df018e185c01f8d8f21aa08e416f892b0131027e04b8e03078a147406f809f0d9e246204fc0650a3a03142fc823c800f37fc02e8e070a3a025c70180f71be234c40038e01010a027c70582810c39027e70083211a6203dc6f880f515c6017404b8e031c0e14742b68dfd078a00ec1e0839f1f561b3c3668117147e087435586bf04f60ce449186bc800f03dc6f880971c060f1428e80df000e17d42ff86af0da6027c1f388bf06360e741ee8e0a800f03dc6f880971c060f1428e80071811027e28e80971c0603dc6f888bf1c1603d4571872b0a1e4702003cd3101ea2b8c02e80971c060f1428e80df0d9e1b2c7cf88eb01ee37c407a8ae3012e380c064828104f6382c6f58007072a333418d825b0e56143c0ff400781ee37c413d8deb0502382c07a8ae3012e380c04f829b1bfa3b8c003492b82e6340a475c94111d624ac220494180ae1b3c36585f900160004036493f8a3a025c6048e02925734f4681491987ce185e1d58dfc8bc330ac2f08e008a3b025c7018dff068e37f21e9cbdf0a3a470204bc0df01f203f45cf8ae3006a0f4c04b85fda34601b204bc0fd234634c448c85fb0c9e17dc7d485f50c620f4c07e8ae31a6203e45cf80ff1be2037c04b8c2b02ee06f430b83091bd637ec16f8313a096340a04bc3131c0a17dc7d480971c1603f457180f9173e00d469880ff1be2037c06285fd1bfe10dc70385e10126411449545e182de05cc681810f0bc117f67008dff062638142fa86af012e382c07e8ae300ae03e45cf807f1a6203fc6f883c924ee316c21b850f1bf641bc70343139a62025c705868101fe37c407c8b9f01fa2b8c18985fd18550c4e2fb8fa902ee0c4c710892b8c2e363c11c829b1bd51a060cb81951c0e1bcc6fd45fd9bfe17ec32783d3012e382c07e8ae300ae34c407c8b9f01fe37c406f80c50bfa0f247c28e01099e1bcc3a58dfb1a060c2484845fd8bea01fc62d8dfb0de6381c21f8f9d194d0f4e07e8ae31a6203140d842ab888205347ef8c2a812f025c70282ab1c0e133c64142ab9a62065c07c8b9f01fa2b8c1e980ff1be2015c78b85f9018a468c5718d31047b1acc0d8c441029a24aa04bcdfd01fe37c414080fd15c6015c07c8b9f006a01fc69880df06c6411c2fa80971c0e0f4c0cb86fc812f037c07f80fd01f22e7c6988dfd15c600d41b19047036217dc7d48df1018e025c68181730c2e024c6f5823921a9025e2fb8fa90bea37f407f8df1050203f4571805701f22e7c01a807f1a62037c1558c5b0dfa37ec0c98ca7012e0e94700922b02de185c2fe4097812e08f42fec2df1bd50aae1e88dfe836317f434085f71f5217e46f8828115c6015c7718d8f062600fc822824118560e940b781730556380468181b1021e3c5c6b583d31c0d24ae7ce8c2a923306440c98d0311e734f465348f1a47e319a273ccf109ce08e401244e789ce3992471c5b31ccd139e4a08cf105ea139c66341ed83d607b457948e1835a4262443c1f1056a36ca410c88711c20474410470f836a1c3a273c1671701014e02982f5223e2e0408784e72279014e4718053223e0bd45c080a70ace059c77b48e3811a42aa459c1b90d46191c1878d57220119e62d186789153264c55748519326004a161c2c324321a3427f85958dba165241bc4870e6e1bbc41b46f588a21bd2421c6870dd23f5240dc0e91ef51f3609088e322091e4677281f08de3470403d40d181a20aa233ec4a323661bc2131c31f074a098c4ab80948bbf0f5c5eb45d98b423dc217ec2fd18310b6600e908a8513119c25741d7816a024614489db10a202444d581bb05b102460eb809113ba177c2ec8b1f115117664b985df03ae13f4428811d0512276c249809113ba16843c8892b169e46020ebc28913b6273404889dd13c6075c3c88c850e86176216cc9e30512276c0eb882e85130a2450089aa85130a2445481d7012227744288973023a06cc479830d03ca489a144c09113ba177458f809113ba27342af81d70b42278c144845f221a335c4ea4289812227744e6879113a61024677844d10a1075e17b809113ba) (ReplayFast.packedGroup 6 0x10d46fe80071856044c6818107073a0ec47018129015205bc04c8e0520be186c356886b1bfd04a60068c2b1c0a1084021835b0132011c0278ae31b1e401c2fb86a91ede0cf43a2812883ff11dc1ed8113072e0c942cf41139c0a0a5c0ff8e0703520f6c04680070226311451b41b18d561b3c33541739c0a00346158dfd086a108445d412783fe381a01ece05001a30ac047803d1a62038c0bb81ff1c0e05cc6818dfd084206c4653812709761d2a0d8c683245505ce69881730c3206c201fc00d1856069401f8d30847b0d8c04841ff9c0a07a621b8dfe839f0f9404841c99c0637f40068c2b007a37fc04ac3c307560d1c04a41c387aa001c0e18ae306e60ffa0e1c3d5001a30ac00380e9038617ec32781c902de05dc5cf80ab003e0e520e4c3d5000e100404c84bb099e06fc0cb8e06838703a40068c2b006e0f5404c800700da0d141ff41b1801a30ac0b881070132381482f8dfc82e700346158635209505b61338dfc826303bc7aa40ed887e23ca04bc00d185602640d681a9194e34c4681817105e101c68038fff078100360068dfe80b300ec823400d81da38140d8800d01da10bc0888e05086e3f6c703400d80e200345cf81c30562329a006c0ed1c0a06c40068059012e380c1f980ed1c0a37f41a4807101322a240988ae31c0203841e48d370a1e05b2006c0ed1c0a37f41a480710132001c0e78b9f02e638041d281c3194e2a2457189690d6617d421b86a51c0e1b0469881ad0019070e076843b1c0905ce0038071039e2e7c0768e05036204c60768e051bfa01c45448ae3086e381c91581fe812f03b47028dfd000e0f0c04b8ae30e3e06c2076c0071fd62b8c6ff80ed1c060f0c04b8dfc81db37f402c8d31099e381c0cb80071fd62b8c0748f8501da37fc02e84bb01320d3401d806d0bf617e421f864f194e070c835875d1bf63e8417c885281db0164038845d0265025e03880590976026413190071ffe1cf2038c059097602640b78071173e01340c08d311a0606446fe80971c0603c40df864d0bf2401c0768ae2812f37f40388b9f1a620604681819100b205bc25d8099012e2b8c01d80e9037e19342fc85fc812f1a547028071173e060c02c8dff012e0ecc09840979bfa1a547028071173e34c40c08d030322060c026816f00b2001c05680971a3204c678984371c0d025e11c84bb0132001c6f880ef037e193432884371c0e09ac1eb8f131b1e0ffc12e804506ea37ac7048e51039207a2038cdfd026205bc02c84bb000e01c47028173194e08f434a91931c0637fc1a283c3012d08f60b784bb01322b8c69882f10c9a17e48d186b282e701640b784bb0132001c0868fdb1c0e1c7c5718d31032e06fc32685f923421aca038c00704b6329c0b9807103ff340c02c84bb01320d8c35985fb0c9e189c698417384b6329c0b780071a6237fc1a48173073a0eac1d28e031c021c7c571828f1c0e11ec172417380820264003809d00e31c7c57140598132001c0ff834502e637f402c823d02de01c41ce83b1173e010404e8ae30d2a1c7c14d41b18876329a098c0e31a61027635980e1210501c60b981b100b337f40b981ff068a02740038e0100b2043438f8ae3055638141b88e09063604c4026805100e22e7a18dcdfd000e016438f8ae3007638040ff8345013205bc18d8b9f0d6603841d29082863701640868fdb1c0e380404c81811a06120c23588688563043455042ab800e016438f8ae31bfa380418f817303fe0d1404c8dff07920aac5cf86b3074a17d421b86a51c0e0e241eb81ad21350aae70081ff02e637fc1e48dfd000e016438f8ae30076015c0428345010e0aac0b781811a62340c0749047051e06442fa8e070dfa0f5c0d6827901b90aae026809d1e3e01660b981ff194e01641b8825b1c0901666538e0100b20a6e14b8e0480e3363c44284f523f901660b98dff07921a545718e0900b202146fe843f1c0e01c40b78d3102b70f5c09a80590132001c07481931fde17d431886fd04f203740d4815b1a0501c60b981ff1bfe0f246fe869515c600ec7048085068a01c42fa86af24ee143c28a86f31bf634c462d90af1be10a5e653825b887637fa038cae3013201c43598801110a21845cf40738e76065c07880990d9e1b444a085f90c9e1acc039867f03862e7c1528d8f10c237c20b9ce03000e05cc12d823c84c7001c1ce83ab039e2e7a12dc0991bfa401c2ff86d30bf6193c2fa86311a6203c40ff8345013a046c0b78dd9173e06046818191037e13047038fdf194e4a1c4318a7d229108f604e813283ff07fc04e84a91c0907fe04e846482db2b142bc8e0a828b17bc1db409d813a380c20d80071bfa05b41ce814502e73fac571414582e6026401d8145200d05ce1a38dfe82db37f404e8e03083602640b683451bfe0c740ff823d15c600ec0b99006847b001c7f541ff9bfa37fc00383a707560e7c1d48b9f009a073c698816f0302340c0ff8f2115c507fe0c880f10132297480385f50bf618c432781bf0982381c7ef8ca7087a1d24943416d813a05b47014173997217da0b6c09919d102760b9809d085a07fc0b690da813b02740d8c007036107fe04c84af10ce381a0d8c3d5080105b65fc9098813b05b4702910d013905b61ce841b1bfa1a54571816d1a6102766ff843b086e329c70381ad013905ce79f842e82db)) (q (ReplayFast.packedGroup 6 0xd141b98ae31bfe03a403685f901a900fe6fe803d1c0200346158047173e0e946af8fa9007e37fa023c0371bfe011c57891a2808f001c0068c2b1bfa010c0028197007a380404c80dd01aa17e40368015802a2b8a01fc007007a380400283cb032e021402e80dd0c1900de70281e90009001e0038ae31bfe0056002800d086e03b421f80f51c09001e0598dfd007a380400283cb013200dc1a28dff1a6e10dc21f8e05194e0dc400380151c1237c409a81030a2900de03291a30121005601e8e01034a48ec01f4007800e09fc13d82811bf637ac705808b20a1003e8238fad1da1001601e8e01000a0f246ff40059bfa00547028005069237fa002c00f1c1600146fd8195002a3814703803d1c0202140068c2b000e011c571803701d2015c14288f50352340c0b8816c808f003c70580051bf600547028e07007a38040068c2b000e011c02c807704fe0a146f888f5040a06a46c78d03020e05c404b86131c1237f427a831f056e0cec356861a812f00346158e07001e382c00380051bf6011c02c8077050a23d40d48d0302e2041c0ca80151c0a380c1418dfc808f381c00a8e05001a30ac04c80f101c603bc7018b9f1be2021c02381030cba34640d48e091e7a363c2868dfd09ea10d4210885e80ef003c70580051bf6065400a8e05007a3804042800d1856001c7d0860d0dfa1aac7d48649012e2e7c023807702de02ac1ce8dff10d637f203bc195007a3804042860d1f521bf43248097173e3e843558099026241946f88e030cba382403b8dfc812f06540068c2b013205dc0898e21026206f411c8df1060e1aea007c00f1bf9015e02b8f63208d003e007805980ba37fa007c03d1c02021400a8e05000a37ec0ca828d00b22b8c0068c2b001e025c5cf80e3074a4a943064097868a352a007c03d1c02021400a8e05000a37ec0ca828d00b22b8c00780f101c603bc7018b9f1be2197470480770d4e1abc3058dfe80ef00f4700831f001a30ac210804306760cdc27a839d0576363a007c03d1c0202140ca828d00b22b8c18f800d1856108402180991f42183486386190d56199c3248337073a0e945cf80471516461c0b782390262417c6f8800f228a2b1c6f5405980ae0d8c0748f6300b1001600a8e051c0e00f4700800d1856001c03b83d71bfa010c210831f000a2b8c1b180590bee1aa419b83a5173e021c6224005801a30ac00a8e051bfa1084703803d1c02026400380051c162c645ac8b9f01120e943d481071a0500160068c2b1bfa010c70381af000e01dc1eb8b5b1bd600f47008287000a2d5c04480871a0606144478b9f0e9a0e947974005807a38046f5854b1bfa001c6f8809706ea3c746c7912d0cda1b1c8158004812f37ac143803d1c02152c6fe8e091bfe182c288857480ef00547028e03007a38040068c2b1bfe37f41cf81b1073e21aa00ace07002a025c03b8113013a32ca03bce07002a001c03b4097812e381a089c00d185605dc0e440dd81c603a46d58b9e812f001c04b83d7002a03742014097807a38046ff83c9064200546fe80dd012e1b3470180f114f903766fe8015007a38046ff83c9001a30ac04c84bb099e380c078839f00e20f9c57186cd1f52357c04ecd4b173d025e35f803d1c02001c04b8e0307ae0ff41ce82890711025e35f828911010056231803d1c0237fc1e4805d010a00346158099000e37f400a83d706e60dc45718e0901d234dc7f781350a2a17d434086fd04f203740d481ad1a06329c0b8815a802b37f401e8e011bfe026470180f1073e00541bb8ae3200e0fc42ff40159bfa00f47008e03073e03c41a28dff1c12005468181a907be1b3c3668f9f0d7e181c440851508ce11a200ac135007a3804701839f01e20034615804306420f2402e80850132001c52e8a5f020e05c40e48b9f002a18547f680971be2382c6c7829516b247ac6fd86a71efa178c6f581c504a608da00ac1710322041c1cf80f100860c8402e80850d9e1b343688f9f0c321aac00a86330c9e181c0928339057a13840ae840d0b5613cc0df84c51e0d025e01e8e01073e001c30a8fed1be2382c14a8fbc80e72fec257403d80e62e7c698800d185605dc0e48dfd008600f404c81c3073a427c57191a3013901ce6ff8d3100e60ec4701839d1bfa049c6818081032204a40ff8113012e0234003827901ba06bc6fd828504fe37c41298cf9046d07fe0068127252904a61a383c300ba26ba093c097022606a423d84b8822701cc1d88e031a6203c40068c2b0132381c0938197098206fc0b880ed1a05025e03983b11c0634c4078800d185602641ed838f1c0e049c0cb84c1037e05bc0b88d03087e453c65340739a6237f404c81131c0603c404b83db00e5025e6ff8129001a025c5718a8b230e057c0b9c47b0759025e0898e031bfa04a4698800d1856026480385f50c62025c25d874b0625025e04c81131c0637f480385fb0c9e0f0c02e81291a6203c4046800d1856001c04b80dd04f205cc681847b072d05ce040819102e2206a094cd310226380c0788dfd013201ce70381970982049c0df816f15162b8c1af8072824f37fc04c8dfd0c9a17e48038ae31c0e34c401e800d01da10fc07ac0f5194d044e69881c3007902a6233839a807b049c0068c2b0226340c01e81711a6100f601e8b9f03fe02a405381728153003401e8b9f03fe) (ReplayFast.packedGroup 6 0x4ba1d2cf6112b10ce65f8846f06710e7e7238e77061235420f1c04b06f504e61bc8771100e078c09c439783a2254a1c5c8790a6621d21b0c3610121075e1fd81d6870310d4024880a86e701a42298a8e86d70aec41e4363945615940cd435586aa02421acc44d08a2284a19ec1331ef2259219dc133227a0acc6484339955a054c64a432588b20242113c533044d0c7e5ff8c2702922f8218dd1b108690b0e24a81e50abe0ccc161431388960242188cc6122790c3676c8eeb0a32389a178caeb15ca0d8c1ab8e12857b11442f242bb83ca21d2158c7830121015602a8a81043a085c60b42af843a36ea155cdad1bea085438e429b995e146466d4297854e2552138c27116a10a561088ad2851f0cc43e6428d8b922fdc143c68f25510a162c98ade8507113c794427b89ba3c9a13cc4630bba1e9a00bc0170fea0144405426b91e24692133c4970246098e0f282c502321654346425b907a079404a42538abe12441f4413b8e06079448d41399042047c0908882820b0d640824095940200fe04a8139122600fc70a89090b7e019c46c88f70276046c47285a5120a280447786890e6e166436e824d04a623f201fc067004a04e448786c50ace244c2df806705de236409d811b11ca169439387310bd21c5c77d8f4124fa0b1401f890c8273019c09c891311ca23bc482825b11fa23b4412425b80ce04e448988ef120a094e412845100ce241409d88250376239408d825305ee3d2c4fc869b0d42163c77d86fb0dce43fc2f5425385de04ec08d88e500ce241475a82e311fe0564243849f21fe210c37b413980ce008417781388277094c47285a500ce24143ca826311b2096c09d8e15086a43dc22388ff0b86127450088ef1286209212dc067120a096c131856305de094c47285a504ce263c47f42678b8620da131c25b05de094c47285a500ce24142c6826311fe170c41b911f18662424938876084c7385c012425b940202564778825111a025447242539402019c48988fd11ca24144778253111a06e409187c684a72394477891311fa019c48288250242115c0dd8d3923e223fa098c1950261093624a842884871e846f741e9821a32b20bdc5bf0be504ee2748dec80cf20944728067111a28044778095823a05ea033c067122607a447e8acd088e16a420480950daa3bec370824311fe1294373844505ee04ec1694243812a1b5477d86db0e0e019c48981e911fa2b3423180910b523cec2978eb505ee175c487901d1c6214f4484409580ce07a447e8825159a118c0488409088e177404a842722520cc412188f6812b04844724041808202520f4cc8100cf07a403385dd0d86090e7b4890880cf239403388fd03d2209447b84950ac605c20f4c06711fa177441288e5030624245ba81e9056623da0f4c121092a0ccc33c41838ace4362033c0670306014c121418380ce243c67b852f08be1774484818311ee092c21a840f11fe101c26f82f50f2a04b40f491ef1c4a077c0488f5d0e7e26e20f4c7011e8a1c4477f81e902b23482125c45f085d060e2ee82b280cf236c47285dd19ee14bc03389091ec230cc0c188f70496046c87d88ff0b86122c1c5424ba3ea0b14197868b01221c1c7ae911b1219060e2ee8b1e80cf33dc412845f0bba280415a816f0f2a150c29e80911f662434121845306823acc2b287f5003a00ac0e8843522ce3f4c7338b2b195a2bac0c18af700ce196c188424399ee14f4486845f0a863ecc048882508a60d0422f85dd09b645e45958d730a7233720bfc32d012105ee44681b30496177412188fd08be443444688ff091a244c2df84db094a05ec0ac817f060a405426b417fa3920ba446d822b048e05fc126864124c224247a08563058a077c3fa4243911a094c34e849704863b3a129c88d0dae4672121c88d03660c3c18682f7092e46740b886df0486191c5c988da849722340d98905049623f43e389128497223448284930366092c162868d0d0e191434e8ff522023d2c0ac82f72392236c48882468497124c2d281df04a60c3c34e863f0d0e44041608593048e1c6c46d82ed0496243a129c1df0482236c24985a505da243c2e0824b1ff644e4411424b8aae2dd436285d1252e16b43fa42418926090412186d8840b0474249926483ff14f44be41ef858a077c45941e98ab645f20e4c4790b3d070e52a8912837b0d9c164884a83631d0441241a5988a34ba0cdcd4b077a01ea0b8c9310b26488a0b6cafb0b662c120aec1e5054e0ebc460415b9426139c767413586a2302a094c8cb0a62231a093d00f084d04960f7809082270e040484107855e225a082cd771ada0d34564410385de459c01240f58a7a16d2076c2ed24f903a6091867881c7104c7ac40dd8b4e46ea06ac9370ade24d2059c24b1216256c0f0899c81571694236409d8b52128c20484490b7e168c90380631e521cdc3dc8f89032a03c437283c7051a041422240999a96259204bc47d1df1022e17b91c880ef3d944724071809a043c0c0812e80b3487c0cd82210cbd015e58b82171ca5011e8f18b168087067474a403f83be479201ec2f7196100de88d870b0d1e0afc2c9838a802b0e2c781400da1c628f2003cc1d1872087454340059a6237fc6fe803d1c0200140038e03098202640388014800f00140cb803d1c02003461580991bfa010c0038037007e))) (q (q (ReplayFast.packedGroup 6 0x9bc13a8fb716c90d1e2d2876b0e350b9650782ed0ace1dac8b384e71ee61c6a161d16709cd0ade2b38c9e854316bc2d88b4282631a242cc83ec817f065413f81310c9e02fa14fcf190a190a663b687eb0c3e09761ab809083bb29ac0f581dc813b067428540018002027212cc0011ef5067e000819e84af000462d400b8002002a12ac0010bcd02fe00080be849b0004306424980021bf20c7c18f0a7e248412483d90f610926272853f0a4214a211fd067041d08066508b4c83e70ccc0f2855f0586165c2cc84ff19be09320e0c29f065e3cb20dfcf830b9647920d4c5b31f65069e4718e6a831731e4595417d88b20a3a0b9c317136905b60348537068a27dc0d3832f06de04ec35c4169858a171c34587070101058e0b68b0282c304842de40ff8a6e25c205bcd9f054208fc6d140b58cee44f2058c34f0121029e1a4809081370ef44b04085816a0dec0484083a2ee0b12040c533242501fe08d8a96805b0bdc7ba40098b7e3dda000ca010f76002400087a4801300243d981e1012900263d9800900430a9c04a4009804201fc04182490ce63d04162811d0ec9000601680010ef228043de80090fd20204042807f081a05f40d98766805b00b43f885dd00420024042808301361c6437780a70ffa02c42468ffc8163002404280830fbe3f2424c84fd0fa1029e040808508ea1f8204dc7fd1a3900b60108a0100120204042807f005a1fa43de81b9081a05f2016c081010a00b4868863d1e8a387c3f280098012201203ec5a11b0d00860008776801300b400487ff05da00843ea807d00020214041877709323f243ac87f880fb17743f8402180020f4c2df807d0eee021404190d10c86191c38b802080fb156c3ea402d94021eea004ca010f760bb42b49167005a105c20a8008805b00b403e82ed0ad2459c0b58ef480fb0bb42b4916700120e440b48f6c805b0bb42b49167242a11fc1c88009800201f404280830eee1fc43ff8d8d0926190c7e487170ff21554100802c80030004004408b8242284a004c009004900862a985870b91002604580090136029c01089d90161008617a80a70042031406c816103160e6c8c184ab078d02c604d8b8501361634004807f010602c416f8bb1174a0b242d88b6f08722eba058cf090012022c04d80a700a6008405886010fde30a40fa40b18012022c04d8aaf00fa22a405383d5223e03fc57c8051206218dc2cf40a7804201f4042807f01060ee45d58a670466058416f8fb510a22f2c5ee84b30161026e004809b05ea063204dc08b0012021403f808301362eac53382df02c22f2c053807f010a020c5d59005096a2f74058c3df17b5029e0048a670116058c0b080c9010a01fc5c6813f095e2dcc5ed8867028e3fac53a409b9e9a022e0048950801f0d1c0484009801e0bd40048081010a1fc440287e51c3e1bb437787170e8e472417382f704ae34743cb802d8eae1fea004c00f014e1fc43ea800901220f9404580b08013003c05388050faa026c050807d010a1d8c01687ff09360ecc2ad924b082a1fec2428541001102c605380b10136028404080850106346c6858d1705321d8c1ed81af0f1502c634c823121e1003e0b387f1014e1f5467d8081010a020c3ff87e50ab61622004c699211100060b780b1001202dc0408085010612ec00082f522ce003c12e81a91a12060461a8d3f02e639040a781bf0c9a186415b8e3682e70bd42ee81728353177415981c1075a06a20e0c5dd05660bd48b3825d15de0204041802d035211ec256813f18fe341c04180811a0a0704231843b1a190706040808324f2342c6a5834715621d743df814b0f9234320d4c5dd09ae13642319278801f17741598aef00fe020c007869313ea21740d4847b176234f421f8b6e835327d442e85dd00fe020c1d682e5174e2eb426a834708c61f243df400f85ea1774007817388be0ff2007c5dd09ae01fc042800f14ce0bd48b38259173609545dd82390bba0b7c5e58a67035201fc04284bb02de05cc5d18b8d132a136c0e08697043a03f453a4173897605bc042807f042207045c6400f85ea062417a85dd0566059c1d682e50c120ff2000c1f308c6432c1f583dd03e60fe423185dd097605bc26b91a707ce060400083750b6900061a28173000202dc042807f17b22e340078a7487cf118c1fc91a70b9e06348c391030036177426b81a9027e0f9a1f5c2ef22cd0f9e32b876487bf174c40243dd8bba28340f9c7b307be0bbc8b386750bba0f741f581f307ce1f520f9c08100fe1254245879b0fb21f043eb81e7065e059c68081f316f90fae2ee904f07e10f762ee83eb07ba413c88687d509161f921eec7f90bba0f7458f910d0fa601fc04186590ce61c1424587c3140a1e1a1f5c3ff0f3e2c7c1f543ffa09e0fae3cc910d09161e721efc2ef22ce117c2ee83de87cf2c7c3fc43df8f6619d41ef879b07d61f3c24587e30fad0f7e33a849509120f7c8278b1f07cd0ff68b382b30cea0fc63ee84950fa90fae82787db07ba1f621f3c9e70fbd0f7e4f387d087bb01fc04190f90cde19621e9c49309221dba0c8c191032e34521e5cc39196a050c57d401980321cd21e3c0a707762aba07fc0ff07f615a41dd43c197ca3e6a1dfcb7f04dd02962b480a4877b3f6413b43b39be600c21d4d25303e90e9e6a78d5b09ea348a097c03122ea) (ReplayFast.packedGroup 6 0xc5c0f5c1eb046a4a343d58208862f1e34535824303ba159c1768a9514a2459c5268091068228242d58a3d07f63ac424884a3089e3a3c18b9112848710bc176904f0486167c2d88ca483bb1e340ee8a3085cb02440f2832f05ca189456942e583ca024429b832f1bae0b940f28091065e16cc6dc432d8a3e167a172c09100ca079419782e515a501a6231809108be111c2ee832d141612541a3887f012a0ee42048069024e487c0f08a0112c6272c67181b3119d0d1e231809114161254525855f012a14dc4b6432d81220cb4505433f9d123a0c2358d0e860f031c00e823685e3048463142e59ba60d5c6ea4295a3de446c526428f842e0252141c657102d04a6094809084b315a40cd424f88be034a0f3c2f105522b547dc8c9306920a520cbce1b249d05b675a803e81ff168423940a58af602940b683f503ce3d5c92b846124d203fc7ad85cb233d03fe12c81e702da2a5479280a508c20e040f883f3007e0d140cb82cb095e03fc05d824f068d065e0f8803f056a12bc2bc80ff0176093c0cb425982da02940f3925707ea49a42308f571916467a0f3ca95014a05b41f98f2507ea495c23084af01fe04b479081f1007e079c1278a991a7a096405d8adb02a6379212ccd2b19e611ac693424f8166235c46f849f051d079e0b6846123ad065e56d8db11b3237741de8de8814b118488680a517d6207a052c0a5101505f67538b1302a635620b9c461101505b62bd9257235a10440b680491ef23c848e883b682db11841bd40ff83e20ad44338379036236c2022c03b008a2ada05ecf9d0afa04fa04ec2a7127102660cb8258811f026404e406785ea210201fc03f140226d201fc991050600fc43480ff0376019c51985bf0b4a02f419f856102da02540f38561054e3f2c34e86710d0e0ebc12782c50a6e023c08d80911b423d720b6c4bb0b7e139c21188f8807f019c434828301fe06ec5168571060e00fa07fc28300ce08e451985bf10d20c1c278856103ce289407f8a11024205f454b82c501221a2c2318707247a07c40b982b50a5e36bc20f87b481ff117c03381e709e208e4434830719ee14bc0f88173056a0ebc6d7869d061e054c8658639159d019e434828307a20b945198067095e03fc47684a307aa05b404843d588c228420b6c345088e02f417a8841012a01a429b816d168e2c4c2d78b1e87a3019c51242e580ce0b94512433188b60242172c86900ce28cc25784a303760a3e2288d8481ff019c1728a3310d202f44a58949095e128c4768451127a0bbc07f897903e2379207fc0bd129611844bc81f111aa2104048806915b5019e4a780bd05ea019c048884110d20a0c2ee80bd012a01a429b8a2f09be03fc229828f163e3d3450889f708be160c1d08b3480cf118c5668a65017a0bd4033831785ee15fa033c283146648f42978a65145e019c51681e50c050b9627882828133173c04c428385ca253c514828315de02f2141ca29144a28cc1418091152a21a44768a10850702f4172894f00a627dc67f80bd05ca253c0298a2513ee0f942488a330b4a0a0a172c2e50472009405e42e5946616fc11c8307017a1774514886904f205cc15a80950122078403482ef07d63da44208557159e0a1c2818cf708090a1e0f082a70b4a13b4788407d8abe16fc5fb828700f904d61988090817b21a450089b5026a024418b8991017a48f42a18a28817b22f405e83171402019c0b982e4817b22f44c88317026a024413c8a29062e17741e884f109fa02f21e8c3d1146616fc508865324450f4618b85dd146616fc27e8cf7012a2c7429783e886e706cc7fd91390f4504d645e8135062e0f442298cf70a5e0d1418d837303660254034883a86e70f441b9845305b228043db813513220d1418d88e900d210bc405805115b207940f089b314d624921b9c3d11322047409a834514020c6c1b988e887a302540998991023a04d418b85dd068a01a41e8845914210f467d78a8e826b280409a88bd036626d209ac13500d2025209ac31708be04cc4c883d1180a16cc53f83450c4a304c09a8c0c862f0f5450089b5144a22f40dc8ecb01760f64048844f09961bfc3518317061d0f561ea809107b3264445e8869023a28044da8a25037202ec2578c1108a204cc2308d8487ab0d141768a01136a289445e81b91d962644519809507aa0bdc8e48a5316f60564517915f10d2047422d8069175202544b88a290ace14f40218ac887ab28044da88bd037220ba1e9c1610ded0f4608e812111610a3e0f2828e81db156407643c7843e02521adc35b01210ef61e888a2877321fc1d6c12114410e6e523856f14950e4608f8d32869f2e846c2433f8ac20cfa1a3cadb1a56051c65142e583ca149a161cd4b23260632074c49701d10ade15a8da28537079494f83e884df0a6c675423b8b86109205bcd9f016e08ec5d9422d81a6498a0b5c16b0e860bb42b391c91e560bdc11582b705861dac5f98a210bae450c2c2858b1a9a28620b5c2ed0f1a159c38982b705ca05ac115823504de472417b8347143a08b43b58bf3070a15421a3c8d3068e459c4d884e714260e442ad871b0b0e0d3a1c8c9e913de22ac2d3856f03722f0a1a3c8d3134222b41a3434f8e261c6c2a785a5130e15bc4c5426f82d60b7c11a82b705da15fc17082d082d70b943c68f2b02d607b452982ed0ace)) (q (ReplayFast.packedGroup 6 0x10360ac8fcd02cd0ebe50081f10166070c15a8dae86c7280415a8e450b663982102c6450df608148c890fd08190bae1de83af10e108b68d881e682f328044b34009812a28040bc89b1045a284c2ee81331312034c4318a21036616fc0048a17091e0bac70e84fd128900265008863144226247b985dd04f2002408b84a8845b28044d884bb037208b41d7813308ca034c607422d845a0d8c37b88631cda28821b1ca0113121a1c0698c99058a0794009422d940226c40dc830f0d3a1a7c3158989140226c40dc84bb0d0e08b4099854301a6218c60982c506b22e5a116c22d142d05e64c4886302f2339404a8a01023a26c41b18b510d3a1a1c16281e5142d0d8e27385dd09fa09965008c9882f3280427381330bba126413c89ed01a6218c04a904f06c6045c0bc84fd193105e65008a85056a0994001817914fd12a61b184fd19320ad45424009940226c405d89ed128a078400444679402034c233448f83ca034c54b42eba32e0baa131c13504c510065c4876d06961e1467e403f880200fa246cb890eda0d343f544859b7636e41a68ad08907128c51d448186ae3a1223fc1e5048111f61a5800f18e911ee1a08c4a88f302541a283d112fa266a23bca8706a6312a1eec39307b911d61e8899a868b0d144cf408b8116265a01dc03b00dd035606a893a87b30d141ec44739bae378c0078dde88db49fc1fd43c187821164236446f8b1a0fea073c46f01ce0d74592446f96760d94766446d9d9a3bb41b28b3a8803100419f446b9e36044a234c1e51d9d119e387882c813f04840b0809e805b119c4d88121005a3d9a233c1bb1d9e2884016911488bb285c4e0899b11da292a22dca4f138a128c2d485b70b9a3dd417b853b1e951166252849d10e101ae03584d088a7045c585444f960e36dc10e8e4288032a6c1a68400889712a46b48d7d001e35ca222ca4110fe1106228849d1b0910f67a883fb1dce073c4d643fd87fa2a62068c0d1012910e654a83fa88630bb42ee845f085e08d4780842b8bba432c8bc83f0811b022404642e7a40a2aac173442985123a8a213c2350c5a079a212cb111d0e0d34748441781ae3d4a20ac17f0eb5103e71183f0881b056424d81cc82872b4464d8143183910161b5809488072f8c0e88d1e88033a4c688846b1d190ffe1ff8b0906a63a021ffc00f06be2c2a18bc3171891016626f833300b105d65e28d1302ea31321fec33111ad0fe6599846b16750fd62ad89c687e71a8c3f3423b8b8616942e4868504750236046839a87e30fc426b428d952e108414643f1932a0ea21ccc235085d0c8e191839887db059c83f43e7822e02521eec3dd1d310f966378c7d08d62ff21a3c495064a05fc215427b89ba0d1c13d435786ae213a18bca87069a312a0e0c13503820d5c18b811d11550f7e66081411aa90f76751846b1a250a362d0828c87b30f44521436f846a10c21a2c3d501290cde1a2833680db0d140364343868a0d0a048c36f01210d461a88090869b0d34048435386a602421afc35f01210f5629a809087a314dc048435d86ba02421a5c34b01210d961b2809086d30da404843bd88a602421a0c34101210ebe22780908753119c25c439988ce0e6201fc483007d0e6e242803e871f0e3c01f437f88fa00fa0b3c167007d0dee2bf8f74834b38b40d24001891e00021abc4f110910d26224867c868f171c50f40bb89e202ea197d09f0b690c5e1978090845f235c468822f0cd10c0609988110ee2303a170cd510b6635ca082c1050121091e0ea83a8848b0dfc1aa41b7837206da121c481007d05960b2803e84830e6c5214235881e00fa103ca03092228e205fc0ef017d026e6a58f19013507be4ae82a7138907b659b803e83d70bbc103905c83cf43dc01f40cda2d603320eec47f007d073644e803e836f06dc12386d8836f171c12291010c8219147a086a1058a0904187416ba3e200fa080c5a50e61004e11a80bb142e0bb40ee8569020202440b58a39089e266c2d28a011382292c4a381cd002600fc2078f4710ea231c08e849323221bdc37f868703dd004e51c840d090e207400981b6839b270451c81bb10e9004e51c84870b520e142a3867d039a0f8c009881083bb0404048816b133617045e88a031472169450089c10bb621d20cbc2ed032d05ae176816b032f15a48b3416b82d605ee01f845f221905ae501899b081a16945118a4a820317040528bd1020202945018a0114ca270451c89471336124443a85a5102904060528a0317a2290c230899b14960e6c2d2810102f600fc51c8c5f21f6386c31140bb846a05ac0398803143609e45098a011362150c7b98a210af22fcc43181bb0176014c0cb81dc82d7159c176916702d507764f68101007d05ae0398a010ace327c50989b10122286c510857917e6169c431845b0376073405d803f00a6059c0b540bb8266034c60a407380e62a542b382ed22ce1e340ee81eb14d602ec2cf82430f9607b205dc09103ba07ac3c68a6b095e02ec12183fb033a1dd2039c1dd05da01cc3d5830122be32c2039c56703ba07ac176809505c201cc13b8a950122352c771813d0b66079a039c567062e08cc5f7878d03ba07ac53582ed21263edc5c58a95048602441ca87590bba01cc86d80bb0f1216bc3d6431785da49545b441eb8ace0bb40f5423585da291c50e856703ba) (q (ReplayFast.packedGroup 6 0x3cd454640e1840a0af413080030436028454886c901c2072c08f806c8397280410d80a10a8608147748541248a31dc8ad8c2f057a094461b81cb04c2000c7db82390bea17dc3328fa9158e1ca49148c6c840b30941608095187e0b841028a01043602842a0924518ee0be62a1824085c3280410d80a10a82150c1348023248a07941208c76858302541518c25057a086c0508541043a08445468c2f22be3de413642bd9402086c0508543056a30fc26981f11ec230920c6ca0109a607947b288d0814328040508c75056a0b820b2ca010e1d0286500821b05f6299417c816518ea024c04a82bd187e30347e384b718e6290425f8c710b620b0417a82b3031a1744050912485f7059463a82fb18ee31942888a4e85f70be463a80951e2a0af461f42f9940231d47db82e08583280440c8c0c82cb086c91e8269011e008c27382f918e6128c1608c3f02ca025451c81e51d9e21ba160c2c118e90be65008c75082e320c15c82e1987e0b0604a82bd8432088c10f8c2f151a29e4612429f894a12745204269a4ae086e62e821b18ea2a440538c648437086c61f8c5d06ca1f14546421b878e309462e8365033a2a320b2ca0102ca139492782b482cb28040b28a8d18ea0ad42b38507185e086c04a41659402059407d82b50ace1434025908882cb28040b2829f0ace0ad20b2cc75151a0d9462e408f82ca023c509802304d20ade2ac8a1c82cb05940478a13004609a65008a17012a218c13c811704422bbc64c82b5128a2c040f0819d1b5905961108a01011e284c01180950556079443184f10bba26c415b811705e605940ae8ad7088e25141598ee904d213544f6916503450ade5328a1b01021c041778efb0e2249f450e42ab8a5e48f41e84221801222ea0cfc00911690396004880c811f218c500808f0976139c01189b10b4a06ec87091ab0dfe1a8c3f380951402326450e85590025023e22888628047023c41e84511402024c04782210046039441e82ab1361039608784bb088e16c4177858d05c625dc0ac81671342127c2384023907a023c25d84e708ae1794500808f107a115c11084bb09ce0adc232802309460e4426488970dee1ba41254023856e0bec17c883d08ae438437c86e30dee1b5c0dd8a01012616cc22b84bb0b52128c33e802308860df47bc8d7f082e2e2c6c08b8f1a8e03940cf42b7907a115c0bc82ab837635f2125d20302b218ec0b3422185ee023c25d84e7057a20f210ac62f099908260a88e290442087c57481759e660aaa0a8c2150426084459e8f331cdd047e0a981511819023e047899681230c9409a8090811f023c23190ca811f26245008179107a05d404a8345022e0f4408f899b09ca023c57782b51eca2c0208fc83d0266227c08f81b3181905d641e832502ea20f4192889f05e60f9c0b2c165012505d60b7811f02662a4463a4165967a16cc59c410f80122262049c10f02ca024c6de81750a861012102c1e5134905d675280951402024c6de821f044208547258b0f1f220012049c17502ca150429081650a82063c7748c61012a3a940498089000a14a410d859d0b8a2c3a0bac16502ea3a942a1819998c23d620bac093021e14bc04a82c11a7a0e2c75c924e82172804104409382ca043c41e8095058208e4176810b0a8606640f28dbd1e7207d40258033009e01445878bc502ea03840498fd100d9066608788748217042c752809505da3cac8af8005043208547258b831b79042e0b2854114ca344c102810f04964724121859d0a520b34660810b0332128433d424384860e6c1ed80388137026c0f84177848204d45f9416582ca3a8474780a71d09059615b8165021e05da160c10f04950ade0b28464849f0d04409416588be05940f38205821e11642144165a362044a0a7c3250662284a087c14f021e044a0a7ca01021e2c3c6aa8153029a2fd47508c4d08c20434835913d109a053c7ce8e791b7a2f140b78fc71c9608747c9414f821e2c3c0998d55029a3132087cd55021e3a840a4814f19823e9c626410f840a093c7bc8461056e0f7c6268049137a460c0998f21021e4a8c0648efd19060f740b242b794020814230824f1ef235547d38d3d189a06140ba808b0376041a127cacd08c608168d8807900f6313400d80c5027e0f7a0bbc24b040a31340bb8acc849728040d888a0840b04cc2ee8ce305660bd419e8e8506ae118c042417788c605dc1028e4a82ef280404a84bb153a044c6a5807900f62f146aa801b006603140bb8fa3027e064c66042059402046c23282b5040a17740698ce30901081688f824e836f0f54527407180e208d42178a0108be118440c822d02f7111c082852f0b660b8441d834d1a9d04be50081c3056d04ae6f38add04ba377a046ca0108be20642308a41012a02cc0f88d230b6634b41e8899d10ee256c4e181b7119101c60f3812d040a05ec1cc846100f201c42d685b305660c540894071825a08d41cc846100f205ec17a812b011a025416085cb0b6214142e58235048e092c0388885025e44bc8af42c1825a08d41cc846100f205ec095808d19c60acc1238e3f07f6290404a83d9058215e459e8b4b15ba11fc4d342c1822e21fa125c5cb046a091c8ac807194022da413a841700e2090a102c235049600920dcca01148206ec4e541b78372124c08e8451036e08142c9868d0581) (ReplayFast.packedGroup 6 0x2be05780611d020d6c3128092815f02bc030409b855e391a030c0610b7616e42a085cb01ee026c04992490849026e2dc85cd0b9616ec2a09275017239346a5809b1b7e09dc7b0842881ef01842dd85410b7210141ee809301ee03ec78c8d4b088501860308ea71906105c07c827d1d56025409b8e33021a047c0d18e9b0a962942086c0611d4e320c20b827d01f23aac0c08095026e38cc0498a610342068c74d88dd1e16152c0868ea90b7206942e583b5141106960e7825305f104de726915f000a04dc82d87690a26012c0e98ea90a8607d20d1c3db190d06860308ea701f23aac10481898ade08fa0c0cc83082e4ab484c85df02a306b4169406180c2120c5274137a0b640e43b440618af2126c7488061026e3f04166843f198504de0868ea902a2322c09b85b882a3150c1a041378b9a457c1d7810b22b6100a086c52f0b7503e620b910a81ef05cc05cce8706be2c42057c0af161608f474040af814e0974584409788b621e202ac0550bda00940b2844a80ab060c2e585af1919005e6b78016805f230c0e788ae805302e407b815102c5005e1aa810d0a8a13a400e802900562d8c0178181019203142cf82350752005c024c5dd09ad005e012801707f602ba017c355021a15141aa810d018a00ac014801d16c6021407c8097005e142c02483fb00aa4a8c1f8816680ab0074014802b16c600bc285810d06aa021404b804907f6135c2e781810056007409b809500aa07241714055959a034c1638054805f04341aa80c9005e021404b80f909d20074014802b16c6060406280c703a6140c8db81370312268c2c09167072a068416d848d012a225406988cd05720a9c61e41a183a6135c0e482e8821f168c2d2810e8313032404283550a0611b4064802f015200ac00e8355010a025c28191b7026e074c07c887d0b720dfc174848d05920a0a04bc4e9003a00a40158b63019203142e585cd0bba142c2368f3910fa009404b4181821a0d542a284e9040905ce1b480b1161505461a681a682930fdc865410d841603140159121041600a4015801d111614b40648fb081ef029c11e8afe81732bf472f825d1cc102867158a4080df002445b405183761102027c9590566280a024c5650a8900ce2e6833c8047013c0198023009202940378051154d01be0868f9d1a7a3f6c06c8ab5039a0fe43d7839280a3118459c843b165101260118461014a0284019804f00de3fac7998fbb1ef23e9c86580c905ae0124861872f03e24a240e982f504e608d419185cb21363d7483180511a8e34d46478d7f1b0635e46b881a11a81014602884591dce3b6c21d8ce680a3014405c830d029209ba028cee70292339a024c0a10066008c7d3846105ae3de486580491e6605cc177818905be09b401240238066008c0998f7905de2592011c0a10066013c0118ae900de2c041088ad700a2430c7748c6122d607c45ea83b3038a074c590816f03022bd44f98a7680470284019804f00de024c0a885af0a820f7c20282051e2a0bb459f83110266460c56b81a5056603dc1ca824103460794011898082a32ba4037815106222b5a0fbc0931bc616cc6f040a18066024c050804903ee0a44099918309c60b1c3484291812600cc0508feb018e0b1c148915f041e4a6c16c4291806611840fb804904162d82050c033009e02842308b3900de024c94c8ad705962a9c561814906d5028605082910a820df2148c29109c6083a016ca0100591176500845c88b7280422d406b940201aa083ca01020d08be500822e8603280418043f594020fd2066ca01019907be50081ee88e3280446f445f940245b20e1ca01038506c650081b08887280455444299402134a20cca01110d10165008fb687cf28043a043df94023f1a1eeca0111350f66500855c8793280471d43c79402398a1cdca011b2d06d650081b4870f28045c54365940223421a2ca0124890cc65008cf4862b280441f42fb9402424a170ca01114d0b0650089b0857b28044d642b99402229215aca01138109f650082b884d32804404426194022112128ca01108d08fe50089c6843728044df420994022712102ca010569078e500891483ab280449341cb940220a20baca011251052e50089ba823f28044e540e19402270a050c06f25322b5c580821f167a15040c683870a82457c136804d09c6460c11f406f8a862a5403785211402028459e8ad7043e2c0414882b5208245843ab873881433fac06389bd09c60444462406f8a8601bc1048d951bc62b5c10c817480df280454a854300de0ad464889bd01c101be05082f5152a150c037833d01c32cf45748219160101be799806e81432a54099406f84c20bd4050806f0621028654a915680df11841c1404f809e01941be404f812616cc03280848067024c10d80a10b66150c102803303c607d2019c03318da08140508a9104d200ac01781d50832319421b8c728067038461f8205023e2a3401981d1051e30ba019c21b0142150c102811f151a038461f80eb070a0af411c8093152207d4019804f18ba000c56587290c0a17e4037806d042e052c61782cb17d9047e102821b0142150c02581f50436028463283c9023e199c10282bd047215040e281d3186e2b1c2bc8c76823f038461f820514f230bc13e8093181a03bc632805d049a064c0ca8bed05923152070c20501c2))))) (q (q (q (ReplayFast.packedGroup 6 0x13c40cc80b91d7201c4005846109ce00b4223803306ee0dc4049804114b2353c55e8d231aa2011427b825b063a32240088be702de362c4268b87075638bc30286ab00c60cda020c00b00e200b423080b900660dc404983771d72011c65f8cbd1936096c0088be702de362c426804116e1011e0058071005a118405c803306e2024c07883771546064c023883d012a07946dd8db915a20f0c0e38d37087e17d443f8dc1049203e42b98dc4808f002c230803306e2024c1bb8eb9028e00445f38ae1161605bc6c5884d008229ba019c5b70e660e9c0618147028202fc02d8033008d030e278883d012a07941c58dc2817f3e3458a40b9817204fc0d5877d05a102e601684f1022a3d0a059c5cd1de629ea057c00b01471184233409780f601e4063801d0036083c7f040718016119401684f100e215142db85cd0562210400f407180161194473802d09e2111c05e85451d7216dc2e585cd0b3e0b54071915f0216030c173402d805a02bc04b8071023e293c0dd83411aa101c604b802d015e128c0388341041206ec05c809480e302bc251800b005a01c42324097801600b423280af10f221fc1a084a300e33a4c1448c8303ce464c235402d815e01c400584610a86139c2338097005a3e64431887f10f60d2400083e319a62abc69d402d996e150c2db85cd0016118422380a3134a2884528802d2446077c2ad8cd8814702cc160823f0ade028a059c00b088e06ec88a82f70fed02be0388a3b01660d042bc80ae816721bc4cb800b08c2150c0ad85b703be27c202bc057012901c651c80710016118422e887480e302fc038887710da0d0425180951d26002c2328289082e08d411681d9048e2c2c8ee800480e302fc06d80e1148206ec0058465012a045c05980d5053e01c206dc00b08ca036c1448417046a076416882431a7a0a7206dc00b08ca02fc06a8341053e128c1168453120103561a08e92817f002c4cc8a350436291443988ed0376128c50a8461120e02e608b8d5901672af4641807a815b480c0b681590de9029e65f8d510282312a04cc5690a5501861a68e4680b73de40198da080af06ec7648ecf013e1b7c10e83f2803f002c2308d4b236201ec03c909f045a0314064801b003e024c93d888f005e02a41db404b83e20de40d88da2808f0594602403b833a0c5a01ac2f70016118c0bd8aa3006a045c01d8e471d260e7c05f84a704a100ee1a68e451d120f3c05f4035953e2c4c21f8b0a80172b340538035001600ec03085bb0a860dd40f88095007236ec21d843716d623846e0403989620e9201ac03b040900c60f780948017002c2dd8541014d005e81c91731ebe324402580170061002e053803b0b76150c2978acd040a024c0058035007204dc7274039959a00e201ac03b03e2018425e88d7086e36ea005c5bb0a8614bc566803b040a011c2d481db00160e1401a80a5071e129402b400b8af2032406d800b07c1015e2df85d909ce1ee42f4901d04823c2c7a0829a80172b3401d85bb0a86076c2dc85cd0b960814049875302060bdc1da803500ae02b40054057807607c402385bf14c608bc6e2403b807603642dd80a70a8602e402b84ef05a900ee01d805700b6021417d829305a100ee02d8057000a00ec723828f161500ee02b8005159a018405380b900b6021406a80df086e3a4c7578b131d12393c18e8f9501d600ea02dc0d501be029c2dd83750126015c16a8057000a016c56680611f4e10d40598997142603cc210812102463a047458d4f1d120f3c14580f1013103ce62784371895037e5668057059d035605380b900ae418c16840a7959a029a059c4c7097a356202bc0b300ae0f7c20286b480af03542dc85cd0b9616ec5668057080503562dd8acd01a902ce56685b90b7601842e585cd016603568af8541014d02ce1e4827504e629e41ef8405055a456c049854102e502c654183e909ba267a023c5bb016202e452780b1159a150c29780b3012a26945258a4103ca112451080a5008e3b1406a8036816302c4059cacd00c102c656682ea80af150c0534047812a024c1e383fb195602e485680df016602c400285bb06ea015c52780470a32476a06fc5430b7502ce0f880b3025d035626180608017150c499852f000a02e41e6828900160c8428c83430d621afc1c68881071217042a483a116f2090205bca09141615bc50340ad8172457c058820f22a6007405680b707460352036c1e112bd00ee28985191d5a0d0c1ba86b716263a242ff8217007500d6005805d014e02e403080f301ee03ec66a8cab04623a740a88b670d323e5414080df01fa2f1c0be8b13021a00d403685f50cca092412b8193032239f466282df059a38d4384800481f7018405380b9001603cc07d815101f23a7c1ed84b7087606b466441518af23aba07dc0f3014e024c07d810c826f3ab42a181f108523d846e0410d9ab2354c1ed80398072054425b40fb8172018426388dc81ef392472783db096e06b421d8cb481e7002c21b80608163457c8a98d1f0b71002e053800b012602e466a8e9300c202c425f8d50817315042dd40b1995642b4057c8dd1d2d002e030800b098e3542005cd51014e0254723814b054a1fb43f980f3073e002c7498c8316b23a5c2dd854111b9002e1e2800b0d961842053c061015e02c405385770125029e05384371d11) (ReplayFast.packedGroup 6 0x31aa074c095107a266c4c48117026a03a459391b118c503a64cd8989026a025441e811701a6038e04a8dd7164e019c01c40d5819a03640368311012a0f542b7850f02ee287478582f110f5033604a80d907aa01b42b7850f143a3c2c43d8121022e0c9406681df033a0b1406a8a930d1a0cec36e83471411033650e887b064a025408b812107aa033406f8add03c247844af40d98ade038c06c89a081c701b42878b9081b3036413c850f1f32062403684e70a1e038c46e407380e6036a071c1bb08ae036c0b085d32265036e0dd845707a61e0206cc06d012a06242b7850f04822874785923d10f6079409088dd1f7e06ec22b869d0dee1e04039c5d31e9501b604a856f0a1e16fc67b806d152a0294785824111ba0364504406d8ade01b404a83d50a1e3c2c43d8241022e0ef41a081e501b501b60398095031215bc28785bf040a038c1ea80e901d601b478540e9831216fc071850f012a0f54074844719ee15bc8b98f5f1922109c43d895f11ba121c25282a70b3503ae6d982a712bd03a667b809506360d841fd88b903e200e409540e399ee025454a80a508c224cc071899b10ea256451c82070b4a108a071c095007207c429984191bce0f9c228829681c310d4217811b046a122c54b40dfa362189423e8c62819b03348d88c6a81b703340ce8dde81b314cc1294055893a24ba002c055000900a6014800481ab0a8400240cd83160012061c1a9000902fe88c8004817306f400240b38e7e0012057c2cb0009029e1638004814716bc002409b8b66001204cc2c90009025e2d8800481270024448408f822e0c94591407586fa001a038c2c1009642c2035c99710aa2072031c1e30242072a030cb41044639c202dc487091627fa025c2c1008f00844a24045811e2192020c2c1128a0084187403f822e2a3c542832504c900ee00282ef223100d67bc85cf12c900ce6098725180629e410c8c008057043c0048497005632dc1b9402d949210a40d98497133600ac7fd913909f500ae2ee855721b1006e00484970056006c019820480570024015802d006720f40cb8ab9178203a2016c1330366300a015c1330012125c0f88c1b06f2006e0d9830f0d3a1b5c8bf4011826608e4069800b0022006c1028021012a007c0f880391835007e11c8279022e2a146a5807900f6067418382fc8037004400580d30266008411c8205036a300a008c83d0472034c04a800b054e04cc1028a57102e00240f0823919a624b2005c261012a034c0bc81e1058a1a3436e82c1233a0ae2003c005010a16cc092400580223cec0058463012a001408d800700360c9c79891d3012e427c0df80c5012604fc00f804b014e003c01c8db8803f002c2318f3b23a6352c08d8c81047200cc12c8aed03821dc200dc007000a046c04a801119023cec00584630bba006c2a2803b104e00b406c84051bf200ac01a83ef0126007c56880d3056600e201dc00b08c634f409f83df0076012c0f8811715a2063457d403b8236320401d402da1ce00b201dc15f01a500b600880950036001408d8c810bba0b54015802d006a13f402583cb028610a458f8138806b3204005846300822f9c1ab402d8016118c22f82ad022500ae00584631e7615141068c8122d607c41cb82390226268c5f383570065006e008800502363cec0058463088e006c5f3802b15de08140d88afb00c20d8a015c011000a3204069401b8022002c2318113099e001408d8c811a7a00fc93c818501a5001e002811b012a0044640800b08c6177400d8079000e3e0c0158eb907fe34f404980d3099e061401f83b1166100ae0158f49202e3382003c00b08c6006c03c8c61000e3b8c168829305f6044a003cc810016118c6308f3b0a8a006c03c811b041a147c2cf8113090a045417d802d17ce01141ab4005812a004479d800b08c6011c02d8545019a00140038111065a3c3a003c00b0022320404a805b008e033400283110266118c8d885dd05ea17440b7884d1efe044c267806b122e00d413682df089d001600584631e761514287803b183a00146a5909f0006312c624875f0125001660e800b08c62a1c0038213080a0f7c00282ad08ee024a02dc0470022320400584630bba3e0c04b8ce302660c5a023c0950022320400584630bba081403180471f06025c02d84e3194a1c8c2858ee3022615945b6820e80c70814640800b08c613c40f88063022e01c41b281e51ed63d9409a8e4480e3002c2318c1d23622b4202dc2050016118c61c847b0061011e0058463040a10a461c91b115f60184722401f86a6026a008c011003e011c005816502f5011e0578011808e007c008805b00e2044c47382d104be147c2db85cd1a9101c602382d280c70814025405b808e01d400885410b6e002c230804701660b4a023c011008e150402d801f06f9016e0058047002215042db87730b9a172c230818f06060c144c98d4921320bec02d859d09d6484401281dd077e0b7c19f8bc1003e0a7c6ba405b802215047da8524808f0044005804707f611bc2d6877300b6082c1ee80630b3a149427c804680c744bc5af80990049016e023846f0b9a0b540d58d48808f044c00fc011003e0bcc00584610a82016c2db401f8016028c005801f08c9011612d8379223e1dc2020c02d090900ce65e8c49177e42fc6a7402d961208747224011805a)) (q (ReplayFast.packedGroup 6 0x1c00880928083009c02080070976139c0dd802708ae34e40b0809f0d3a01943f38f4b05460bdc0b6809502661c92020c007037612ec273835900821ba41109115081a3b0a020c0070976139c37b9072805f001c0a784e7022e027c0ab8215044217c41f186210d42010455789ec80530f441314027800e288408f80270bba1024226923d0b6a025408b806909fa02544b181c303c20b14093868b026a198c52582290aca327c0db4027800e139c22680571481006609885910b2645ea00ac00701c9003e1108007801e001c67b400f804e00a4007801514d210ca007c01902ca009c007802f1ae20d2c6b3402f86ba0d446b2400f800e36046bb800f1ad90066003805100320bcc014c00700ea009c028846f000e037a013c00708c201442da401988c216d200ac051000e16d4230801901c2005400380748033005411a800719ee0a2402885b5085a1184177858d08de273c1e08ce9014212940304015802a014400385b508c20bfa00ac051000e16d4230862500a2001c2da84611a9610b43418aab0b3a0674284823519ee0a2400a894d014e01ac8e484a50119005602880070b6a11846a5842d0d0600540138aab080216740ce850902520062013c411046a02a40a2401980a2001c2da842d0d062aac2308401017a08d467b828908220e4c017805507ca148c76e8141049d005602880070b6a1184064807a800f026c21a811b000e02940288f5d152a026c2178407046a00648db82ef025a2f448ba837b01662d5417b840f004e077c79c8159002a001c05280290b52175c3a186e91f7e265c24e87208053170c02d8a971349005604d842f046a001c05280511eba2a545e885c30a5e090405b848b0029009e00380a5152a26e42b54019813610bc2098ff7000e02940288f5d05b20e04042801901ae0c14118820f195a0b5a00cc09b07020214003842f046a02940288f5d017a0fc41e38cab041e0342003c09b01c60064062852f00a2009c02f8f9d190602ac003842f08de0f742098ff700520fec27e87f503620ff454c829f08e2361200cc0e30136014400c8007085e11bc11a80cf0091006601380e30136014400c81e91f3a239c003401981c6001c0438089004e0b6400c805100fe2d54555804d07f60eec27e85cf144d022604d805107e202aa043c0e3004e0b6404d852f00a2035c18282d7041e03d413e872f000e00a4473843101b1009e04d84348033038c04d8089004e021c065918b027e006432b82990ea9017e04d80c50192017c02440e381360c6a070ccf70c4a037e0b2810481b306c42148f611531033e209805105120f5c1d481af1fb610ac06582d71d66082c0e887f5235d02ae11a807f813610ba035c06b1dda3b341a58eda80d701ac1ae83511d8d01ae76a800f1dc10186073836680ab0a246c481f900a9014602885cb014a025c0cd80a30489014605185dd012e037c04a80eb00c20a8c1ef8405229612dc03580e9094a01440bc82b5029607942288de5087a3cd41c1406b8bba025c50589a51496290408f8ec5092216940dd845114b642c2030c0eb012a037c2ee809700c2282c4d28a4b1482047c76281e50376114452d80e080c301847bc80eb012a037c2ee85bf00d605e415a814b057a079422884a30abe124405582b900fe3682035c0eb01be17740678997133625fc0dd84510b421244035406181d6038c07485dd012e01840dc844480c303ac07180e9012a177404b84a500a2052c228806101b1014607585dd012e033c028899681d720f413080cf10fd03a604b839881c7025406f80a30bba025c144823506de091c7ef82010672087c54c40d98146025c22884a31de1033e06780df17a2036206fc0a30bba172c04b8a95191a10e41b040d98b4a17742df8875128e081c40a8a38819f02542d285dd012e16fc27881e501b2033c5e880df10b227f40dd8451103a34a42438ee918c2109a06cc5bf01b2157c06fc09701c103662e685dd012e21644fe81bb08a2128c1a740d58236108421a8264819b2b3c7bc8639172a36b46d383291b5101ce01c842922361c2c34782c500db3d940bc402b80da03542b785bf0a5e268404a823f10f6143c2a1824101b2257c0f280a3019a3efc162869d0d161c1c14a85c717a202941598a1d119a01cc01588dc819b01b406a856f0b7e14bc4d08095047e21ec2878543048203644af80cd023a233417a837a81b305742b8814d04f503567cb856f13420354036809b0a5e143c11f809512be045c15381e10452198434382c50236048421a8bf281ab143c7cc850f00da033406c8095022e035206cc0a3013601e403d8f79033a1f1400e80c704da472c16e8759235d03561a0806d01360ef459540cd8ade01b404a82f713421694051852f0a1e16fc11f80cd0a860904135895f05da035450e8adf09fa02da06ac06d0ade028c04d80a516ee282466b8398819b21ec11f80a3013614bc28791af022e13c4066841b00260c6c102895f077a0a9c0b140cd90f6268411f82f7143a0484066895f10ae3672066c09b0146143c0c191ae80db033404a80d907aa01b40c480d501d2037c08d80d301d6045c09080e3142e0c640ae911f128903ae43a886303ca04d46eb40df812a0f54074809507aa143c06f80eb0a2e03c40bb8b2681e3045c1a6811910e903ae5978ddf022e0aea06fd1b101be) (q (ReplayFast.packedGroup 6 0x267c7ad81350a5e25fc24a80238f262682010c9a5000e26242df8001014614bc010899f15be13f44bf4021800e262400080a3013614bc7ad813513421e4c76b8007131200040518b1f12fe0ccc297864b0a9a08ac1f6401f800e262200ec5410001005e2a18000801b026c000400b85da000404d85430ace045c1928043000b15e45a240038006001c00091b10a8200c42a18feb023602542978133006a3bf449980728007070c0018007012a01b40258001013606c431c8121013200140f88039063d0016003804b0002026c2a1853d000a0c94018906f005631ea001c001001600341ba801703623de400380010a8607c4025809500da00e40908023000630841948c22802f070c000800d0a8200c42d3854306ea16fc03280070852012c04a81f1031a09fc1518001013614bc6948c27251637540fb8ddb01de06541cd83350656107402e83c3044e3c8c12681fd02120952006c00700960254000809b1a96005c03c81b100f6007419280c7003e0034613812102f1003604d8211001a08dc5ce401f8002026c7b283091ddd003604d806306ca30c429e820e801706c404a8001013603046b08c0701aa3572000c001001a1ff4003800b106621fc2df88630002177400f800d107a09e404a8205002200ec1778df710b212541434001800e002c0008833004a0042000c007001a002c43f886f10c621ec01080531a760002010c007001621bc431887f02ca034c3e3401f80160982006c007001620f443f886310ea096c00688591782125403e400d800e002c43a883d001a21fc12d80950b7e09844318839003e06c4102877b03e2106415584e70b1a3c4414680972515007e003800b10ea20f4006887f04b616fc2b483eb09ce447c08d8715152d0036005883d002a003424b812310fe21d42df87510d3a001c0058261002a04cc41e809504b600a491e8165061e2ffc1518032801b205c005c007004248f4005800d0242046c0698095022e007c033911f000e48f42ee8ce3142e0aac1b6401f800e008491e80950016034c2ee801f0b7e003409082c1023608144a282ef07d600ec2ab89ed050e122c0b381868043001c00f85bf001a002c09082c10b4a139c04581bb00424a740384021800e002c069800d02420b0404581bb003e008405d8a168043001c04a84e70b7e0b042d281e500423fec17b920302da056424f823a8043001c15b401f800e00341d6800a801b001c00580d302f2003400f899705ee06ec056401f800e003417b800b003e034c04a82ab13360bbc6588aef017d007e91e85dd003e06741978473000e002c069809500ce00d46468038803f001c00682f70016046c06982ef196202bc1b34013800e0d62006c007001600342738997134a262422b89b702824452006c013000e1774005923d040a0034010891f131205e404a91a50d3a1b5c00f803b12fd00860038011100d004e4d280071312268400385a90016046c00985d701a642cc17a8aed14ca025416180b915de11d2009c44d00161d0c36b8013247a25fc00fc4950829004e00385dd0566034a006c007088e053c2ee85b48017001c0058989134a004c006923d2222265a006c0070026002c0bc8989012a045c192800d02ae17c47a7400d800e0034176800b02f226240d981bb113e265c2ee84fd15de25fc4d0899b0f22102423c82028027003417682f71962001c17b8013001a294c8e482ed001605e404a80af0166007c4f2915115760c24392401f800e004c0068a53001626942df8989012a1d5c4cd8fc3003e0a8c1988021004e0fac4cb4021800e05e47b9889f1dae09c200fc007001605e44d2800d003e04cc3c7889e803f001c4d091c91312059c57c8027081625fc4cb82ab0405004e003800b001a2684529823305da05e44c480951ef20e1c65880b314f21d5c13b899b12ca172c2b4889f19ca16d44bf81b3088e0162006c00b001a01b404a400d800e003410280950026310c05a80391b65004e04a800d0016004c00384e7123e26940bc899b132e16fc07f4013812a003400582ab13350036003800b001a265c4d2898902f206ec3e3400d800e002c48f800d0dd60042006c007001626942d48179123e081404a80212376007c01584e30e4607fc4cf400b800e003416080130bba1024226923d012a01040ba800b03c2049c0bf8135057a3da415a4041800e02540068013247a0b04226840900821ff415a4041800e0b040f28135024d009e0b68ced0495004e003800d0582004c04a8027056a07940414027800e0034160801308ae139c00c8041004e0fd415e805307220ae2020c007001a0b04009845709ce0f6400c401382960036003805109ce004c0b8805100260104013800d000e155c273844d0b52056c0b081df0e860bb402a91e51cd101561bd88dd2281014604a8013247a0c9408b804d00a2015c10285dd247a00ec02a4057800e004444a403b85de21047b4803b03e204f202ac007040a493400c84950912339449c809d02ce0bbc42081e103d62b3a028c007002648f419281170bba13f417691670eb2155c00c849519ca280c03383d1026a2c9a026c4970366027a009c0070082284c2ee923d0b6a111c04a8117009a001c50e80950bba13f4009831907a21d3a026c007012a012c4a281e1058a1a2c34686870cc617c434e822502aa0c2c0fd89c88093) (ReplayFast.packedGroup 5 0x5bc0048123002e0094002887e804b005c000809b0a1e00ac18980218af231ea008c0010136059432a8c0e800702540038003002205d40018895000e008400b80030126000404d82050016048c099802510563102012c01707ce001622680048043001c001800b001a224c0ea8429040a04cc3bf8830800b045c02640038006258c005800d000602540e181e1000e000429783b9149621fc16280170d16045c4bd4003812a008c010802b0b7e143c00580250066000400b852f0136000c06e82f7000a3da4177816d1bee12241438832800b0c9401340038002026c00b850f07ce000c2268117000900ce0128021001a002c2148037024200ca01bc00d10e900ce000820503e2002c01c82c5154a1a1c066869d02a60c3a012c033004200ac0058025006b04841304025800e000404d852f040a005c287800b006a077c0f081cb064a045c0128003007e2d1415484e31e6d00d613080070002026c2978205002e143c1928117004a000c01f8ad909c632448b9860e8067003415a4021812a00840118007058200ac006850f1ed207c447d8205008e36d2010c00b003e0084003891c8043001c160802b0b7e011c06e82f7128a0bbc143848b02d9007e00389ec801b001c005800d003e008404a853303ca00d4024803313d900d6003800d003e00ac005809503ca14cc010850f006a002445582ed0166157c01e872c806b001c00680211c3a001c006801f001602540f28533004202043808efb0e2200cc07689ea8067157c01580370e5a122c0f640218046003458f800e803f00340038a20801b002c04a800d0236048401090b7006620d400f911f10b5007e005809503ca14cc24a801e8067008c0f2853318ce1c2c3478b1f057e0a1442d40218046002c0068121012a14cc2df8021163e2b7c42c402381460002010c00b001a048c0908816803f157c01b400d80160254006801f0a6607947df84dd058a1a3436e887f0e861c342d3802b0baa146c2049116801b002c04a800d003f07940b4400d83ca2d4a005c09500160004010853d133d002e006801f0016005c4cd400b801600ac4d2400b800e008c287801f13362624036800b1079008e1ea850f00462694015883d004f045c012c025068a1f145a240259ce61bc40b14023800200840038543107a0c944c440219336007e4d2801f0042081427881f102f201dc00080a3013600e46d780231eb627ea011c001013605e40108077040a13c40f880391b5e16fc00f8ed30a5e02c420f8da68043001c4d2800101460084015899f004a008c1598ed68047001c4c480010136028c7ad81350a5e008a012c0071312000404d80a30056)))) (q (q (ReplayFast.packedGroup 4 0x1c006819f0012002c04a88c7000a21d2006c023000e0034000809b0016025426d83e304420004297813504ce04ec35c8817022e0242006c00709ce02540038221000e002c06980288013002c15a8009012a0034000800700460b042978541026a099c58f82b8801b000c1044009800e0ad4160800b057a025401a81f28007003400482b5000e00241608095002e000c0078053057a05fc000809b04c2019c047400f801e003400482b4801f003c003800b00120b0409180010136005c287813300220084015811e8023001c18a400f800e0254000809b002e0024160850f04d2041c09982e1022e0c940158a8f0de231ea004c00f0012002c001800d118e0bd400d80111495006e01182b280232f440088d63002b001c50b40119492169438d8101148e1d0c634400f800e00240018017001e004400d801500a633a41fd8045089221ba00ac01508aa203a00dc01715de0c4c00a4011801e005c1de400f800e0254000809b0006005c004800b0036045c00880c315de04cc5478121001d0046003801700060094099800f01a60042012c0170002026c029806703ad006e0118ce3102d0026003816f0266000404d8009012a0034005802510ea006c51c84570601006e003800d001602540b78133004a21d400481230b4a00b400d4025800e) (ReplayFast.packedGroup 3 0x34004800b00363e04010401b8036280c1ce817f17a219e2010c001012a026c007803903e208146d7832510e9007e00080950136003c006800900661254501802310ea052400d82a70626045c03d82051605005604a800f001a002c000852f026a079400a85c709121404385868f058a046c0b54015800214bc0148bb907d1003e00a800b012a0084000809b001a432c00580950a5e0024012811702ba003c17a802d05ca006c00f4021800214bc01989710041008e011804e800f001c5094033800e139a016c023000e1e42015c0070581009e003806e804b001c4314021800e2872008c0071435003e0038944801b)) (q (ReplayFast.packedGroup 2 0x3e0018878801b000c5274005802e000600680010a7a000c43c800f001a000429e809b0a5e002c04a8003022e08240088325000a232c7d98aef006208140b1400f801a000429e800314760034000853d001602540018209002221e409081bb005d003665b800f00160054006812110e9003600a801f001e) (q (ReplayFast.packedGroup 1 0x1254503400780060034019800f000e00240028a35000e00cc00584691205002600284a30016036c0044007802600cc0158027000e06ec88a82f70159) (ReplayFast.packedGroup 0 0x801d0006004443c8001000a001c001844d001604845158bd10032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30660 : (runProg 6 (evenMask 217) (s30660,get4 s30660 0) p30660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h110 h117 h120 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u91 Z3048 91) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z5739 u117 117),Z940,Z940⟩,⟨(R Z2080 u120 120),(R Z7069 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z6734,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7181 u99 99),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3550,(R (R (R Z7741 u28 28) u98 98) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R Z386 u80 80),(R Z5172 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6834,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2586,(R Z7312 u98 98),Z2586,Z2586⟩,Z3775⟩,⟨⟨Z683,(R (R Z5372 u90 90) u127 127),Z683,Z683⟩,⟨(R Z1869 u99 99),Z6926,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7481 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4758 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R (R (R Z5787 u56 56) u120 120) u127 127),Z986,Z986⟩,⟨Z2151,(R Z7087 u98 98),Z2151,Z2151⟩,⟨Z3425,(R Z7616 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z290,Z4981,Z290,Z290⟩,⟨(R u71 Z1175 71),(R Z6756 u98 98),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2406 43),Z7211,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3618,(R Z7759 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z456,(R (R Z5207 u90 90) u127 127),Z456,Z456⟩,⟨(R u1 Z1672 1),(R Z6858 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z7400 u80 80),Z2646,Z2646⟩,Z3824⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1926,(R Z6964 u99 99),Z1926,Z1926⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7508,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4828 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1088,Z1088⟩,⟨(R u43 Z2209 43),Z7124,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3454,Z7674,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z318 71),(R Z5038 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z6786 u80 80) u99 99),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2463,(R Z7252 u28 28),Z2463,Z2463⟩,⟨Z3665,Z7794,Z3665,Z3665⟩⟩,⟨⟨Z547,Z5272,Z547,Z547⟩,⟨(R u43 Z1773 43),Z6878,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u124 Z2700 124),(R Z7429 u80 80),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3881⟩,⟨⟨Z782,(R (R Z5640 u56 56) u120 120),Z782,Z782⟩,⟨(R u7 Z1981 7),(R (R Z6994 u28 28) u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7528 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4475⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4864 u76 76) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z6555 u28 28),Z1114,Z1114⟩,⟨(R u124 Z2282 124),(R Z7149 u98 98),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3509,(R Z7708 u98 98),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5078 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z6807,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R u57 Z2516 57),(R Z7276 u99 99),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3716,(R Z7830 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5309 u117 117) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1832,(R Z6894 u99 99),Z1832,Z1832⟩,⟨(R u62 Z2790 62),(R Z7457 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4022 u76 76)⟩,⟨⟨Z875,(R (R (R Z5702 u56 56) u117 117) u120 120),Z875,Z875⟩,⟨(R Z2024 u99 99),Z7039,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3306 126),Z7557,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4738 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z7074 u80 80) u98 98),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3380,(R Z7595 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6740 u98 98),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2354 62),(R (R Z7192 u28 28) u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3566,(R (R Z7745 u28 28) u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1614,(R (R Z6840 u28 28) u98 98),Z1614,Z1614⟩,⟨(R (R Z2610 u98 98) u122 122),Z7337,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3782⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1893,(R (R Z6938 u80 80) u98 98),Z1893,Z1893⟩,⟨(R u57 Z2936 57),(R Z7486 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4771 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z996 u28 28),(R (R Z5825 u56 56) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2161,Z7096,Z2161,Z2161⟩,⟨Z3433,Z7625,Z3433,Z3433⟩⟩,⟨⟨Z294,(R (R Z4999 u56 56) u120 120),Z294,Z294⟩,⟨Z1194,Z6760,Z1194,Z1194⟩,⟨Z2425,Z7218,Z2425,Z2425⟩,⟨Z3633,(R Z7764 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z464,(R (R Z5244 u56 56) u120 120),Z464,Z464⟩,⟨Z1714,(R Z6864 u99 99),Z1714,Z1714⟩,⟨(R (R Z2663 u99 99) u123 123),(R Z7407 u80 80),(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,Z3854⟩,⟨⟨(R u71 Z746 71),Z5592,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1936,(R Z6975 u99 99),Z1936,Z1936⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7515 u99 99),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4838 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),(R (R Z5859 u117 117) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u43 Z2243 43),(R (R Z7129 u28 28) u98 98),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3469,(R Z7691 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z322 71),(R Z5046 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1373 91),(R Z6791 u80 80),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2475 u64 64),(R Z7256 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3675,(R (R Z7801 u98 98) u99 99),Z3675,Z3675⟩⟩,⟨⟨Z553,Z5285,Z553,Z553⟩,⟨Z1820,Z6882,Z1820,Z1820⟩,⟨Z2731,(R Z7440 u80 80),Z2731,Z2731⟩,Z3886⟩,⟨⟨(R u1 Z817 1),(R (R Z5649 u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),(R Z7001 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7532 u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4491⟩⟩,⟨⟨⟨Z161,(R (R (R Z4880 u56 56) u76 76) u120 120),Z161,Z161⟩,⟨Z1119,Z6714,Z1119,Z1119⟩,⟨Z2304,(R Z7155 u99 99),Z2304,Z2304⟩,⟨Z3521,(R Z7715 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z339 7),(R Z5119 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6813,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u121 Z2542 121),Z7285,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,Z7844,Z3735,Z3735⟩⟩,⟨⟨(R u93 Z641 93),(R Z5352 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1836,Z6898,Z1836,Z1836⟩,⟨(R u126 Z2818 126),(R (R Z7464 u80 80) u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4052 u84 84)⟩,⟨⟨Z887,Z5712,Z887,Z887⟩,⟨(R Z2053 u56 56),Z7044,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3321,Z7565,Z3321,Z3321⟩,(R Z4647 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4745 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R (R Z5765 u56 56) u120 120),Z971,Z971⟩,⟨(R u121 Z2117 121),(R Z7079 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z7603,Z3386,Z3386⟩⟩,⟨⟨Z267,Z4927,Z267,Z267⟩,⟨(R u71 Z1161 71),Z6745,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2362 62),(R Z7198 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3606,(R (R Z7750 u28 28) u99 99),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,(R Z6844 u28 28),Z1637,Z1637⟩,⟨Z2619,(R (R Z7355 u28 28) u99 99),Z2619,Z2619⟩,Z3801⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1902,(R Z6942 u80 80),Z1902,Z1902⟩,⟨(R u57 Z2943 57),Z7492,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4778 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1047 u29 29),(R (R Z5834 u117 117) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R Z2186 u98 98) u122 122),Z7103,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3441,(R (R Z7645 u28 28) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z302 7),Z5013,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u56 56),Z6767,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2449 u107 107),Z7223,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3644,(R (R Z7769 u98 98) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R Z488 u76 76),Z5261,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1726,(R Z6868 u99 99),Z1726,Z1726⟩,⟨Z2669,(R (R Z7413 u28 28) u80 80),Z2669,Z2669⟩,Z3873⟩,⟨⟨Z761,(R (R Z5614 u56 56) u120 120),Z761,Z761⟩,⟨Z1954,Z6979,Z1954,Z1954⟩,⟨(R u124 Z3116 124),Z7519,(R u124 Z3116 124),(R u124 Z3116 124)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1103,Z1103⟩,⟨(R u43 Z2249 43),(R Z7136 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3491,(R Z7695 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z327 71),(R Z5060 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z6796 u28 28),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z2488,Z7263,Z2488,Z2488⟩,⟨Z3692,(R Z7812 u98 98),Z3692,Z3692⟩⟩,⟨⟨Z561,Z5292,Z561,Z561⟩,⟨Z1824,(R Z6886 u80 80),Z1824,Z1824⟩,⟨Z2743,(R (R (R Z7446 u28 28) u80 80) u99 99),Z2743,Z2743⟩,Z3931⟩,⟨⟨(R u65 Z840 65),Z5666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R (R Z7009 u98 98) u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7537,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,Z4523⟩⟩,⟨⟨⟨Z165,(R (R Z4888 u76 76) u127 127),Z165,Z165⟩,⟨Z1125,(R Z6723 u98 98),Z1125,Z1125⟩,⟨Z2319,Z7163,Z2319,Z2319⟩,⟨Z3528,Z7727,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z343 7),(R Z5132 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),(R Z6819 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,Z7290,Z2560,Z2560⟩,⟨Z3754,Z7849,Z3754,Z3754⟩⟩,⟨⟨Z653,(R (R Z5359 u90 90) u117 117),Z653,Z653⟩,⟨Z1861,(R Z6907 u28 28),Z1861,Z1861⟩,⟨Z2842,(R (R Z7469 u80 80) u99 99),Z2842,Z2842⟩,Z4082⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5725,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2061,Z7050,Z2061,Z2061⟩,⟨Z3337,(R Z7578 u28 28),Z3337,Z3337⟩,(R (R Z4663 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4750 u76 76) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R Z5779 u117 117),Z977,Z977⟩,⟨(R Z2131 u107 107),Z7083,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3415,(R Z7612 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z271,(R Z4942 u90 90),Z271,Z271⟩,⟨(R u71 Z1169 71),Z6750,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2368 62),Z7204,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3613,(R Z7754 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z436 u89 89),(R Z5198 u90 90),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1657 u80 80),Z6852,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2632,(R Z7378 u99 99),Z2632,Z2632⟩,Z3808⟩,⟨⟨(R u7 Z716 7),(R Z5403 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1922 u117 117),Z6950,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),Z7498,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4789 u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z5840 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u43 Z2196 43),(R Z7118 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3447,(R Z7663 u98 98),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z314 7),(R Z5017 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6780 u80 80),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7245,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3653,(R Z7777 u99 99),Z3653,Z3653⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5265 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1735,Z6874,Z1735,Z1735⟩,⟨(R Z2689 u56 56),(R Z7420 u80 80),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3877⟩,⟨⟨Z774,Z5632,Z774,Z774⟩,⟨(R Z1974 u110 110),(R Z6985 u99 99),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u124 (R (R Z3120 u122 122) u123 123) 124),(R (R Z7523 u28 28) u98 98),(R u124 (R (R Z3120 u122 122) u123 123) 124),(R u124 (R (R Z3120 u122 122) u123 123) 124)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R (R Z6311 u28 28) u80 80),Z1109,Z1109⟩,⟨Z2257,Z7143,Z2257,Z2257⟩,⟨Z3503,Z7700,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z331 71),(R Z5067 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u124 (R u91 Z1427 91) 124),Z6802,(R u124 (R u91 Z1427 91) 124),(R u124 (R u91 Z1427 91) 124)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7270 u98 98),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3710,(R Z7823 u99 99),Z3710,Z3710⟩⟩,⟨⟨Z599,(R (R Z5300 u56 56) u120 120),Z599,Z599⟩,⟨Z1828,Z6890,Z1828,Z1828⟩,⟨(R u62 Z2777 62),(R (R Z7450 u28 28) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5688,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),Z7023,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3234 u64 64),(R Z7547 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4567⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,Z6727,Z1129,Z1129⟩,⟨Z2334,Z7168,Z2334,Z2334⟩,⟨Z3545,(R Z7736 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z364 71),(R Z5149 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1562,Z6826,Z1562,Z1562⟩,⟨Z2581,(R (R Z7300 u80 80) u99 99),Z2581,Z2581⟩,Z3760⟩,⟨⟨Z667,(R Z5365 u90 90),Z667,Z667⟩,⟨(R (R Z1865 u98 98) u99 99),Z6920,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7474 u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4119 u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5731 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2074,(R Z7061 u99 99),Z2074,Z2074⟩,⟨Z3353,Z7586,Z3353,Z3353⟩,(R (R Z4683 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u27 27),(R (R Z5740 u56 56) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2081 u120 120),(R Z7071 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3373,(R Z7592 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z6735,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7186,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3551,(R (R Z7742 u28 28) u98 98),Z3551,Z3551⟩⟩,⟨⟨Z387,(R Z5173 u84 84),Z387,Z387⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6835,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2599,(R Z7322 u28 28),Z2599,Z2599⟩,Z3776⟩,⟨⟨Z695,(R Z5374 u90 90),Z695,Z695⟩,⟨(R Z1870 u98 98),Z6928,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7482 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4762 u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R Z5819 u117 117),Z989,Z989⟩,⟨Z2157,(R Z7088 u99 99),Z2157,Z2157⟩,⟨Z3427,(R Z7617 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z291,Z4985,Z291,Z291⟩,⟨Z1182,(R Z6757 u99 99),Z1182,Z1182⟩,⟨(R u43 Z2407 43),Z7212,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3619,(R Z7760 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z459,Z5235,Z459,Z459⟩,⟨(R u65 Z1703 65),(R Z6859 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R (R Z7401 u28 28) u80 80),Z2652,Z2652⟩,Z3825⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4832 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,(R (R Z5854 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u43 Z2210 43),Z7126,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3455,(R Z7688 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5039 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),(R Z6788 u80 80),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2465,(R Z7253 u28 28),Z2465,Z2465⟩,⟨Z3666,(R (R Z7798 u98 98) u99 99),Z3666,Z3666⟩⟩,⟨⟨Z548,(R Z5273 u117 117),Z548,Z548⟩,⟨Z1788,Z6879,Z1788,Z1788⟩,⟨(R u124 Z2706 124),(R Z7435 u80 80),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3882⟩,⟨⟨Z783,(R Z5642 u127 127),Z783,Z783⟩,⟨(R u7 Z1984 7),(R Z6995 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4483⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z6565 u28 28),Z1115,Z1115⟩,⟨(R u124 Z2285 124),(R Z7150 u98 98),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3512,(R Z7709 u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5081 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z6808 u28 28),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R u57 Z2518 57),Z7281,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,(R Z7831 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1833,Z6895,Z1833,Z1833⟩,⟨(R u62 Z2792 62),(R Z7459 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨Z877,(R (R (R Z5706 u56 56) u120 120) u127 127),Z877,Z877⟩,⟨Z2030,Z7040,Z2030,Z2030⟩,⟨Z3317,Z7559,Z3317,Z3317⟩,(R (R Z4638 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4739 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u57 Z2089 57),(R (R Z7075 u80 80) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6741 u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2356 62),(R (R Z7194 u80 80) u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3568,(R (R Z7747 u28 28) u98 98),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5182 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6841 u28 28) u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u98 98) u122 122),Z7338,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3783⟩,⟨⟨(R Z703 u110 110),(R (R Z5381 u90 90) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1894,(R (R Z6939 u80 80) u99 99),Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z7487 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4772 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5827 u127 127),Z1023,Z1023⟩,⟨Z2162,(R Z7097 u28 28),Z2162,Z2162⟩,⟨Z3434,Z7627,Z3434,Z3434⟩⟩,⟨⟨Z295,Z5002,Z295,Z295⟩,⟨Z1203,Z6761,Z1203,Z1203⟩,⟨Z2429,(R Z7219 u98 98),Z2429,Z2429⟩,⟨Z3635,(R Z7765 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z473,(R (R Z5255 u56 56) u120 120),Z473,Z473⟩,⟨Z1720,(R Z6865 u99 99),Z1720,Z1720⟩,⟨(R (R Z2664 u99 99) u123 123),(R Z7408 u80 80),(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,Z3861⟩,⟨⟨(R u71 Z748 71),(R (R Z5595 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z6976,Z1937,Z1937⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7516,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4839 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u43 Z2244 43),(R (R Z7130 u28 28) u99 99),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3470,(R Z7692 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5048 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1375 91),Z6793,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2477 u64 64),(R Z7257 u98 98),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3689,(R Z7808 u98 98),Z3689,Z3689⟩⟩,⟨⟨Z555,Z5286,Z555,Z555⟩,⟨Z1821,Z6883,Z1821,Z1821⟩,⟨Z2735,(R Z7442 u80 80),Z2735,Z2735⟩,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z7003,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3201 126),Z7534,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R Z4882 u76 76) u127 127),Z162,Z162⟩,⟨Z1121,Z6715,Z1121,Z1121⟩,⟨Z2310,(R Z7156 u99 99),Z2310,Z2310⟩,⟨Z3524,(R Z7716 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z340 7),(R Z5120 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6814,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2547 121),Z7286,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z7845,Z3737,Z3737⟩⟩,⟨⟨(R u93 Z644 93),(R Z5353 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1837,Z6899,Z1837,Z1837⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7465 u80 80) u98 98),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4058 u90 90)⟩,⟨⟨Z897,(R Z5713 u117 117),Z897,Z897⟩,⟨(R Z2055 u56 56),(R Z7045 u98 98),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4746 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R (R Z5771 u56 56) u120 120),Z973,Z973⟩,⟨(R u121 Z2119 121),(R Z7080 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,(R (R Z7605 u98 98) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z268,Z4931,Z268,Z268⟩,⟨(R u71 Z1163 71),Z6746,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2364 62),(R Z7199 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3609,(R (R Z7751 u28 28) u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1643,(R Z6845 u28 28),Z1643,Z1643⟩,⟨Z2620,(R Z7357 u28 28),Z2620,Z2620⟩,Z3803⟩,⟨⟨(R u7 Z710 7),(R (R Z5396 u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1919,(R Z6944 u80 80),Z1919,Z1919⟩,⟨(R u57 Z2944 57),(R Z7494 u99 99),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4781 u56 56) u76 76) u120 120),Z35,Z35⟩,⟨(R u93 Z1051 93),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7107,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3443,(R Z7648 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z305 7),Z5014,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),(R Z6769 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7224,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3645,(R Z7771 u98 98),Z3645,Z3645⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5262,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1729,Z6869,Z1729,Z1729⟩,⟨Z2670,(R (R Z7416 u80 80) u99 99),Z2670,Z2670⟩,Z3874⟩,⟨⟨Z770,Z5626,Z770,Z770⟩,⟨Z1966,(R Z6982 u28 28),Z1966,Z1966⟩,⟨(R u124 Z3117 124),Z7520,(R u124 Z3117 124),(R u124 Z3117 124)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4848 u76 76) u127 127),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1105,Z6029,Z1105,Z1105⟩,⟨(R u43 Z2251 43),(R Z7137 u98 98),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3498,(R Z7696 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z328 71),(R Z5063 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z6798 u98 98),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z2497,(R (R Z7265 u98 98) u99 99),Z2497,Z2497⟩,⟨Z3696,(R Z7813 u98 98),Z3696,Z3696⟩⟩,⟨⟨Z564,(R Z5294 u117 117),Z564,Z564⟩,⟨Z1825,Z6887,Z1825,Z1825⟩,⟨Z2744,(R (R Z7447 u28 28) u80 80),Z2744,Z2744⟩,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5669 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z7017 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R (R Z7539 u98 98) u99 99),Z3231,Z3231⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z166,(R Z4889 u76 76),Z166,Z166⟩,⟨Z1126,(R Z6724 u99 99),Z1126,Z1126⟩,⟨Z2320,Z7164,Z2320,Z2320⟩,⟨Z3530,Z7729,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),(R Z6822 u99 99),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2572,(R Z7293 u80 80),Z2572,Z2572⟩,⟨Z3756,Z7850,Z3756,Z3756⟩⟩,⟨⟨Z654,(R (R (R Z5360 u56 56) u90 90) u120 120),Z654,Z654⟩,⟨Z1862,Z6911,Z1862,Z1862⟩,⟨Z2843,(R (R Z7470 u80 80) u99 99),Z2843,Z2843⟩,Z4104⟩,⟨⟨(R Z913 u84 84),Z5726,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2067,Z7051,Z2067,Z2067⟩,⟨Z3341,(R Z7581 u99 99),Z3341,Z3341⟩,(R (R Z4664 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4751 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R (R Z5780 u56 56) u120 120),Z980,Z980⟩,⟨Z2136,Z7084,Z2136,Z2136⟩,⟨Z3420,(R Z7613 u99 99),Z3420,Z3420⟩⟩,⟨⟨Z287,(R Z4945 u90 90),Z287,Z287⟩,⟨(R u71 Z1171 71),Z6751,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,(R Z7205 u28 28),Z2401,Z2401⟩,⟨Z3614,(R Z7755 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z440,(R Z5201 u90 90),Z440,Z440⟩,⟨Z1659,Z6854,Z1659,Z1659⟩,⟨Z2634,Z7383,Z2634,Z2634⟩,Z3818⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1923 u117 117),Z6953,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2948 57),Z7499,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4793 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z5844 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u43 Z2198 43),Z7119,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3449,(R Z7668 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5018 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6782 u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2454,(R Z7248 u28 28),Z2454,Z2454⟩,⟨Z3658,(R Z7780 u99 99),Z3658,Z3658⟩⟩,⟨⟨Z493,(R Z5267 u127 127),Z493,Z493⟩,⟨Z1736,Z6875,Z1736,Z1736⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7421 u80 80),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3878⟩,⟨⟨Z777,(R (R Z5635 u56 56) u120 120),Z777,Z777⟩,⟨(R (R Z1975 u98 98) u110 110),Z6986,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u124 (R (R Z3121 u122 122) u123 123) 124),(R (R Z7524 u28 28) u99 99),(R u124 (R (R Z3121 u122 122) u123 123) 124),(R u124 (R (R Z3121 u122 122) u123 123) 124)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4858 u76 76) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,(R Z6335 u80 80),Z1110,Z1110⟩,⟨Z2260,(R (R Z7145 u98 98) u99 99),Z2260,Z2260⟩,⟨Z3505,Z7701,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1476 93),Z6803,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7273 u99 99),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3712,(R Z7824 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R Z620 u29 29),(R Z5302 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1829,(R Z6891 u28 28),Z1829,Z1829⟩,⟨(R u62 Z2780 62),(R (R Z7451 u28 28) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5690 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),Z7024,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3235 u64 64),(R Z7548 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z6731,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,Z7169,Z2336,Z2336⟩,⟨Z3546,(R Z7737 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z366 71),(R Z5151 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1563,(R Z6829 u28 28),Z1563,Z1563⟩,⟨Z2582,(R Z7303 u80 80),Z2582,Z2582⟩,Z3762⟩,⟨⟨(R Z675 u30 30),(R Z5366 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z6922 u28 28),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7477 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4122 u84 84)⟩,⟨⟨Z917,(R Z5734 u117 117),Z917,Z917⟩,⟨(R Z2077 u120 120),Z7064,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3355,(R Z7588 u28 28),Z3355,Z3355⟩,(R (R Z4699 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u27 27),(R Z5742 u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2082 u120 120),(R (R Z7072 u28 28) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3375,(R Z7593 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4908 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z6737,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7188 u80 80),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3563,(R (R Z7743 u28 28) u98 98),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6837,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z7335 u98 98),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3778⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5376 u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1871,Z6930,Z1871,Z1871⟩,⟨(R u57 Z2933 57),(R Z7483 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z991 u28 28),(R (R Z5820 u56 56) u120 120),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2159,Z7090,Z2159,Z2159⟩,⟨Z3428,Z7622,Z3428,Z3428⟩⟩,⟨⟨Z292,(R (R Z4988 u56 56) u120 120),Z292,Z292⟩,⟨Z1187,Z6758,Z1187,Z1187⟩,⟨(R u43 Z2413 43),Z7216,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3620,(R Z7761 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z461,Z5239,Z461,Z461⟩,⟨(R u65 Z1704 65),(R Z6860 u98 98),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2660 u99 99) u123 123),(R (R Z7404 u80 80) u99 99),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,Z3830⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1931,(R Z6972 u28 28),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7513,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1092,(R Z5856 u127 127),Z1092,Z1092⟩,⟨(R u43 Z2212 43),Z7127,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3456,(R (R Z7689 u28 28) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z320 71),(R Z5041 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6789 u80 80),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2469,(R Z7254 u28 28),Z2469,Z2469⟩,⟨Z3668,(R (R Z7799 u98 98) u99 99),Z3668,Z3668⟩⟩,⟨⟨Z550,(R (R Z5274 u56 56) u120 120),Z550,Z550⟩,⟨Z1818,Z6880,Z1818,Z1818⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7437 u80 80) u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3883⟩,⟨⟨Z811,(R (R Z5644 u56 56) u120 120),Z811,Z811⟩,⟨(R u7 Z1986 7),(R Z6996 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3181 62),(R Z7530 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4486⟩⟩,⟨⟨⟨Z141,(R (R Z4867 u76 76) u127 127),Z141,Z141⟩,⟨Z1116,Z6689,Z1116,Z1116⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7153 u99 99),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3517,(R Z7713 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6810 u98 98),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2535 121),Z7283,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,Z7834,Z3722,Z3722⟩⟩,⟨⟨Z632,(R Z5346 u90 90),Z632,Z632⟩,⟨Z1834,Z6896,Z1834,Z1834⟩,⟨(R u126 Z2815 126),(R (R (R Z7461 u80 80) u98 98) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨Z879,Z5709,Z879,Z879⟩,⟨Z2041,Z7042,Z2041,Z2041⟩,⟨Z3318,Z7561,Z3318,Z3318⟩,(R (R Z4639 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4741 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),Z5761,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7077 u80 80),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3384,(R Z7597 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z6743,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2358 62),(R (R Z7195 u80 80) u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3569,(R (R Z7748 u28 28) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6842 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u98 98) u122 122),Z7339,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3786⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5391 u90 90),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1897,(R Z6940 u80 80),Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z7490,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4774 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u29 29),(R (R Z5829 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2166,Z7098,Z2166,Z2166⟩,⟨Z3437,(R Z7633 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z296,(R Z5008 u117 117),Z296,Z296⟩,⟨(R Z1205 u56 56),Z6762,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2431,(R Z7220 u99 99),Z2431,Z2431⟩,⟨Z3641,(R Z7766 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z484,Z5258,Z484,Z484⟩,⟨Z1723,(R Z6866 u99 99),Z1723,Z1723⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z7409 u80 80),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3866⟩,⟨⟨(R u71 Z749 71),(R (R Z5605 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1945,Z6977,Z1945,Z1945⟩,⟨(R u124 Z3114 124),Z7517,(R u124 Z3114 124),(R u124 Z3114 124)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4842 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u43 Z2246 43),(R Z7132 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3471,(R Z7693 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1384 91),Z6794,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2480 u64 64),(R Z7258 u99 99),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3690,(R Z7809 u98 98),Z3690,Z3690⟩⟩,⟨⟨Z557,(R Z5288 u117 117),Z557,Z557⟩,⟨Z1822,Z6884,Z1822,Z1822⟩,⟨Z2740,(R (R Z7444 u28 28) u80 80),Z2740,Z2740⟩,Z3898⟩,⟨⟨(R u1 Z825 1),(R (R Z5660 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1993 7),Z7005,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3203 126),Z7535,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R Z4883 u76 76),Z163,Z163⟩,⟨Z1123,(R Z6716 u80 80),Z1123,Z1123⟩,⟨Z2316,Z7158,Z2316,Z2316⟩,⟨Z3525,Z7723,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z341 7),(R Z5121 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6816,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2548 121),Z7287,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,Z7846,Z3738,Z3738⟩⟩,⟨⟨Z647,(R Z5355 u90 90),Z647,Z647⟩,⟨Z1838,Z6900,Z1838,Z1838⟩,⟨Z2825,(R (R Z7466 u80 80) u98 98),Z2825,Z2825⟩,Z4076⟩,⟨⟨Z909,(R (R Z5714 u56 56) u120 120),Z909,Z909⟩,⟨Z2057,Z7048,Z2057,Z2057⟩,⟨Z3326,(R Z7571 u99 99),Z3326,Z3326⟩,(R (R Z4661 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4747 u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,Z5774,Z974,Z974⟩,⟨(R u121 Z2126 121),(R Z7081 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,(R Z7608 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z269,(R (R Z4934 u56 56) u120 120),Z269,Z269⟩,⟨(R u71 Z1165 71),Z6748,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2365 62),(R Z7200 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3610,(R (R Z7752 u28 28) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z428 65),(R Z5195 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1650,(R Z6846 u28 28),Z1650,Z1650⟩,⟨Z2623,(R Z7359 u28 28),Z2623,Z2623⟩,Z3805⟩,⟨⟨(R u7 Z713 7),(R Z5397 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1920 u117 117),Z6948,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z7496,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4783 u76 76) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1054 93),Z5838,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7112,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3445,(R Z7649 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z306 7),Z5015,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6774,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2451 u127 127),(R Z7238 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3649,(R Z7773 u98 98),Z3649,Z3649⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5263,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1732,Z6870,Z1732,Z1732⟩,⟨Z2676,(R Z7418 u80 80),Z2676,Z2676⟩,Z3875⟩,⟨⟨Z771,(R (R Z5629 u56 56) u120 120),Z771,Z771⟩,⟨(R (R Z1971 u98 98) u110 110),Z6983,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u124 (R (R Z3118 u122 122) u123 123) 124),Z7521,(R u124 (R (R Z3118 u122 122) u123 123) 124),(R u124 (R (R Z3118 u122 122) u123 123) 124)⟩,Z4422⟩⟩,⟨⟨⟨Z88,(R Z4849 u76 76),Z88,Z88⟩,⟨Z1106,Z6031,Z1106,Z1106⟩,⟨Z2253,Z7140,Z2253,Z2253⟩,⟨Z3500,(R Z7697 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z329 71),(R Z5065 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z6799 u99 99),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R Z2501 u110 110),(R Z7267 u98 98),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3707,(R Z7815 u98 98),Z3707,Z3707⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5295 u56 56) u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1826,Z6888,Z1826,Z1826⟩,⟨Z2745,(R (R Z7448 u28 28) u80 80),Z2745,Z2745⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5684 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),(R Z7018 u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3232 u64 64),(R Z7542 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1127,Z6725,Z1127,Z1127⟩,⟨Z2321,Z7165,Z2321,Z2321⟩,⟨Z3531,(R (R Z7733 u28 28) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z361 71),(R Z5140 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),Z6824,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,(R (R Z7297 u28 28) u80 80),Z2576,Z2576⟩,Z3758⟩,⟨⟨Z657,(R (R Z5362 u90 90) u127 127),Z657,Z657⟩,⟨Z1863,Z6913,Z1863,Z1863⟩,⟨(R Z2848 u56 56),(R (R Z7471 u80 80) u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5728 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2069,(R Z7058 u28 28),Z2069,Z2069⟩,⟨Z3351,Z7583,Z3351,Z3351⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R (R (R Z5783 u56 56) u117 117) u120 120),Z982,Z982⟩,⟨Z2145,(R Z7085 u28 28),Z2145,Z2145⟩,⟨Z3422,(R Z7614 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z288,(R Z4946 u90 90),Z288,Z288⟩,⟨(R u71 Z1172 71),Z6753,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2402 43),Z7206,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3615,(R Z7756 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z452,(R (R Z5204 u90 90) u117 117),Z452,Z452⟩,⟨(R u1 Z1663 1),(R (R Z6856 u98 98) u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,Z7396,Z2640,Z2640⟩,Z3821⟩,⟨⟨(R u7 Z720 7),(R (R Z5407 u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z6955,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7501,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1079,Z1079⟩,⟨(R u43 Z2204 43),Z7122,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3451,(R Z7669 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5033 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R (R Z6783 u28 28) u80 80),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2459,(R (R Z7249 u28 28) u98 98),Z2459,Z2459⟩,⟨Z3661,Z7789,Z3661,Z3661⟩⟩,⟨⟨(R Z514 u27 27),Z5269,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1738,Z6876,Z1738,Z1738⟩,⟨(R u124 Z2694 124),(R (R Z7427 u80 80) u99 99),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3879⟩,⟨⟨Z779,(R Z5637 u127 127),Z779,Z779⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z6992 u28 28),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u124 (R Z3123 u122 122) 124),(R Z7526 u28 28),(R u124 (R Z3123 u122 122) 124),(R u124 (R Z3123 u122 122) 124)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4861 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R Z6409 u28 28),Z1112,Z1112⟩,⟨Z2279,(R Z7147 u98 98),Z2279,Z2279⟩,⟨Z3506,Z7703,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5072 u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1481 93),Z6804,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u57 Z2509 57),(R Z7274 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7825 u99 99),Z3713,Z3713⟩⟩,⟨⟨Z621,(R (R Z5304 u56 56) u120 120),Z621,Z621⟩,⟨Z1830,Z6892,Z1830,Z1830⟩,⟨(R u62 Z2781 62),(R (R Z7453 u80 80) u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4003 u76 76)⟩,⟨⟨(R Z859 u89 89),(R (R Z5695 u56 56) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u71 Z2019 71),Z7026,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7549 u99 99),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩,(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4900 u76 76) u117 117) u127 127),Z194,Z194⟩,⟨(R u7 Z1135 7),Z6732,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,Z7170,Z2339,Z2339⟩,⟨Z3547,(R Z7738 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z6831 u98 98),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2584,(R Z7305 u80 80),Z2584,Z2584⟩,Z3763⟩,⟨⟨(R Z676 u30 30),(R (R Z5369 u90 90) u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1867 u98 98) u99 99),(R Z6924 u98 98),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7479 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4124 u84 84)⟩,⟨⟨Z921,(R (R Z5735 u56 56) u120 120),Z921,Z921⟩,⟨Z2078,Z7066,Z2078,Z2078⟩,⟨Z3357,(R (R Z7589 u28 28) u98 98),Z3357,Z3357⟩,(R (R Z4700 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4734 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z943 u27 27),(R (R Z5744 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2083,(R Z7073 u80 80),Z2083,Z2083⟩,⟨Z3378,(R Z7594 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4911 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6738 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2351 62),(R Z7191 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3564,(R (R Z7744 u28 28) u98 98),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z392 1),(R Z5178 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z6839 u28 28),Z1606,Z1606⟩,⟨(R Z2608 u122 122),(R Z7336 u99 99),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3780⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5377 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1879,(R (R Z6936 u28 28) u80 80),Z1879,Z1879⟩,⟨(R u57 Z2935 57),(R Z7484 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4768 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z994 u28 28),(R Z5822 u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2160,Z7091,Z2160,Z2160⟩,⟨Z3430,Z7623,Z3430,Z3430⟩⟩,⟨⟨Z293,(R Z4990 u127 127),Z293,Z293⟩,⟨Z1193,Z6759,Z1193,Z1193⟩,⟨(R u43 Z2418 43),(R Z7217 u28 28),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3632,(R Z7763 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z462,Z5241,Z462,Z462⟩,⟨Z1713,(R Z6861 u98 98),Z1713,Z1713⟩,⟨(R Z2661 u123 123),(R Z7405 u80 80),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3833⟩,⟨⟨(R u71 Z745 71),Z5588,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1935,(R Z6974 u98 98),Z1935,Z1935⟩,⟨(R u57 Z3029 57),(R Z7514 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4837 u76 76) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1095,Z1095⟩,⟨Z2242,(R Z7128 u28 28),Z2242,Z2242⟩,⟨Z3458,(R (R Z7690 u28 28) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5044 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1372 91),(R Z6790 u80 80),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2472,(R Z7255 u28 28),Z2472,Z2472⟩,⟨Z3670,(R (R Z7800 u98 98) u99 99),Z3670,Z3670⟩⟩,⟨⟨Z551,(R Z5276 u127 127),Z551,Z551⟩,⟨Z1819,Z6881,Z1819,Z1819⟩,⟨Z2722,(R Z7439 u80 80),Z2722,Z2722⟩,Z3885⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R Z6998 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3191 62),(R Z7531 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4490⟩⟩,⟨⟨⟨Z156,(R Z4876 u76 76),Z156,Z156⟩,⟨Z1118,Z6713,Z1118,Z1118⟩,⟨Z2295,(R Z7154 u99 99),Z2295,Z2295⟩,⟨Z3519,(R Z7714 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z6811 u99 99),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R u121 Z2541 121),Z7284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z7843,Z3733,Z3733⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1835,Z6897,Z1835,Z1835⟩,⟨(R u126 Z2816 126),(R (R Z7463 u80 80) u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨Z882,Z5710,Z882,Z882⟩,⟨Z2052,(R Z7043 u28 28),Z2052,Z2052⟩,⟨Z3319,Z7562,Z3319,Z3319⟩,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4744 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z5764 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),(R Z7078 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,Z7601,Z3385,Z3385⟩⟩,⟨⟨Z247,(R Z4921 u90 90),Z247,Z247⟩,⟨(R u71 Z1158 71),Z6744,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2360 62),(R Z7197 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3570,(R (R Z7749 u28 28) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6843 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z7354 u28 28) u98 98),Z2613,Z2613⟩,Z3799⟩,⟨⟨Z705,(R (R Z5393 u90 90) u117 117),Z705,Z705⟩,⟨Z1899,(R Z6941 u80 80),Z1899,Z1899⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4776 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1046,Z1046⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z7102,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3439,(R Z7636 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z298,(R (R Z5009 u56 56) u120 120),Z298,Z298⟩,⟨(R Z1206 u56 56),(R Z6764 u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7222,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3642,(R Z7767 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5260,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1724,(R Z6867 u99 99),Z1724,Z1724⟩,⟨Z2666,(R Z7412 u80 80),Z2666,Z2666⟩,Z3868⟩,⟨⟨(R u71 Z751 71),(R Z5607 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1953,Z6978,Z1953,Z1953⟩,⟨(R u124 Z3115 124),Z7518,(R u124 Z3115 124),(R u124 Z3115 124)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4843 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u43 Z2247 43),(R Z7134 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3472,(R Z7694 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z6795,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2485,Z7261,Z2485,Z2485⟩,⟨Z3691,(R Z7810 u98 98),Z3691,Z3691⟩⟩,⟨⟨Z559,(R (R Z5289 u56 56) u120 120),Z559,Z559⟩,⟨Z1823,Z6885,Z1823,Z1823⟩,⟨Z2741,(R (R (R Z7445 u28 28) u80 80) u98 98),Z2741,Z2741⟩,(R Z3903 u84 84)⟩,⟨⟨(R u1 Z827 1),Z5665,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1995 7),Z7007,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3208 126),Z7536,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4515⟩⟩,⟨⟨⟨Z164,(R (R (R Z4886 u56 56) u76 76) u120 120),Z164,Z164⟩,⟨Z1124,(R Z6721 u28 28),Z1124,Z1124⟩,⟨Z2318,Z7161,Z2318,Z2318⟩,⟨Z3527,Z7725,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6817,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2556 u117 117),Z7288,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3739,Z7847,Z3739,Z3739⟩⟩,⟨⟨Z652,(R Z5357 u90 90),Z652,Z652⟩,⟨Z1844,Z6905,Z1844,Z1844⟩,⟨Z2836,(R (R Z7468 u80 80) u99 99),Z2836,Z2836⟩,Z4079⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5716 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2058,Z7049,Z2058,Z2058⟩,⟨Z3328,Z7577,Z3328,Z3328⟩,(R (R Z4662 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R (R Z5776 u56 56) u120 120),Z976,Z976⟩,⟨(R u121 Z2128 121),Z7082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,(R Z7609 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z270,(R Z4939 u90 90),Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z6749 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2367 62),Z7202,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3611,(R (R Z7753 u28 28) u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z431 65),(R Z5197 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1653 u80 80),(R Z6847 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2625,Z7365,Z2625,Z2625⟩,Z3806⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1921 u117 117),(R Z6949 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),Z7497,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4787 u76 76) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R Z5839 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2194 43),Z7113,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3446,(R Z7661 u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z308 7),Z5016,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6779 u80 80),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7244,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3651,(R Z7774 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R Z491 u90 90),(R Z5264 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1734,Z6871,Z1734,Z1734⟩,⟨Z2682,(R Z7419 u80 80),Z2682,Z2682⟩,Z3876⟩,⟨⟨Z773,(R Z5631 u127 127),Z773,Z773⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6984 u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u124 (R (R Z3119 u122 122) u123 123) 124),(R Z7522 u28 28),(R u124 (R (R Z3119 u122 122) u123 123) 124),(R u124 (R (R Z3119 u122 122) u123 123) 124)⟩,Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4853 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z6127,Z1108,Z1108⟩,⟨Z2255,Z7141,Z2255,Z2255⟩,⟨Z3501,(R Z7698 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z330 71),(R Z5066 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6801,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7268 u98 98),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3708,(R Z7822 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R Z572 u28 28),(R Z5299 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1827,Z6889,Z1827,Z1827⟩,⟨Z2772,(R (R Z7449 u28 28) u80 80),Z2772,Z2772⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u65 Z849 65),Z5687,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z7020 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3233 u64 64),(R Z7544 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4559⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4893 u76 76) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1128,Z6726,Z1128,Z1128⟩,⟨Z2332,Z7166,Z2332,Z2332⟩,⟨Z3534,(R (R Z7734 u28 28) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,Z6825,Z1553,Z1553⟩,⟨Z2579,(R (R Z7299 u80 80) u98 98),Z2579,Z2579⟩,Z3759⟩,⟨⟨Z663,(R Z5363 u90 90),Z663,Z663⟩,⟨Z1864,Z6915,Z1864,Z1864⟩,⟨(R Z2850 u56 56),(R (R Z7472 u80 80) u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R Z915 u90 90),(R (R Z5729 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2071,(R Z7060 u98 98),Z2071,Z2071⟩,⟨Z3352,Z7584,Z3352,Z3352⟩,(R (R Z4682 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4756 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R (R Z5785 u117 117) u127 127),Z983,Z983⟩,⟨Z2147,Z7086,Z2147,Z2147⟩,⟨Z3424,(R Z7615 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z289,(R (R (R Z4949 u56 56) u90 90) u120 120),Z289,Z289⟩,⟨(R u71 Z1174 71),(R Z6754 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2404,(R Z7207 u98 98),Z2404,Z2404⟩,⟨Z3616,(R Z7758 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z453,(R (R (R Z5205 u56 56) u90 90) u120 120),Z453,Z453⟩,⟨(R u1 Z1666 1),(R Z6857 u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,(R Z7398 u80 80),Z2643,Z2643⟩,Z3823⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,(R Z6961 u28 28),Z1925,Z1925⟩,⟨(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R Z7502 u28 28),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4826 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z5849 u117 117) u127 127),Z1082,Z1082⟩,⟨(R u43 Z2207 43),Z7123,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3452,(R Z7672 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z317 7),Z5036,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z6785 u80 80) u98 98),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2461,(R (R Z7250 u28 28) u99 99),Z2461,Z2461⟩,⟨Z3663,Z7792,Z3663,Z3663⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5271,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u43 Z1770 43),Z6877,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2695,(R Z7428 u80 80),Z2695,Z2695⟩,Z3880⟩,⟨⟨Z780,Z5638,Z780,Z780⟩,⟨Z1977,(R (R Z6993 u28 28) u98 98),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7527 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4471⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,(R Z6411 u28 28),Z1113,Z1113⟩,⟨(R u124 Z2280 124),(R Z7148 u98 98),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3508,(R (R Z7705 u98 98) u99 99),Z3508,Z3508⟩⟩,⟨⟨Z334,(R (R Z5075 u84 84) u90 90),Z334,Z334⟩,⟨(R u93 Z1487 93),Z6806,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2512 57),(R Z7275 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3715,(R Z7828 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1831,(R Z6893 u98 98),Z1831,Z1831⟩,⟨(R u62 Z2789 62),(R (R Z7454 u80 80) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4010 u76 76)⟩,⟨⟨Z864,(R (R Z5699 u56 56) u120 120),Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z7038 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7550 u99 99),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6733 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7176,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3548,(R Z7739 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1578 u27 27),(R Z6832 u99 99),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2585,Z7309,Z2585,Z2585⟩,Z3764⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1868 u98 98) u99 99),(R Z6925 u99 99),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7480 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R Z938 u27 27),(R Z5737 u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2079 u120 120),(R Z7068 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3359,(R (R Z7590 u28 28) u99 99),Z3359,Z3359⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30660 ok30660)
