import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34364 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 972881982243979272) (lf 90117)) (node (lf 8338730055520019054755) (lf 8043618171436002656284) (lf 891820490707484740) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 864793388808405050) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040902830) (lf 1130484879725854732) (lf 16040902830) (lf 16040902830))) (node (node (lf 614411) (lf 94560953106443) (lf 8560172032700990390284) (lf 614411)) (node (lf 1351104630041640972) (lf 981886979388424232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 981890278997311552) (lf 5302214727) (lf 5302214727)) (node (lf 9187586568371679461560) (lf 1103489671583268896) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1728659) (lf 1116994970222805003) (lf 118759605059606) (lf 1728659)) (node (lf 12550824083) (lf 94565113954348) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 1117004865827684428) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 1130531061630828592) (lf 3277079) (lf 3277079))) (node (node (lf 10537312397) (lf 136347495612423) (lf 118759605174308) (lf 10537312397)) (node (lf 175926223028256) (lf 1116987274044571692) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041038983332) (lf 8412724223781565628506) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522881) (lf 5534689829625983565832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3187075) (lf 5903624713299868942348) (lf 1335431)) (node (lf 125355399856260) (lf 9150503880653881835548) (lf 130857454469224) (lf 125355399856260)) (node (lf 128106595147973) (lf 1008908577555529786) (lf 128106595147973) (lf 128106595147973)) (node (lf 13651122103079349665842) (lf 1103509461450686476) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 918828891648401540) (lf 136347495235595) (lf 828752501322055700) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 109956934729768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794701) (lf 8412634141893413404744) (lf 794701) (lf 794701)) (node (lf 1941693) (lf 1130507971080994852) (lf 1941693) (lf 1941693))) (node (node (lf 1252047977422446598) (lf 1035933476472012864) (lf 1071984264730181654) (lf 1252047977422446598)) (node (lf 16577454231) (lf 864785693569187884) (lf 16577454231) (lf 16577454231)) (node (lf 1008928926708908190) (lf 1117004866230616140) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195173) (lf 1130512370872401982) (lf 3195173) (lf 3195173))) (node (node (lf 10805829783) (lf 1026943869403299936) (lf 909828290939273254) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 109956934729780) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 127008828350631) (lf 1026943868799320160) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 828744803935240200) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 9060024331) (lf 7453160222693544607756) (lf 4630814725)) (node (lf 57727649128487) (lf 9150593952646429409308) (lf 1044957173837004894) (lf 57727649128487)) (node (lf 58829174317131) (lf 1116994970625966138) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224480056518695862450) (lf 1130514567077117972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 102258474123275) (lf 7305793440084505690132) (lf 1695903)) (node (lf 12819226795) (lf 126450682986536) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 1035937872303800392) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3252619) (lf 1103490771497566246) (lf 3252619) (lf 3252619))) (node (node (lf 14563844233) (lf 109960223342664) (lf 1044936279357980704) (lf 14563844233)) (node (lf 172627486793770) (lf 918828890439909420) (lf 172627486793770) (lf 172627486793770)) (node (lf 1153045214564941984) (lf 1117015860944044116) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391789) (lf 1130525565549002822) (lf 3391789) (lf 3391789))) (node (node (lf 10625756967207516225564) (lf 126452897923174) (lf 7305703380186586021930) (lf 10625756967207516225564)) (node (lf 46734412128323) (lf 123151745450036) (lf 46734412128323) (lf 46734412128323)) (node (lf 7047274569) (lf 1130480481410842632) (lf 7047274569) (lf 7047274569)) (node (lf 3391835) (lf 6125057697579801018376) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 85767544340491) (lf 8191120057635816423436) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1026915279751708712) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495237412451287052) (lf 1008911876090396736) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040055) (lf 1130512368188047382) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 9060728884) (lf 828752501456273430) (lf 11879456909)) (node (lf 106114751783085) (lf 1035951066443415592) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905995) (lf 9150620998433449492552) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 1103503965905731626) (lf 3326217) (lf 3326217))) (node (node (lf 14698373267) (lf 123154362794068) (lf 130856380530720) (lf 14698373267)) (node (lf 35738356244511) (lf 8486484153190006341676) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731139018789) (lf 1117012562409111638) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 130856782831710) (lf 3359035) (lf 3359035))) (node (node (lf 8265006124671624773776) (lf 1116978477548240924) (lf 7305766433879904206896) (lf 8265006124671624773776)) (node (lf 918844288368394372) (lf 1117012562409111604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835899593) (lf 1103489669972656136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457381) (lf 8560036922513145774088) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 972885280778911752) (lf 155659)) (node (lf 29140078370853) (lf 8043645193033766928412) (lf 1044942878038360132) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 9150449853951027707962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407076245678) (lf 1130493675819008012) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 80999653353768227677749252) (lf 102258474024971) (lf 8560181039900245147660) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 102263037575208) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1008911876761583680) (lf 14966972619) (lf 14966972619)) (node (lf 2105595) (lf 999887086058979360) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465157) (lf 918839882200645643) (lf 972881983183503382) (lf 29139004465157)) (node (lf 11363716796102272647188) (lf 7379535393577343860780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701915) (lf 8486484170782192386124) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 138001461477438) (lf 3391773) (lf 3391773))) (node (node (lf 14832345229) (lf 8456421387) (lf 8560172045895129923620) (lf 14832345229)) (node (lf 106115691389105) (lf 102261695397940) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 1008926171754922074) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227973) (lf 828743704423596040) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3416479) (lf 6493920523659648335884) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 85770363371548) (lf 130856380776510) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 8412697184591615311930) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007251) (lf 1103472078591655956) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 837764092583575563) (lf 828753600833699860) (lf 385035)) (node (lf 1433647) (lf 1117002666804314152) (lf 1433647) (lf 1433647)) (node (lf 598033) (lf 918844283602698312) (lf 598033) (lf 598033)) (node (lf 210015244697694) (lf 134704671260708) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10134659209) (lf 105561572507659) (lf 8560027928508030550048) (lf 10134659209)) (node (lf 1107989974287270038) (lf 900814489246040108) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610177917086) (lf 7114244180) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227943) (lf 1130525565012131902) (lf 3227943) (lf 3227943))) (node (node (lf 1564831) (lf 1117015861950873696) (lf 130854233096230) (lf 1564831)) (node (lf 5033746499) (lf 1035937872303685684) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 1117015861346893920) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 8559964864919107715080) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 136348502523915) (lf 828752500785184780) (lf 13221568645)) (node (lf 57727112224777) (lf 1035913683316555804) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 8486403099391829803072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958549) (lf 138004682407956) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 9060384820) (lf 972886381095862292) (lf 1140957193)) (node (lf 16040583343) (lf 125351037157416) (lf 16040583343) (lf 16040583343)) (node (lf 65427317907527) (lf 8265123239698251857992) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 134704671277094) (lf 3318163) (lf 3318163))) (node (node (lf 14564139169) (lf 109959619084299) (lf 972881983854592032) (lf 14564139169)) (node (lf 12819325099) (lf 94565114216492) (lf 12819325099) (lf 12819325099)) (node (lf 6913040483) (lf 1117018059967332436) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 138003206455370) (lf 3522861) (lf 3522861))) (node (node (lf 106113677910173) (lf 8456585227) (lf 891813892698193962) (lf 106113677910173)) (node (lf 55531042054213) (lf 8456405044) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032805) (lf 1103469878763061256) (lf 8121032805) (lf 8121032805)) (node (lf 3539291) (lf 972867688592605192) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 1008892084880637959) (lf 7305703363693911605260) (lf 1630343)) (node (lf 95669055742114) (lf 94566456066088) (lf 95669055742114) (lf 95669055742114)) (node (lf 121509793800333) (lf 1116998268757901376) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988264583272) (lf 1130525562327777302) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 792721505079361672) (lf 900822184887795723) (lf 828753600967917590) (lf 792721505079361672)) (node (lf 97318457409680) (lf 1117018059967332392) (lf 97318457409680) (lf 97318457409680)) (node (lf 190221619183690) (lf 1117002667207360584) (lf 190221619183690) (lf 190221619183690)) (node (lf 3293453) (lf 134702523875376) (lf 3293453) (lf 3293453))) (node (node (lf 119859250954386) (lf 136348502523988) (lf 8560036937906308562980) (lf 119859250954386)) (node (lf 11732417495893935505438) (lf 8412724198492798189612) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134604255219358924836) (lf 1117015860944044118) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506491) (lf 5460866824533992112136) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 774704903586414620) (lf 7453376415266868084784) (lf 2886000675)) (node (lf 1026932878649892996) (lf 123152416636980) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136355080093896) (lf 1103492968507588616) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408231) (lf 7231916385199915925512) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 8560181037701221892104) (lf 548883)) (node (lf 55528894275589) (lf 7527172387765978988572) (lf 1044943977549987910) (lf 55528894275589)) (node (lf 7047028807) (lf 900822187169611834) (lf 7047028807) (lf 7047028807)) (node (lf 958563) (lf 1130496974353940492) (lf 958563) (lf 958563))) (node (node (lf 112710479126669) (lf 112155286634507) (lf 999917873928060940) (lf 112710479126669)) (node (lf 97318390243469) (lf 981890277923356712) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9150611986836148224064) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 138004682506272) (lf 2105589) (lf 2105589))) (node (node (lf 10182981046450943836164) (lf 105558888153095) (lf 1071964473520586774) (lf 10182981046450943836164)) (node (lf 12819308695) (lf 7379562415175108132908) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701855) (lf 1008918473831350348) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522845) (lf 14497022069) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 1026940568519524363) (lf 1071984265669705764) (lf 1302559)) (node (lf 106115557105825) (lf 105558888153140) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608643239) (lf 1035947768177016922) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 7453151213295266594824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 7305577262904345001996) (lf 1409359877)) (node (lf 11745419427) (lf 85769021210652) (lf 1071965576119238724) (lf 11745419427)) (node (lf 128107668906121) (lf 8486511182484352008250) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023635) (lf 1103475377126588436) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 8191120062033862934548) (lf 1187975)) (node (lf 3154468903) (lf 1008918473160097832) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1026930672914825288) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 138004682539044) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563942551) (lf 109956934729735) (lf 7305676353091263610912) (lf 14563942551)) (node (lf 1581241) (lf 8486403088396713525292) (lf 1581241) (lf 1581241)) (node (lf 123710025212121) (lf 1026940568519524436) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408169) (lf 134704671522884) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 125353386131556) (lf 7453376409769309945894) (lf 14966841503)) (node (lf 15235326147) (lf 112155823800372) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 1117018060370149476) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 828750301493461000) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 85770967089180) (lf 828753600296828940) (lf 11074183301)) (node (lf 10920940892388331913224) (lf 1116978477951549468) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 113263389532354) (lf 918839882737614912) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023543) (lf 1130494776001740822) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 119855827861556) (lf 999917874464931860) (lf 2214731785)) (node (lf 4362477615) (lf 8456421416) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672326) (lf 8412724213885960978504) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 1130531060959739942) (lf 3449251) (lf 3449251))) (node (node (lf 972878685320429716) (lf 1008918473160097803) (lf 8560172043696106668064) (lf 972878685320429716)) (node (lf 12685107373) (lf 1008900880974135340) (lf 12685107373) (lf 12685107373)) (node (lf 7181459523) (lf 126452293746772) (lf 7181459523) (lf 7181459523)) (node (lf 3260721) (lf 134706147967050) (lf 3260721) (lf 3260721))) (node (node (lf 12953329821) (lf 774704900767809564) (lf 130856380612650) (lf 12953329821)) (node (lf 97926681115941660810297348) (lf 126450683002932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 1103475376321282056) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375457) (lf 6494001586253917896712) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605864921497911300) (lf 1035913685262712860) (lf 891813890684928012) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 5771788328) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 1026926274868330560) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905775456473) (lf 1103472079396962336) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422740499) (lf 102260353220619) (lf 1071950179869212694) (lf 3422740499)) (node (lf 1466419) (lf 136347495776296) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 112157300260940) (lf 14967070931) (lf 14967070931)) (node (lf 3260687) (lf 1103490772168654896) (lf 3260687) (lf 3260687))) (node (node (lf 156132798865428) (lf 119855827861590) (lf 8560054952304818077732) (lf 156132798865428)) (node (lf 12953575599) (lf 8486529189186280128556) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132933) (lf 1117018059967332438) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277119) (lf 6124949611188743929864) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 774704904928591900) (lf 999917876343980080) (lf 11476967587)) (node (lf 56630687883331) (lf 1117018059967332404) (lf 56630687883331) (lf 56630687883331)) (node (lf 199018786078762) (lf 1103503963624030216) (lf 199018786078762) (lf 199018786078762)) (node (lf 3391851) (lf 882806691161735176) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1044953869933412360) (lf 1204357)) (node (lf 125905692565637) (lf 9150485866255372320796) (lf 127557845844072) (lf 125905692565637)) (node (lf 4899512329) (lf 9150503897146556252218) (lf 4899512329) (lf 4899512329)) (node (lf 974899) (lf 1130507969470382092) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 126452897726504) (lf 7305631310497920057364) (lf 112711552835717)) (node (lf 103915460010125) (lf 1116998268757737512) (lf 103915460010125) (lf 103915460010125)) (node (lf 647241) (lf 1116998269160849472) (lf 647241) (lf 647241)) (node (lf 2007277) (lf 1103478676735262756) (lf 2007277) (lf 2007277))) (node (node (lf 85771907383428) (lf 1008911878707740736) (lf 1071965573032230934) (lf 85771907383428)) (node (lf 12819259559) (lf 8043645201829859950636) (lf 12819259559) (lf 12819259559)) (node (lf 69825364418591) (lf 1026932873683042380) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 138004280049768) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 1117012562409111563) (lf 8560081975002093977638) (lf 4228112407)) (node (lf 7121298999747529801888) (lf 105560230330420) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805324288167) (lf 119855224012890) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162443) (lf 5903633718300100444168) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 8559955859918876213260) (lf 2483134469)) (node (lf 26940786663461) (lf 9150566931048665137180) (lf 1044953874094161990) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 9150611983537613340730) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2056371) (lf 138001058529300) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 891813891221798932) (lf 1302663)) (node (lf 11879702695) (lf 5772050472) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 109959619182664) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 134702523793446) (lf 3187075) (lf 3187075))) (node (node (lf 10805747849) (lf 1008916276754251848) (lf 891813892027105312) (lf 10805747849)) (node (lf 1531963) (lf 8265060173910305767468) (lf 1531963) (lf 1531963)) (node (lf 141302345441441) (lf 119855223881812) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195179) (lf 134706147917892) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293661) (lf 125353386295396) (lf 130856380579878) (lf 53330676293661)) (node (lf 14161633475) (lf 1117004865827602484) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 137997837049864) (lf 7047274597) (lf 7047274597)) (node (lf 3408215) (lf 972865489569316872) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 900805696441352220) (lf 7010528436916257636364) (lf 1105927)) (node (lf 58827831894059) (lf 94563637493800) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 918839884214009920) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 138001058545686) (lf 8523800679) (lf 8523800679))) (node (node (lf 270353) (lf 126452897726516) (lf 7305631311597431685142) (lf 270353)) (node (lf 4362477609) (lf 119853881704488) (lf 4362477609) (lf 4362477609)) (node (lf 16711950553) (lf 1008916276150272072) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 1130500274902138922) (lf 3211529) (lf 3211529))) (node (node (lf 12550660253) (lf 112158642372619) (lf 8560181050895361425440) (lf 12550660253)) (node (lf 12684992669) (lf 1116987273641639980) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1008926169741606998) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 134705745428584) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454621) (lf 981870486713860124) (lf 118759605272624) (lf 123708011454621)) (node (lf 112713432342661) (lf 1008926169741606964) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500509225) (lf 134702523547656) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 7305658325498614562824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490069641) (lf 1116978477548142603) (lf 130854232883212) (lf 13490069641)) (node (lf 26941055082509) (lf 7113965608) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 105561572687936) (lf 1695823) (lf 1695823)) (node (lf 136904835801273) (lf 1130500274231050272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161191059) (lf 1035930177937129530) (lf 1071953478404145174) (lf 14161191059)) (node (lf 1532083) (lf 900814488306352172) (lf 1532083) (lf 1532083)) (node (lf 15101305051) (lf 1008918473160179788) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 134704671359024) (lf 3326229) (lf 3326229))) (node (node (lf 10805813397) (lf 125353386082390) (lf 8560081973902582349860) (lf 10805813397)) (node (lf 864796144299262110) (lf 9150620983040286703660) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041039229124) (lf 126452293746774) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 7305541231908302716936) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 981870486713958428) (lf 882809992917844030) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 136347495776308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 134706147426312) (lf 15906676909) (lf 15906676909)) (node (lf 3539307) (lf 999900281473581064) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 8191210127429340741640) (lf 155653)) (node (lf 1351717) (lf 8264979100320919928860) (lf 909834889216999492) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8043645209526441345082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 1103469879031496716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 9060122664) (lf 1071964472849498124) (lf 1155085)) (node (lf 1351106279510409228) (lf 1008908577555300392) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 9150566950839874437184) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 1103490771094913056) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 102263642112058) (lf 999900282413105174) (lf 1220629)) (node (lf 29140480991253) (lf 1116987273641361452) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832738461) (lf 112158642454604) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 130853695823920) (lf 3293463) (lf 3293463))) (node (node (lf 12684861589) (lf 136348502523990) (lf 999900283352629284) (lf 12684861589)) (node (lf 1441187619047604256) (lf 900822184887795764) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 8486511200076538052698) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 6051198663690790535176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3219847) (lf 6051198665889813790732) (lf 1597575)) (node (lf 125355869642884) (lf 1035913683047972892) (lf 972886383914434622) (lf 125355869642884)) (node (lf 110514274869385) (lf 1035930175722405946) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 134706147459084) (lf 2023669) (lf 2023669))) (node (node (lf 139275) (lf 9060728872) (lf 7305649324896429572116) (lf 139275)) (node (lf 8707709976289488486540) (lf 981894675969933352) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630801) (lf 8486421118188385828936) (lf 630801) (lf 630801)) (node (lf 1810621) (lf 1103489671851704356) (lf 1810621) (lf 1810621))) (node (node (lf 10256777031044682629126) (lf 105560230330379) (lf 828752502127362080) (lf 10256777031044682629126)) (node (lf 16577257623) (lf 9150449846254446313516) (lf 16577257623) (lf 16577257623)) (node (lf 123160269373598) (lf 119852807929940) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309861) (lf 1130514569895690302) (lf 3309861) (lf 3309861))) (node (node (lf 12819112095) (lf 1035951068658057312) (lf 118759605190694) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 981894675969933364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 9150621011627589025888) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 7231799291609604079624) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 105562176487435) (lf 1071939184081682444) (lf 9463472261)) (node (lf 57727112241161) (lf 1008892086894460956) (lf 130856783642718) (lf 57727112241161)) (node (lf 58829979623499) (lf 7527172407557188288576) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007157) (lf 134704671129620) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 105557411659787) (lf 972885281584218132) (lf 1695919)) (node (lf 16040452267) (lf 136347495596072) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650685190164) (lf 109958277021768) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3260675) (lf 1130512369261789222) (lf 3260675) (lf 3260675))) (node (node (lf 14564139157) (lf 109958276907019) (lf 130854233047072) (lf 14564139157)) (node (lf 172627285393450) (lf 94563772039212) (lf 172627285393450) (lf 172627285393450)) (node (lf 1153045214564909216) (lf 123153758814292) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440941) (lf 1103509465343000646) (lf 3440941) (lf 3440941))) (node (node (lf 10625756967207516225552) (lf 136348502524010) (lf 7453277332776530870314) (lf 10625756967207516225552)) (node (lf 55530505150531) (lf 125351037141044) (lf 55530505150531) (lf 55530505150531)) (node (lf 7047274537) (lf 1130484879457419272) (lf 7047274537) (lf 7047274537)) (node (lf 3440987) (lf 6493992579054663139336) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 85770967367708) (lf 8560054939110678544396) (lf 1122439)) (node (lf 102815948431523) (lf 1035922479140667432) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 1026926274868314176) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023655) (lf 1130514567211335702) (lf 2023655) (lf 2023655))) (node (node (lf 10805715081) (lf 8456142859) (lf 7305649325995941199894) (lf 10805715081)) (node (lf 106114751766673) (lf 123152416636968) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275530) (lf 1035937873914544200) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 1130525563669954602) (lf 3178765) (lf 3178765))) (node (node (lf 102265185861778) (lf 125351037141003) (lf 6494001601647080685604) (lf 102265185861778)) (node (lf 69823350956091) (lf 981879283881033772) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134604255219359170628) (lf 1026943867054456918) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391803) (lf 138004683014238) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 85770363011100) (lf 8560145030894435418160) (lf 1335331)) (node (lf 8412634141899923931268) (lf 119855223881780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093924) (lf 891787500862357512) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506533) (lf 1071947979906400264) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 8560172030501967134728) (lf 286731)) (node (lf 55528357437477) (lf 864776897476165660) (lf 130855038550084) (lf 55528357437477)) (node (lf 1646665) (lf 7527172404258653405242) (lf 1646665) (lf 1646665)) (node (lf 860209) (lf 1103473177566429196) (lf 860209) (lf 860209))) (node (node (lf 81000833945388945089052676) (lf 105562176487464) (lf 1071965572361142284) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 900825483422728232) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 9150593972437638709312) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 1130525562998865952) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 105558753935367) (lf 8191210135125922136086) (lf 46732801187861)) (node (lf 1387172460461588500) (lf 8264979109117012951084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690034719) (lf 981896876067078220) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440925) (lf 134703329247300) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682645) (lf 1008926169741606919) (lf 972886382169604132) (lf 121506840682645)) (node (lf 106115691389089) (lf 1116994970222805044) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400238713586335814) (lf 1026940568922259546) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3342661) (lf 7010429355525432049672) (lf 3342661) (lf 3342661)))) (node (node (node (lf 873787397950718084) (lf 3441021) (lf 828743704692031500) (lf 873787397950718084)) (node (lf 10847144904496058220550) (lf 981870486714236956) (lf 7453376426261984362564) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 981886980462428218) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007219) (lf 1130493676355878932) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 900814492534374444) (lf 7305658332095684329492) (lf 385055)) (node (lf 3288719403) (lf 109959619084328) (lf 3288719403) (lf 3288719403)) (node (lf 12396644405983100600336) (lf 109956934828104) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 210015244697662) (lf 1103503965503078436) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 14563860629) (lf 918844280247222283) (lf 828753601639006240) (lf 14563860629)) (node (lf 1107986675349635222) (lf 8043681230626878980140) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1843297) (lf 136347495612500) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1130531062570352702) (lf 3260711) (lf 3260711))) (node (node (lf 1826975) (lf 1117015860944044043) (lf 7305766428382346068006) (lf 1826975)) (node (lf 13356277955) (lf 109958276907060) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 9150621013826612281444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 6051252706886319079432) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 9060728843) (lf 7305649320498383061004) (lf 10000375941)) (node (lf 57727649128457) (lf 9150620974244193681436) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416455883) (lf 900825485704495168) (lf 120410416455883) (lf 120410416455883)) (node (lf 958517) (lf 1130491477466808342) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 5637570571) (lf 8191246162823429537812) (lf 2214731789)) (node (lf 1450033) (lf 126450683002920) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 981894677043822664) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 1103503965637296166) (lf 3326211) (lf 3326211))) (node (node (lf 14564139145) (lf 112155958018059) (lf 7305793446681575456800) (lf 14564139145)) (node (lf 12550824107) (lf 1116987273641623596) (lf 12550824107) (lf 12550824107)) (node (lf 7181475939) (lf 125352782102612) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 1103503968053215306) (lf 3178801) (lf 3178801))) (node (node (lf 123705863954589) (lf 136347898544135) (lf 909828291207708714) (lf 123705863954589)) (node (lf 55531042086981) (lf 119852807929908) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258185) (lf 1130491476527284232) (lf 7047258185) (lf 7047258185)) (node (lf 3277151) (lf 8560027915313891016712) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 1008892087498440732) (lf 972874285930905612) (lf 1122313)) (node (lf 102266259734699) (lf 105557411659816) (lf 102266259734699) (lf 102266259734699)) (node (lf 130305886822541) (lf 105561572671552) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307161204) (lf 1103509462121775126) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1204243) (lf 918836583665713163) (lf 7305658333195195957270) (lf 1204243)) (node (lf 864788446912544912) (lf 125352782102568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275530) (lf 1008918473160163404) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 138001058758704) (lf 3162383) (lf 3162383))) (node (node (lf 119859250970770) (lf 136347495596043) (lf 1071947981785448484) (lf 119859250970770)) (node (lf 11732696719620923834398) (lf 1008900881645305900) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 128108474425541) (lf 123153758814294) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522875) (lf 5534653800828964536328) (lf 3522875) (lf 3522875))) (node (node (lf 3422871587) (lf 8264916049926136627228) (lf 972886382974910512) (lf 3422871587)) (node (lf 1630279) (lf 1117015860944044084) (lf 1630279) (lf 1630279)) (node (lf 136355080077512) (lf 1130514566271811592) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424615) (lf 7305703361494888349704) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 972888579313844232) (lf 548899)) (node (lf 88253503491431971867082756) (lf 900805693153017884) (lf 130855172767814) (lf 88253503491431971867082756)) (node (lf 4899528713) (lf 9150485882748046737466) (lf 4899528713) (lf 4899528713)) (node (lf 958547) (lf 1103478675124649996) (lf 958547) (lf 958547))) (node (node (lf 112711552868493) (lf 9060401192) (lf 1044953870201847820) (lf 112711552868493)) (node (lf 130304007577765) (lf 1008911876090232872) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998051014) (lf 9150620994035402981440) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105581) (lf 1103473179177041956) (lf 2105581) (lf 2105581))) (node (node (lf 10182981059645083369476) (lf 105562176667712) (lf 7453376400973216923670) (lf 10182981059645083369476)) (node (lf 16577454265) (lf 7527136367765052981292) (lf 16577454265) (lf 16577454265)) (node (lf 69825364451415) (lf 9150593979034708475980) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 16443441336) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 1035947770123173978) (lf 828755801064947750) (lf 2214846487)) (node (lf 106115288670369) (lf 981890277923356724) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 9150621008329054142554) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 972858892499451912) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 7453151215494289850380) (lf 2483101701)) (node (lf 15503515811) (lf 1116978477548617756) (lf 1044953873959944260) (lf 15503515811)) (node (lf 1044953874296258756) (lf 1008908578226700346) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023603) (lf 1130496974890811412) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1035922481355735084) (lf 828759098391920660) (lf 1302673)) (node (lf 4228243499) (lf 1026932871938015272) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1035937872303784008) (lf 6107619411) (lf 6107619411)) (node (lf 17249018049) (lf 1130496976098770982) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416376969) (lf 109960223178824) (lf 7305703374689027883040) (lf 12416376969)) (node (lf 16711688377) (lf 900814490588217388) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490649) (lf 1035947767908483156) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424553) (lf 1103503967650562116) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 125351439925259) (lf 972886382303821862) (lf 1318945)) (node (lf 13624729795) (lf 981896874993221684) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 1117019159479009382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 7231844327605877866504) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 85765396856843) (lf 7305658327697637818380) (lf 13221666949)) (node (lf 1400875) (lf 837764092583575592) (lf 1400875) (lf 1400875)) (node (lf 119860593524939) (lf 918839882871832640) (lf 119860593524939) (lf 119860593524939)) (node (lf 8523817079) (lf 1130496975025029142) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 119852807651339) (lf 1044953870738718740) (lf 3288473609)) (node (lf 35737416605737) (lf 1008926169741606952) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 8486511190180933402696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 134706147672102) (lf 3482023) (lf 3482023))) (node (node (lf 972878684649324680) (lf 1026932871938015243) (lf 1071964474191675424) (lf 972878684649324680)) (node (lf 12685107357) (lf 1026915279752052780) (lf 12685107357) (lf 12685107357)) (node (lf 7181459491) (lf 136347495776340) (lf 7181459491) (lf 7181459491)) (node (lf 3309873) (lf 138004682850378) (lf 3309873) (lf 3309873))) (node (node (lf 15100813469) (lf 85765396955164) (lf 882806693846089776) (lf 15100813469)) (node (lf 125907571876035) (lf 7114244148) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032777) (lf 1130496974085505032) (lf 8121032777) (lf 8121032777)) (node (lf 3408225) (lf 828753600028393480) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205152082650513412) (lf 85769020735499) (lf 909828289194442764) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 119852807651368) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 1035933474257289280) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303956185305) (lf 1130493677161185312) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570224147) (lf 981886979388424203) (lf 828759098526138390) (lf 5570224147)) (node (lf 3959857203) (lf 8456585256) (lf 3959857203) (lf 3959857203)) (node (lf 14967070923) (lf 1117004865827668044) (lf 14967070923) (lf 14967070923)) (node (lf 3293455) (lf 1130512369932877872) (lf 3293455) (lf 3293455))) (node (node (lf 156132798865420) (lf 119852807929867) (lf 828759099465662500) (lf 156132798865420)) (node (lf 12953575583) (lf 9150611975841031946284) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132901) (lf 125352782102614) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309887) (lf 6493884492663606050824) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 9150359765465805717532) (lf 1044953872617766960) (lf 12013838499)) (node (lf 56630687948871) (lf 125352782102580) (lf 56630687948871) (lf 56630687948871)) (node (lf 199018785882154) (lf 1130525561388253192) (lf 199018785882154) (lf 199018785882154)) (node (lf 3441003) (lf 891813890416492552) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 8560289124092278980616) (lf 1335429)) (node (lf 94569074278532) (lf 900805695837372444) (lf 15973679288) (lf 94569074278532)) (node (lf 57729259970569) (lf 1008908577555513402) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 1103490769752735756) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 9060565032) (lf 972865490374623252) (lf 112711552966797)) (node (lf 130303739076749) (lf 105561572507688) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510190665) (lf 918844280784126024) (lf 6510190665) (lf 6510190665)) (node (lf 2007261) (lf 1130500274499485732) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 1008911876090232843) (lf 999917874599149590) (lf 1237015)) (node (lf 12819259543) (lf 8265006130714777223212) (lf 12819259543) (lf 12819259543)) (node (lf 105784551419033653416149022) (lf 9150621000632472748108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293473) (lf 15973417077) (lf 3293473) (lf 3293473))) (node (node (lf 6375596055) (lf 119855828156506) (lf 855785095410728998) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 1116998268757737524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608413863) (lf 1117012562812010586) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 6051207670890045292552) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 1071938084570038284) (lf 4630618117)) (node (lf 22542605918217) (lf 8412724189696705167388) (lf 130856380842054) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 9150620990736868098106) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1859795) (lf 1103486372243030036) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 94567060717612) (lf 1044936278552674324) (lf 1433735)) (node (lf 12819243183) (lf 119852807913512) (lf 12819243183) (lf 12819243183)) (node (lf 119860928987282) (lf 981894675970048072) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195139) (lf 138001058676774) (lf 3195139) (lf 3195139))) (node (node (lf 12416458901) (lf 1026930675263766600) (lf 909828290536620064) (lf 12416458901)) (node (lf 34638576115755) (lf 8412634126500250615852) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564942040) (lf 1026943867054456916) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244331) (lf 1130514570432561222) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293649) (lf 125352782102539) (lf 1071984265803923494) (lf 53330676293649)) (node (lf 15235375299) (lf 112158642372660) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 137999716098084) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 8191075019440519381000) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73735) (lf 900805692213133323) (lf 7305676342096147333132) (lf 73735)) (node (lf 58827831861283) (lf 94563771711528) (lf 58827831861283) (lf 58827831861283)) (node (lf 5167996997) (lf 9150503900445091135552) (lf 5167996997) (lf 5167996997)) (node (lf 8523800663) (lf 1103486372377247766) (lf 8523800663) (lf 8523800663))) (node (node (lf 401425) (lf 7113965579) (lf 972865490508840982) (lf 401425)) (node (lf 3288670225) (lf 1117012562409111592) (lf 3288670225) (lf 3288670225)) (node (lf 16711885001) (lf 8486529204579442917448) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 1130507971483648042) (lf 3227913) (lf 3227913))) (node (node (lf 12550643859) (lf 9060401236) (lf 1071965573703319584) (lf 12550643859)) (node (lf 864795044787617948) (lf 94566456410156) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007363) (lf 1026940568519524438) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 138004280311912) (lf 3473717) (lf 3473717))) (node (node (lf 12953329809) (lf 1008892084880736284) (lf 999900284157935664) (lf 12953329809)) (node (lf 125907571875973) (lf 1026940568519524404) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835916005) (lf 138001058430984) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 7453232278088559411208) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 85770967695388) (lf 7453340366678639755276) (lf 900799099506311300)) (node (lf 11068262641749675245580) (lf 136347495333928) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647243) (lf 8265123235300205346880) (lf 647243) (lf 647243)) (node (lf 9445854497302812360920) (lf 134702523744288) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1237139) (lf 102261695397899) (lf 855785094336987158) (lf 1237139)) (node (lf 1466531) (lf 94563771777068) (lf 1466531) (lf 1466531)) (node (lf 14832853197) (lf 1026932871938097228) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 138003206242352) (lf 3162391) (lf 3162391))) (node (node (lf 10805813389) (lf 126452897726550) (lf 882806693040783396) (lf 10805813389)) (node (lf 1581121) (lf 1035922480751755308) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 136347495776342) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 972854494452875272) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 1026906483658752028) (lf 891817192172601406) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8456585268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 138004682309640) (lf 15906480301) (lf 15906480301)) (node (lf 3285391) (lf 1044936277747367944) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7305793433487435923464) (lf 286725)) (node (lf 29139809902627) (lf 9150422815860589019164) (lf 118760410644548) (lf 29139809902627)) (node (lf 1035937878814244998) (lf 8265006138411358617658) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040706222) (lf 1130491476795719692) (lf 16040706222) (lf 16040706222))) (node (node (lf 42333143932933) (lf 3489988619) (lf 7453376395475658784780) (lf 42333143932933)) (node (lf 97318390292645) (lf 102261695397928) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 981890280339488832) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 134704671227936) (lf 2056379) (lf 2056379))) (node (node (lf 29139004465171) (lf 102263037575179) (lf 1044936278686892054) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 94566456131628) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 8265123241897275113548) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 134706147754032) (lf 3326231) (lf 3326231))) (node (node (lf 14832345237) (lf 136347495612427) (lf 1044936279626416164) (lf 14832345237)) (node (lf 175926222913568) (lf 981886979388424244) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273482311) (lf 1008926170412744794) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178821) (lf 6124985639985762959368) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3375485) (lf 6124985642184786214924) (lf 1335443)) (node (lf 1368103) (lf 85769021194268) (lf 999917877283504190) (lf 1368103)) (node (lf 128107668906183) (lf 1116994970223034426) (lf 128107668906183) (lf 128107668906183)) (node (lf 2056437) (lf 138004682342412) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 8456044555) (lf 972867689397911572) (lf 253969)) (node (lf 8707709974640019669132) (lf 1008916274136809512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 794697) (lf 918844282260521032) (lf 794697) (lf 794697)) (node (lf 9445858999802391134396) (lf 1103490771363348516) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1237139) (lf 1116998269764829248) (lf 7305649331493499338784) (lf 1237139)) (node (lf 855785096216887446) (lf 864785694911365164) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1008928926708908190) (lf 123151745466452) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 134704671473726) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 123154362876000) (lf 999900283486847014) (lf 14966595743)) (node (lf 4765294659) (lf 1008916274136809524) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 1117015860944126048) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 7305586267904576503816) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 112159246352395) (lf 7305631306099873546252) (lf 10000343173)) (node (lf 26940786647049) (lf 1026906484061798428) (lf 130857454731368) (lf 26940786647049)) (node (lf 58829979639883) (lf 900825484228100160) (lf 58829979639883) (lf 58829979639883)) (node (lf 991349) (lf 1103509461987557396) (lf 991349) (lf 991349))) (node (node (lf 927837191354318982) (lf 109960223064116) (lf 1071964473386369044) (lf 927837191354318982)) (node (lf 12819226791) (lf 8456405032) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470535) (lf 1117002666804428872) (lf 52232641470535) (lf 52232641470535)) (node (lf 3285391) (lf 1103492970520854566) (lf 3285391) (lf 3285391))) (node (node (lf 12416458889) (lf 1117002667811340360) (lf 7231979448788838760480) (lf 12416458889)) (node (lf 12819341499) (lf 1008900880974118956) (lf 12819341499) (lf 12819341499)) (node (lf 1153045214430691488) (lf 1035953265466703956) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3457325) (lf 134706147934278) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516209168) (lf 136347495776267) (lf 972874287944171562) (lf 10625756967207516209168)) (node (lf 46734412161093) (lf 7114227764) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500754985) (lf 675614718748180488) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473755) (lf 828752500516749320) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 85767678558219) (lf 1071950179198124044) (lf 1237127)) (node (lf 102816082649251) (lf 94565113888808) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 1035933474257272896) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 134704671146006) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 864793387331960843) (lf 972867689532129302) (lf 11879456905)) (node (lf 864788446912544912) (lf 1117015860944044072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 190221820584018) (lf 1117002666804592712) (lf 190221820584018) (lf 190221820584018)) (node (lf 3195149) (lf 1103509463463952426) (lf 3195149) (lf 3195149))) (node (node (lf 119857371906194) (lf 126450682986507) (lf 828753601907441700) (lf 119857371906194)) (node (lf 69823350956079) (lf 9150566939844758159404) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134604255219359170596) (lf 1035951066443415638) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440955) (lf 134706148212840) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 774704901304713244) (lf 7305793455477668479024) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1026943867054456884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542600) (lf 1103490769484300296) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539301) (lf 7231889363602151653384) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 972886380290555912) (lf 548875)) (node (lf 55528894308389) (lf 9150449837458353291292) (lf 118760544862278) (lf 55528894308389)) (node (lf 4899528773) (lf 900822185827434554) (lf 4899528773) (lf 4899528773)) (node (lf 24696913968) (lf 1130494775330652172) (lf 24696913968) (lf 24696913968))) (node (node (lf 81000834017446539126980612) (lf 109960223064104) (lf 8191264172823892541452) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 105558753935400) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1008911878103760960) (lf 14966972615) (lf 14966972615)) (node (lf 2056413) (lf 1103509462792863776) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122309) (lf 105562176651328) (lf 1071961174985654294) (lf 46732801122309)) (node (lf 12416606375) (lf 837764095804915756) (lf 12416606375) (lf 12416606375)) (node (lf 69825498701911) (lf 9150566957436944203852) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473693) (lf 138001864130628) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 1008926172358901850) (lf 8560199067492894195748) (lf 103914386137229)) (node (lf 106115691323553) (lf 900825483422728244) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400238713586335782) (lf 9150612001129799385178) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3162439) (lf 7231790284410349322248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3473789) (lf 7010429357724455305228) (lf 1089541)) (node (lf 10847144907794660253702) (lf 1008892084881113116) (lf 972886384317087812) (lf 10847144907794660253702)) (node (lf 119310502109321) (lf 9150566947541339553850) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056439) (lf 1103473178103300116) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 94563771711499) (lf 8191102047635353419796) (lf 647199)) (node (lf 3288719399) (lf 112155823800360) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 981894675970031688) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 1103509463061299236) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805764233) (lf 109960223162440) (lf 7305658338692754096160) (lf 10805764233)) (node (lf 1107989974287171734) (lf 8265042159511796252716) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510338081) (lf 8456421460) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 138004682752062) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 123154363039840) (lf 8191210143922015158310) (lf 12819095703)) (node (lf 13624713411) (lf 1117002666804314164) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1117018059967381604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 6125039683181291503624) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 85764591550475) (lf 972867688861040652) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 1116978477548781596) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120410282221763) (lf 9150485886046581620800) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 1103472078725873686) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 9060401204) (lf 8560181044298291658772) (lf 3288473613)) (node (lf 35737416622121) (lf 7114244136) (lf 35737416622121) (lf 35737416622121)) (node (lf 65427317907479) (lf 9150566955237920948296) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 1130525563401519142) (lf 3350935) (lf 3350935))) (node (node (lf 828750302433935496) (lf 981896874993221643) (lf 972885282389524512) (lf 828750302433935496)) (node (lf 9224227824150620029098) (lf 94566456393772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778806339) (lf 126450951569492) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 1130525565817438282) (lf 3211569) (lf 3211569))) (node (node (lf 12953329823) (lf 136348502573176) (lf 999900283755282474) (lf 12953329823)) (node (lf 97926090784102505085681668) (lf 123151745466420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258153) (lf 1103472077786349576) (lf 7047258153) (lf 7047258153)) (node (lf 3318163) (lf 1071946880394756104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 1008892084880637963) (lf 8560081960708442816524) (lf 9740061023700435124228)) (node (lf 102266125508770) (lf 109955995041832) (lf 102266125508770) (lf 102266125508770)) (node (lf 1062970472097464516) (lf 981890277923536960) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 206716307144808) (lf 1130531059885998102) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1543675923) (lf 102260219002891) (lf 8191102048734865047574) (lf 1543675923)) (node (lf 105564995960976) (lf 1117019159478976552) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967087323) (lf 1026932871938080844) (lf 14967087323) (lf 14967087323)) (node (lf 3211535) (lf 1130507971886301232) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 9060728916) (lf 828755800930730020) (lf 1286173)) (node (lf 11732696719070832476190) (lf 9150593961442522431532) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 128108474425509) (lf 1035953265466703958) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162431) (lf 5903588682303826657288) (lf 3162431) (lf 3162431))) (node (node (lf 6644097059) (lf 8412490002516081475612) (lf 8560181059691454447664) (lf 6644097059)) (node (lf 47834058006599) (lf 123153758814260) (lf 47834058006599) (lf 47834058006599)) (node (lf 58830516477995) (lf 134704671031304) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 972874285662470152) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 8191264170624869285896) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8043681221830785957916) (lf 1044946176573243466) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 900822188511789114) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 1130500272888872972) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 123154362794024) (lf 7305586274501646270484) (lf 95118293049477)) (node (lf 103915728511117) (lf 1026926274868150312) (lf 103915728511117) (lf 103915728511117)) (node (lf 647245) (lf 1116998268758081600) (lf 647245) (lf 647245)) (node (lf 2105565) (lf 1130494776941264932) (lf 2105565) (lf 2105565))) (node (node (lf 10537312403) (lf 105558888153099) (lf 972886381230080022) (lf 10537312403)) (node (lf 12416508055) (lf 864785692092792876) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451407) (lf 1008918475173527628) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 134705074077790) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 119853881704459) (lf 828759099599880230) (lf 4228128799)) (node (lf 141300197695665) (lf 1008911876090232884) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 1035947769519194202) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 8559955857719852957704) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 972858892767887372) (lf 4630585349)) (node (lf 15503581351) (lf 8265123215508996046876) (lf 130856380825668) (lf 15503581351)) (node (lf 972888033719779464) (lf 9150593969139103825978) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056419) (lf 1103478675661520916) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 94565113888779) (lf 7305703368091958116372) (lf 1433745)) (node (lf 4228243495) (lf 1117004865827602472) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 109958277005384) (lf 5839151171) (lf 5839151171)) (node (lf 17248821441) (lf 1103478676869480486) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563860617) (lf 109956934729739) (lf 972874287273082912) (lf 14563860617)) (node (lf 2039993) (lf 9150485875051465343020) (lf 2039993) (lf 2039993)) (node (lf 123710025179297) (lf 119853881704532) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457321) (lf 1103509465208782916) (lf 3457321) (lf 3457321))) (node (node (lf 35736342749213) (lf 1117018060974129252) (lf 8560181054193896308774) (lf 35736342749213)) (node (lf 14161600707) (lf 1008918473160097844) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1117019159881777254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 7305631303900850290696) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 837755296490422283) (lf 7453232280287582666764) (lf 13221798021)) (node (lf 58827026571307) (lf 864785690750451752) (lf 58827026571307) (lf 58827026571307)) (node (lf 119860459299010) (lf 8412634137495366893632) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147495) (lf 1103478675795738646) (lf 8121147495) (lf 8121147495))) (node (node (lf 139273) (lf 123154362794036) (lf 130856380432404) (lf 139273)) (node (lf 3288703017) (lf 1026940568519524392) (lf 3288703017) (lf 3288703017)) (node (lf 136904298930377) (lf 1008916274808094792) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 138004682555430) (lf 3383707) (lf 3383707))) (node (node (lf 972878685320429704) (lf 112157300195339) (lf 972886381901168672) (lf 972878685320429704)) (node (lf 12953559213) (lf 1035922479141011500) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 8456585300) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 122060287156318) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893777) (lf 900805692213231644) (lf 891813893100847152) (lf 106113677893777)) (node (lf 125907840311491) (lf 136347495612468) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032745) (lf 1103478674856214536) (lf 8121032745) (lf 8121032745)) (node (lf 3440993) (lf 7010510420318724866056) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205152083120300038) (lf 1116978477548142599) (lf 118759604977676) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 123151745187880) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 105560230510656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303956185273) (lf 1130496975696117792) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220755) (lf 1008908580172857402) (lf 7305703369191469744150) (lf 1220755)) (node (lf 3557187619) (lf 136347898544168) (lf 3557187619) (lf 3557187619)) (node (lf 14698569931) (lf 112158642438220) (lf 14698569931) (lf 14698569931)) (node (lf 3326223) (lf 1103492971191943216) (lf 3326223) (lf 3326223))) (node (node (lf 156132597465100) (lf 123154362794070) (lf 7305703376888051138596) (lf 156132597465100)) (node (lf 12819325103) (lf 1026915281496997932) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 126450951569494) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 828739306377019400) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 774704906270769180) (lf 130856380661808) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 126450951569460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 1103509461182251016) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457387) (lf 909828288926007304) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1071984263790657544) (lf 1597573)) (node (lf 125355869642914) (lf 918820091662532636) (lf 1044957171689521246) (lf 125355869642914)) (node (lf 7047028745) (lf 102261695610938) (lf 7047028745) (lf 7047028745)) (node (lf 811059) (lf 134704671064076) (lf 811059) (lf 811059))) (node (node (lf 774704907479523460) (lf 7113867275) (lf 8191075026037589147668) (lf 774704907479523460)) (node (lf 6936768500368374268044) (lf 918844280247222312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 630857) (lf 918844280918343752) (lf 630857) (lf 630857)) (node (lf 2007229) (lf 134702523777060) (lf 2007229) (lf 2007229))) (node (node (lf 1252017190627065862) (lf 1026926277217255488) (lf 1044953870872936470) (lf 1252017190627065862)) (node (lf 12013854871) (lf 8412580083304722071596) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195727) (lf 1117004865827848268) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326241) (lf 16443621560) (lf 3326241) (lf 3326241))) (node (node (lf 6375858207) (lf 119855223881739) (lf 882806693175001126) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 918844280247222324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 1026943867457142880) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 6124994647185017716744) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 6272568601973985820684) (lf 2483200005)) (node (lf 57727112241189) (lf 8486511165991677591580) (lf 8560289158177139441734) (lf 57727112241189)) (node (lf 1044953874296242312) (lf 1116994970223198266) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1859763) (lf 1130507970007253012) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 94566456066059) (lf 130854232948756) (lf 1695879)) (node (lf 16040468655) (lf 123151745450024) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685304900) (lf 1008916274136924232) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3219847) (lf 1130507971215212582) (lf 3219847) (lf 3219847))) (node (node (lf 14563942549) (lf 1026930672914726923) (lf 118759605141536) (lf 14563942549)) (node (lf 1414164371814629418) (lf 8486421102795223040044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1013431976714764448) (lf 1035951066443415636) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309867) (lf 134704671539270) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 126450951569419) (lf 828759099868315690) (lf 10625612834976808796176)) (node (lf 1613893) (lf 5772050484) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 16846274677) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490135) (lf 8560009900915381501960) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 7453250294686092181516) (lf 188423)) (node (lf 90067113590792198824411146) (lf 981879282806915112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996941) (lf 105558888316992) (lf 5167996941) (lf 5167996941)) (node (lf 7986798679) (lf 1130507970141470742) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 136348502523956) (lf 8191075027137100775446) (lf 9731940489)) (node (lf 4362477585) (lf 119855223881768) (lf 4362477585) (lf 4362477585)) (node (lf 136354476007624) (lf 9150611991234194735176) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260681) (lf 1130512369530224682) (lf 3260681) (lf 3260681))) (node (node (lf 14698127507) (lf 5772050443) (lf 999917875270238240) (lf 14698127507)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1035947767908483158) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 16443621592) (lf 3506485) (lf 3506485))) (node (node (lf 15100813457) (lf 1026906483658653724) (lf 1044936280431722544) (lf 15100813457)) (node (lf 125907840311429) (lf 1035947767908483124) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 1103486371437723656) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391845) (lf 972868788104249352) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 85770362912779) (lf 7305793435686459179020) (lf 106507)) (node (lf 1351106279510458404) (lf 8456142888) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 647239) (lf 8412697187890150195264) (lf 647239) (lf 647239)) (node (lf 9445854497302812360888) (lf 1103486373048336416) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 1116994970222804999) (lf 882806692101259286) (lf 14161207443)) (node (lf 1466515) (lf 981879282806980652) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 1035940071327055948) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 1130525564072607792) (lf 3211543) (lf 3211543))) (node (node (lf 12684894365) (lf 9060565078) (lf 891813892295540772) (lf 12684894365)) (node (lf 35738356162593) (lf 1116987273641803820) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003056068993060733092) (lf 8456585302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473729) (lf 8190984947447971807240) (lf 3473729) (lf 3473729))) (node (node (lf 12013887651) (lf 1116978477548339228) (lf 909831590682116158) (lf 12013887651)) (node (lf 127007083520195) (lf 136347898544180) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307430383788) (lf 666609718516678668) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375473) (lf 130854232850440) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 548869) (lf 3539313) (lf 7453367386077380771848) (lf 548869)) (node (lf 55528894275619) (lf 864776896133988380) (lf 999906881764573252) (lf 55528894275619)) (node (lf 1035941177416278150) (lf 864793390150582330) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407076245678) (lf 1103472078054785036) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 102263641554984) (lf 972886380558991372) (lf 42334217805837)) (node (lf 103915728511147) (lf 1116994970222805032) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 8412724209487914467392) (lf 13893198023) (lf 13893198023)) (node (lf 3113076) (lf 138003206111264) (lf 3113076) (lf 3113076))) (node (node (lf 46732801122323) (lf 900825487650652224) (lf 130854232965142) (lf 46732801122323)) (node (lf 1387172460461703188) (lf 7084387488397454164012) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 8412697194487219961932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 138004682637360) (lf 3375389) (lf 3375389))) (node (node (lf 12684861581) (lf 9060728918) (lf 130854233079844) (lf 12684861581)) (node (lf 106115691421881) (lf 1008908577555300404) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 9150593986731289870426) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 6493920521460625080328) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3391869) (lf 6272559594774731063308) (lf 1597587)) (node (lf 10846892702916925472774) (lf 1116978477548601372) (lf 1044953873557291070) (lf 10846892702916925472774)) (node (lf 119310502125705) (lf 8265123232001670463546) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 1130491477332590612) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 94561490010123) (lf 8560027921910960783380) (lf 253963)) (node (lf 8707709976289488437388) (lf 1026930672914726952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510157841) (lf 9150503904843137646664) (lf 6510157841) (lf 6510157841)) (node (lf 69826975096895) (lf 1103492970386636836) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302679) (lf 105562176995392) (lf 972867690203217952) (lf 1302679)) (node (lf 1107989974287270054) (lf 900814489111822380) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123160269275294) (lf 126450683002964) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211559) (lf 138003206357054) (lf 3211559) (lf 3211559))) (node (node (lf 1302679) (lf 123152416636939) (lf 1044936279760633894) (lf 1302679)) (node (lf 5033730115) (lf 1026930672914726964) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 123153758896224) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260753) (lf 972859992011096072) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074084997) (lf 9060401163) (lf 1071944681639903244) (lf 11074084997)) (node (lf 57727649128485) (lf 9150611967044938924060) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 900825484362317888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 1130531059751780372) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 109955995041803) (lf 7453376399873705295892) (lf 1187857)) (node (lf 16040452263) (lf 123151745466408) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 109959619199048) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 1130514568285077542) (lf 3293443) (lf 3293443))) (node (node (lf 14563942537) (lf 109960223506504) (lf 7305766425083811184672) (lf 14563942537)) (node (lf 12685107371) (lf 1026915279752036396) (lf 12685107371) (lf 12685107371)) (node (lf 1859683) (lf 125351439925332) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 138004682817606) (lf 3506477) (lf 3506477))) (node (node (lf 10805829789) (lf 9060728938) (lf 8560081977201117233194) (lf 10805829789)) (node (lf 55530505183301) (lf 136347495596084) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273269289) (lf 1130485978969063432) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490139) (lf 7231862342004387381256) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 981870486713761803) (lf 828759097855049740) (lf 1368199)) (node (lf 837765199746654370) (lf 1116987273641295912) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 112713566560397) (lf 105560230494272) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 138003206029334) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879587985) (lf 900822189115768890) (lf 8560027923010472411158) (lf 11879587985)) (node (lf 105564995961004) (lf 1035953265466703912) (lf 105564995961004) (lf 105564995961004)) (node (lf 190221820584010) (lf 109959619362888) (lf 190221820584010) (lf 190221820584010)) (node (lf 3244301) (lf 138004682588202) (lf 3244301) (lf 3244301))) (node (node (lf 119859250970780) (lf 7114227723) (lf 7305658340891777351716) (lf 119859250970780)) (node (lf 69823350956063) (lf 981879285223211052) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134604253569890156580) (lf 123152416637014) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473723) (lf 138004683096168) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 774704903452196892) (lf 8560172052492199690288) (lf 2885984291)) (node (lf 1026932878448541828) (lf 1035951066443415604) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117020816129425608) (lf 1130512367248523272) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359079) (lf 828759097586614280) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 8191246156226359771144) (lf 286739)) (node (lf 55528894341157) (lf 864776898818342940) (lf 999907981276201030) (lf 55528894341157)) (node (lf 40136939708425) (lf 8265042167208377647162) (lf 40136939708425) (lf 40136939708425)) (node (lf 974965) (lf 1103475376589717516) (lf 974965) (lf 974965))) (node (node (lf 112709673787525) (lf 112159246352424) (lf 1071967771384430604) (lf 112709673787525)) (node (lf 103915728511141) (lf 105558888153128) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 1026926275271098432) (lf 16040714439) (lf 16040714439)) (node (lf 2056381) (lf 1130531060557086752) (lf 2056381) (lf 2056381))) (node (node (lf 10182836931262867980292) (lf 105558753935371) (lf 7305793441184017317910) (lf 10182836931262867980292)) (node (lf 12819308711) (lf 9150422824656682041388) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701903) (lf 981896877409255500) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 134703463465030) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 1008926169741606923) (lf 999917875538673700) (lf 8117414157133615890572)) (node (lf 106115557171377) (lf 105558753935412) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643271) (lf 1026940570264436826) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 7305577260705321746440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3506557) (lf 7231790286609372577804) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1035913683047989276) (lf 8560181070686570725444) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 8412724206189379584058) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023651) (lf 1130494775867523092) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 1008900883591462956) (lf 7305676346494193844244) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 981896874993221672) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1008916274136907848) (lf 5839167571) (lf 5839167571)) (node (lf 210015244501054) (lf 134706147655716) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 12416458903) (lf 109956800512011) (lf 8191102054232423186464) (lf 12416458903)) (node (lf 1107989973884518550) (lf 8412616112101741101100) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 193520556818464) (lf 1008926169741606996) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326247) (lf 1103490773510832196) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 123153758814219) (lf 7305793449980110340134) (lf 14966579351)) (node (lf 14161584323) (lf 109959619084340) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 125352782151780) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 6493974564656153624584) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 8560027917512914272268) (lf 13221601413)) (node (lf 10920940888539839889416) (lf 85770363551772) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 981897982156300482) (lf 900825487046672448) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007269) (lf 1130493676490096662) (lf 2007269) (lf 2007269))) (node (node (lf 139277) (lf 5771788299) (lf 1071965572898013204) (lf 139277)) (node (lf 3288719401) (lf 136347495612456) (lf 3288719401) (lf 3288719401)) (node (lf 65426780905495) (lf 981894678385999944) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 1103509463195516966) (lf 3416479) (lf 3416479))) (node (node (lf 972865490509791368) (lf 1008918475777507404) (lf 8191237162221244547104) (lf 972865490509791368)) (node (lf 12953559227) (lf 981879282807259180) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 1117019159478976596) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 1103509465611436106) (lf 3244337) (lf 3244337))) (node (node (lf 10805813393) (lf 136347898544139) (lf 1044953872215113770) (lf 10805813393)) (node (lf 97926681079912863791333380) (lf 125351037157428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1103473177297993736) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 6272640657369000624136) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 1026906483658555403) (lf 882806691430170636) (lf 9740205138888510980100)) (node (lf 102266259726498) (lf 5637570600) (lf 102266259726498) (lf 102266259726498)) (node (lf 990904631520952460) (lf 1008911876090413120) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303956300009) (lf 138004682424342) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5570207763) (lf 102263641784378) (lf 7305676347593705472022) (lf 5570207763)) (node (lf 105564995944592) (lf 126452293746728) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245066955) (lf 1035940071327039564) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 1103489672657010736) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 8456405003) (lf 972870989006585892) (lf 18143888187405)) (node (lf 12953575611) (lf 1008900882987483180) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 125351439925334) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 6051162634893771505672) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 8486276978811053899804) (lf 1071965574777061424) (lf 11208532131)) (node (lf 56630687899719) (lf 125351439925300) (lf 56630687899719) (lf 56630687899719)) (node (lf 199018786078794) (lf 138003205914632) (lf 199018786078794) (lf 199018786078794)) (node (lf 3359083) (lf 8560081958509419560968) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 999917873659625480) (lf 1106053)) (node (lf 125905692565667) (lf 8265042150715703230492) (lf 122060287705182) (lf 125905692565667)) (node (lf 7047028805) (lf 8265060181606887161914) (lf 7047028805) (lf 7047028805)) (node (lf 974931) (lf 134702523580428) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 125353386082344) (lf 7231844334202947633172) (lf 112710479093893)) (node (lf 130304007577741) (lf 105560230330408) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510207049) (lf 105561572851776) (lf 6510207049) (lf 6510207049)) (node (lf 2105533) (lf 1130496975964553252) (lf 2105533) (lf 2105533))) (node (node (lf 10537312389) (lf 981890277923356683) (lf 8560181045397803286550) (lf 10537312389)) (node (lf 16577405095) (lf 864785692227010604) (lf 16577405095) (lf 16577405095)) (node (lf 69825364418639) (lf 9150611993433217990732) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244321) (lf 134705745166440) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 1117012562409111559) (lf 7305703377987562766374) (lf 6375612447)) (node (lf 141300197630113) (lf 1026926274868150324) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805324288199) (lf 1117012562409242714) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 1071938084301602824) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 8191020978444014092300) (lf 1409392645)) (node (lf 1035923583015338118) (lf 981870487788011548) (lf 999917877820375110) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 1008908579568877626) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056403) (lf 1130500273425743892) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 1116987273641295879) (lf 882806691967041556) (lf 1695889)) (node (lf 11879702699) (lf 112158642372648) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 1117002666804412488) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 1130500274633703462) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14564139159) (lf 981894675969933323) (lf 882806692772347936) (lf 14564139159)) (node (lf 16711688377) (lf 900814491930394668) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 1117012562409111636) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522857) (lf 1130531062973005892) (lf 3522857) (lf 3522857))) (node (node (lf 35736342732817) (lf 1117018059967332363) (lf 999917875672891430) (lf 35736342732817)) (node (lf 15235342531) (lf 1026932871938015284) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 136347898544234) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 7453205256490795139080) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7231862348606289805445) (lf 864776894657298443) (lf 828755799320117260) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 900814488306286632) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860593516738) (lf 8486421113790339317824) (lf 119860593516738) (lf 119860593516738)) (node (lf 8121147479) (lf 134702523662358) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 125351036878859) (lf 828750302432985110) (lf 3288604689)) (node (lf 4362477613) (lf 1035947767908483112) (lf 4362477613) (lf 4362477613)) (node (lf 15101272265) (lf 9150593976835685220424) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 1103478677137915946) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320413320) (lf 1117004865827602439) (lf 8191246169420499304480) (lf 972878685320413320)) (node (lf 12953559197) (lf 94565114232876) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 136347898544212) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 134705074339934) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938193) (lf 85767544438812) (lf 909828291610361904) (lf 123705863938193)) (node (lf 125907840344261) (lf 8456421428) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047028777) (lf 1130500272620437512) (lf 7047028777) (lf 7047028777)) (node (lf 3490145) (lf 7231871349203642138632) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9731907717) (lf 1116978478555529244) (lf 1044936278015803404) (lf 9731907717)) (node (lf 24741897609229) (lf 125351036878888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 1116998268757917760) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303956054201) (lf 1103478676466827296) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013707411) (lf 1026922976333217803) (lf 972874286601994262) (lf 12013707411)) (node (lf 3557187603) (lf 864785690750517292) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675210) (lf 981896874993303628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 1130514568956166192) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305586188) (lf 123151745466379) (lf 972874287541518372) (lf 1279039888305586188)) (node (lf 12819325087) (lf 1035922479409578028) (lf 12819325087) (lf 12819325087)) (node (lf 130307497435301) (lf 1117019159478976598) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 7231754255613330292744) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 900805692213329948) (lf 1071984266475012144) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1117019159478976564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 1130531058946473992) (lf 15906676941) (lf 15906676941)) (node (lf 3506539) (lf 118759604944904) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 5534689831825006821388) (lf 1204359)) (node (lf 1026915284114751620) (lf 918820093004709916) (lf 130856783380574) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 1116994970223018042) (lf 119310502125765) (lf 119310502125765)) (node (lf 679987) (lf 1103503963892465676) (lf 679987) (lf 679987))) (node (node (lf 918820095555379332) (lf 136348502523944) (lf 1071944682176774164) (lf 918820095555379332)) (node (lf 8707709976289488486564) (lf 109956800512040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167980561) (lf 8043699260418551283784) (lf 5167980561) (lf 5167980561)) (node (lf 1941725) (lf 138001058660388) (lf 1941725) (lf 1941725))) (node (node (lf 10256777031044682629126) (lf 1026926274868150283) (lf 130856380448790) (lf 10256777031044682629126)) (node (lf 12819161239) (lf 8486367059599694495788) (lf 12819161239) (lf 12819161239)) (node (lf 123160269373646) (lf 112158642618444) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178789) (lf 16846274744) (lf 3178789) (lf 3178789))) (node (node (lf 1319071) (lf 1026943867054456839) (lf 891813892429758502) (lf 1319071)) (node (lf 9445602264933595480224) (lf 109956800512052) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526567) (lf 9150612004428334268512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 6493929528659879837704) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 7305586270103599759372) (lf 4630683653)) (node (lf 26940786663433) (lf 1008892085552283676) (lf 1071984267951407174) (lf 26940786663433)) (node (lf 1663051) (lf 102263037968442) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 1103490770289606676) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 102263641554996) (lf 7305766418486741418004) (lf 1433759)) (node (lf 11745452199) (lf 125351037141032) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685304852) (lf 1026930672914841672) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227907) (lf 1103489671985922086) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 1035937874518523976) (lf 999900283084193824) (lf 12416360585)) (node (lf 172627486793778) (lf 9150503889449974857772) (lf 172627486793778) (lf 172627486793778)) (node (lf 9445746397716005191840) (lf 123152416637012) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375405) (lf 1103503967784779846) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884652048) (lf 1117019160485757030) (lf 7010555475006696325162) (lf 10625756950164884652048)) (node (lf 42336097181763) (lf 119852807913524) (lf 42336097181763) (lf 42336097181763)) (node (lf 8121032807) (lf 1103458883646619656) (lf 8121032807) (lf 8121032807)) (node (lf 3359067) (lf 1071944681371467784) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 85770967351324) (lf 972870987395973132) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1008900880973791272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167947789) (lf 981890277923520576) (lf 5167947789) (lf 5167947789)) (node (lf 16712130791) (lf 1103490770423824406) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 136347495333899) (lf 1071944682310991894) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1026943867054456872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794139) (lf 1026930674659786824) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 1130514568553513002) (lf 3293449) (lf 3293449))) (node (node (lf 14698373277) (lf 119852807913483) (lf 1044953871544025120) (lf 14698373277)) (node (lf 35738356244527) (lf 8412697176895033917484) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 119853881704534) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 16846274776) (lf 3522869) (lf 3522869))) (node (node (lf 15101075617) (lf 85769020833820) (lf 130854233178160) (lf 15101075617)) (node (lf 1026932878649893058) (lf 119853881704500) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835915977) (lf 1130507969201946632) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 8191102041038283653128) (lf 3424613) (lf 3424613)))) (node (node (node (lf 352267) (lf 94560953106439) (lf 972885281047347212) (lf 352267)) (node (lf 1351106279510458380) (lf 900822184887795752) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 778319) (lf 8486484164185122619456) (lf 778319) (lf 778319)) (node (lf 9445854497302812229816) (lf 1130507970812559392) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1466515) (lf 1116994971229945914) (lf 891813891356016662) (lf 1466515)) (node (lf 12550824099) (lf 1008900880973856812) (lf 12550824099) (lf 12550824099)) (node (lf 15101305037) (lf 112157300277324) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 1103509463866605616) (lf 3227927) (lf 3227927))) (node (node (lf 14832378013) (lf 7114244107) (lf 909828290805055524) (lf 14832378013)) (node (lf 175926223028272) (lf 94566456573996) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 136347898544214) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506497) (lf 8559919828922833928200) (lf 3506497) (lf 3506497))) (node (node (lf 15235113123) (lf 7379535384781250838556) (lf 118760007991358) (lf 15235113123)) (node (lf 127007486189767) (lf 7379562422871689527354) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040902862) (lf 1103463281961631756) (lf 16040902862) (lf 16040902862)) (node (lf 3408241) (lf 7231979435594699227144) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p34364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc4187805b01023b54156823f25c14c3e24485288f1b20843c6530d90461bb2985c1a30d0a0aec1c683788447088c78f53098e2606fa5bdc68f0d121a145bd5307837a02bc9748712a60b1a14341816694a718e4316806500ce0caa111c68514a6088c783838906f202cc17253018d721b5c03642598d0a068c1c583788447088c773825904e63ac413a8e25009a086c59ec02514cb06a492d4a5384463b9c12c82bb1e0e09cc75882751c4a02fc529487f80be089c39286b90dae034c978887f000601b2529c04d0436009492d487f80be08fc08e82270da31c043fd872a8d9f047403686bd8df6111641086d684b3111478f83891e0e0964368821d1d6208e41878ed4888b06a4342837904b21b4416282bb1daa3c1c11c821d1d610c461c48f1e84b71b2439642598d0629a452e825903622cf47b14259862229943428a5304463b9c12c825b0da21b3c2a5887f11021a0c52e8a690d7a18e4316835d26020de416282bb1daa0cac78382270e521b043778445015e035c0698e91028a37ea222d2df088a1abc2f79303906e1fc641487f0a6033c7c1bd8a650d0a294c1118ee704b221fc44086bd07124b8478352ff85764bf607082e8a5f71cb405786c90de54bce342868325dd088e34282c104d5087610e801b04451af69788e910322029c05286d10d9e1a14341816702d605e40b6817b003200940758e491c4a00dc04486e50dce1af4360874d0dee4bcc10f8eb1041a043a979d2f11d22064405580a50d0a4bcc1bc837b071a0b7c78352f183221a14341819325e14be60f48226a5e7064434180c325e64bde2948f62a5eb0c4473752f38d0a1a0c0cd92f19cde4bbe07d816a8e970b7c057874b25d3208437552e18d06036c16f874b0d721bac057847b08fa4aaa96fc683090a120c955cf4725463d4a59ec51314b51b5603192aa8da31b44344862d0c4a1b5419a867c8dab1b447af86791e3d1b467af835d167a16dc3688b810daa10c42ee8dfb1e3e2de4533830f0cb23b54355823f1076200e30686d38da6200a36acb3d0da216dc59a8a6717021a34344835d25be3c1c30682bb05d21ff407386d5106612943578b6d0a0a150296fc2d916460cc478f52ab8d1e1a2434292aa8da316dc1ae8b770da2195c5ad52ab80f6052c0a380b316f702d407283a306f11b462db8f5f0cce205c368880110261b541ae8b7725562cdc45d860d059612745a092df16f629a416c8b2525c237ec209823f1e8e166c76a52e18d1e1a2434186350c5a4b8495185b5061e051c1d152e18d1a1a2c236847307ba4ba296fc7e7166e2dfc2a7858b07de2d6a955cb7f0b6e10c42ee8dfb16f629a432a854f0cce204c40b86d50da21f9c400858d047e18325bbc6530d562d8692b8666967b3d7c97092ef1ece189434586350af218b42df8b3d0b56107c9554b3d8d062cc45bb8b6107ae0f4c96f8b3ca5df174c7b352e18c6a189434585791ece18b49708b3514ce171c5bc8dbd0b594b863418b6516fa0f5c1e992e0a5db01a41d58404a5d70074014821aa5d3037403d52e78cb24b9635592e390661b54412c8250d0d4b8659f92df88aa110c7a952dd81ca0ba292dc6850d0605aa5b8c65324b51b3e1ae8b750d9e2dcc32986ab10661b544098b711b7b0c3c78f431186223c7a5b8cb750ca636f431a862d0cd216dc2d685bf16e11b3e36784d91ebd1b3e3418b5f16ea2da428486cf1ec54b0e060837883f74b0c3b041f983f207ec32052db812211da96cc6530d594b5e40a92d590521d5a5a9c8170da21dec1bf46cf96a61b3c5b98b2f965e1b4441586450d0d2cbe32b8645102e19aa367c6cf16d2129426d8b2ea5a7192425784bea5a319741f784d08d9f1b3c96592cf83620de4966c0c30a4d4b2e33092c58c9a1acc199867e968f1dfc1c046cf96ea0dbc58e835d16d214145a9865b0d5a20cc41b86d50d9e1f443e092c5168d4b2636a87768fab14bc32484af0faa1ebc25f52c785b249e2962c4af0a5e06e44f6815f09ca2d7a961c8350ea94b0618381f58d0e07d43ac52bf8c8a19aa3d7c8190f5d1efe3df88350e0d4af63d592bb906a1efa95cc4d1256f1eac3dbc8350f6d4ad640c8758a5670d5c35252b18582099a957c2bf04d14ab640b88190fa94aae2e985d514ad4aa632484af09794a9e00c802707c14a96246928c8a470ecc29152a3890e0ecc22b52a18822403294fc72510421d2a3b6c8210ed94a761aa86a4880301a4200529b8ff61c022cbc58f0b2e190294cc0bd00554a5e3238569252b1a1c3ef81f5903220aa0f9c1f303ea1902949c069090e1002948c49101894a3e27f8472a51b0694290528b8cbe1a02944c02702314a1e27f8476a50b0bb4941c0bf03c14a0603180e500f549fe031842f00f549f6073839305d949ee15e86068a47121c227451f8a46030428f52798d0e0dfc41388290ef149de2fd86370c5249d628183590d4949ce28186a4a4e3110c271926f8d0e1efc936c835104949ae0fb8266a4d31914334856524cf20543eec8290fb9499613e92638d0e1d14402882ca4c313fc35245158a2a1aa292fc44309d1497632286530b6216dc92dc66924b31aac92bc81324ab20d441952538c8a195c335525182020592927c6450bb219b2926c6450cd61864182524b8a0e12cc271524985ae09f2333c6450ccd491e24e84a51a25) (ReplayFast.packedGroup 6 0x1a149ba8205102e0bcc1818819180e2c343bd837f06ba0cbc64b8ae3054a4d647194205950a0924325806b272a1d649ba881710321dec40988351066205441487630eae194c1068209040a0914101833100b64bcc34186390c5a1a141838103029e1d84068849706fe0d740ca836506c64d9c1978c2b11f62b8c28a80af0dde204437f8c971ca603b49a44c978d0a4e0a571c68b0d1e4e6a24bc6250c6a1a2c3428923180e323c1a1833f0af615fc159825f032a10ac39c8c4b10461bb438a80af092e070a3b0d2f30d0a392c1c280ed1246301c1a1833f25b20acc571475980d64e5419a8331150a1a1461f8c9717f636dc32582f30ec21d64182824504920e143c0866d0f06207a3acc761150a01ac9ca8331192e2fec19a8db70c961d7c3ac87831032207c3bd8385049619b23b0ca8500d64e543428c3f0662325c5fd83351b6e4b2497986390c5a4e5c197822505e6192c3418d990c4a18d4345837d0ec20c143af875b0f0620143da8735049a16dc2e88daf0af20ef46aa84b109791d86542806b272a1a1461f8331192e2fec19a8db725924bcc31c862d272e0cbc179868f0d16080c124820926ce4e6441a876106864e6e129829f054a03849c453998c96204c33652c985e6384419f824525914e5e1ae830f0352384499b824504760aec75b5395a5e618e4316814d269e0ca296cc19b03324b6419f8837272720a43b1539180b603440c981bd023a4e3e94f8716a71b02cc176537d81c24df29c5c0e705d94e2615c82eca64b03841489324a70f077c2a25385a6e61dea9c1c1f7057e09ba9c0c52b0a3d4dfe3e686c6a6fb0a4417446698cd24dee34388151052209a9bcc41310ff02bc43f806ea6ef181473752ada55a14ba9bac6530cd14da60d1930b14ca4bd4012801925c2086a72cc8370f8320a43e04bdf8d062f7c2898bd295c7097c08e8acda53e1cea54bc2d906fd2a163428acd150a2b8c54b8af306c606cc1c093690ef12b8e72c8acd03661a0c56c8af30d0a067c0b381d915c6142429785090fa61f5c41487d90f8220f427286170d59396672c811b159a06cc342868315b22bcc31c862d06ba0ca41998af10c8a194c0cf816703b22b8c284852f255a19aa9b9c819102d1bce37980ae9cbb4bcc72e4e59959a39640978e59159a05247335371a6164b82566c685150a2bcc3478689159a0d741b18a9726df0cc41ce4e59a5e639629abc7bd0fb220f2566c685150a1a0c56c8af3159a196c28986ad106e20a43b19356a6db20a43d6536990521d8c9b4536b8c960bcc18353698d0a4d5c54253678d0a2c345bf836316414d9631c862d065d4b261bf92c90ec14d8e32d850d0d594d861798304a6bf1a14136826b004a02fc92d535d84a60e4c97a8e091c2a09dc74d52f3834e4bca9acc6830d0a4d629adc6830d0a00bc0188e191c7a4d6607a818102d14d5e19f82f314f14d5641a883325b12dee05980e316f54d4e15582ad1d654cfe2428483267d1b3606e86cca6a30b24302534f81ea29929a2c1ef04354cde34293369c23192c708533786620de2708c2f3266d38269a28e091c214d363418edf25463b729a5c8110e514d2608e8e52a68f034c0668dc0a68b09e413a8e96a6871c5c36dc8110db54cc602f823f26614d0602e811ca67f3b1c9518ec2a67b0174091c0af1ebe048a99dc683099614a4766533981b602ba99bc30503f60cfa99ac8350ec14cce06b80d31b9538261398e08a66300c4036532f8eae0c1212cc6390c5a0964195532d90461b92936c6210d0e49b4404532ba5c61ab2994c64525c64b62993d2550fb54c96026809ca647208c39c4eeb83b20e8a392c05f26351bd637588210dc51b36021809c8d931e5c05786cd0de91ae6392872d0d721b2436b87951dd54c8637780ae9dd73bac038531f815e0fdc377931d90221e4298dc1e904514c661d484cb07f54c5e012826ea62b4bd473c531180da000c08e474d90461d32978cf5f015d4ba636280aea53f204437f4f5f8dfe204437746c58d8a1bc23a9c6c90ea53bae00383f69d63208437d4dbd81b239e259ec05d00660344529c06d015e21fe97486d68d83132c09143119dd609146ed40939b7a024a111c37b0379024e43f8eb10622024c76a8223047608f46fd8f6700c6010c03d84311ebd088e43f8eb11daa079402f822304e21a3c34586850d820294055819125e23a449858f07053e0b041bc837b253d1b0643f8eb11daa079402f83110126088c3428b3d1e0e0aec1448ee700fe0ac498886c106f20e2411387291022294c37780c508f202ba360c22306220a2477382b100fe017c0d88f6325be02bc37786c10e524be2988cb3d1e0e4c2c06c8e908d8b1b14380811c967b21fc111868f0d161a14165829f05822cf243fc1a910fd1116222872490ff0c4443f8e9125eb05ec9824f1f8bba088243fc87f1bf63c7c0a58f5e90ff4c441628ed50622088c1488f07047e0a3477381e9055621fc97a529f85be4a7c113531390421c92988c1b30622088c148868f0d121a141bc833107450c460d4822325c20aec342831106f12cf659e826ea5c31a3c345868505460a9c16092e08127088c347868b0d0a02cc05a837905c6024c15182a725c307c4137409384461a1405980b506f20b8c783837b016e09c434786890d06024c06f80dd08a63a441d18dfb1ea6)) (q (ReplayFast.packedGroup 6 0x47a76ac0b3017e0ba2750c2b31dcd3a6e36d87a49d2f132c99e4e959e8e12047a94e798dd602ba715c255055e3b6a713cf010b263bca708ced5056a3cb2702d2fb0451202e414880b0c4136ee1ae832e983b0eac1f0477180b608ec019806c86db030405f86048447034411f82ad0d9d08162c1860881e318e431692f303520cbc708819f0356030405f8c971d2a081471580f0840b1a34344807f010239d49a684cb0a8214b44bb40f181e2325c06080bf0c0a3b9a078c0d51c2206a40c8805b01e2000c9ad811d05664bc2078c0d51d2a38440d48191018202fc05c805b0d061a140788169004a009c0758457023a1c043fd86f10f2602bc15982371e463cb42c185a726323c82078c19f00d6088c6dd81a9044609540b68e951c2208140cf819100b602bc37586ef0de203c441088110ff63a5c38986ff0ee209d412b81211cf23bb40df850d06d9095615982ab1dd9088e0b68e950352064406080bf00b6088c06a80f1015e0acc3028f2c81e338440cf81a925e6064402d86830c7218b437586ef0de2208440887fb0dae1c4c37f806d00de047409080ed01e2095460e81bf0a1a0ca419a8be31b36192c18392d7249d095670293591c4d088e0b68c97040a067c0c8805b0106032474b827104aa09dc05786eb10421c4c11181ef1602086a74bc0c91d2a38440d48191018202e402d80890ec61b9c372840b1022208c37f86ed024202bc26582b31e423cb42d384069d2b06ac06080bf0c0a3d8a747c0c1017e12047a08f631c5f169c3044e0d805e00c470693591c5d39ce02d8035083601ba727c683267d38ae30292de9c234bcc06080bf26ed38261bd82ec9b7703449998e788d9f016c61587cd0e5a089c00780050d9d30ae02d86df0e064c4260ec7190e02064402d86830d0a047409080eb0a0e05a40b681be980f09c41724223832202cc05f868f0d160a94739822305c92f7e00a80af261a1aea39ec7cd0e791e264088788973307c415147978eea1e5a5c4c38905d92dc615e86048deb1bd40574ae3809a0a34566c1f104352a1637680ae902f4d0c0de47ad80a24d123b1c05b0192022403787578db61b9a39ac4b30a0e1392335c5071b410c0e07383028a2b1a1424bc1a906230aec1bc4303a5e618e4316930b27120cba130c0bf2719097603f825c840b2a14102851506060c445ef8763092e01ac9ca833104c21cd458082210c4a1a2c31a85790ca619143358815102e20a440c87570f5a1dec571837f077a1a141b18b89060a187c25e8c1c8e6b1914125823f1da21bec747830f102a3cac414837d0eae2b8a130ca8500d6081428a83030ec64e5424b864506624bcc31c862d0b6e1bec40a881b105220143ab873515c609840d4832f044a0b6412642618a2a0c0c3b184970c8a4bcc31c862d04c20cbc1ae8b7084c30c0c1888a85040a14543b1868f0d061a140b3868d24b603d40c7828d01d601ac9ca8331092e191437d881510521d5c571881b100a1cd413892f300b60894187824d059a2e647258e751cfe01fc0cc8363023a2b341304b998c8a0df45b84ae38d0a301c9b08b988ec74bcc34786390c5a1a2c0cf92f526e22b8c19446fb8c8a4dd2188c3030622067c92d92f5004a1d8a188c2051b764bcc72783030a2a2a1402d806b0d1e18e4316868b092e4e54739865301a2064c188832f044a325c152829f26b20b2c715803101da19ac08e881b0df6201441087350dae09342ec806e86231a3c34581a9266e0b0415d829e860714541028a8500d630ac1818311272a0cc4704830f03524cdc74a82bb047e3a6a704d35f1d2e36ec97986390c5a1a141978ea126ce382474d824b05a64dd46038b99102a0cec414932e9c131a3c34686830d0a0ae417280b301c2059c61fd25b01ea063a188d2f3040a30ac9af8a850d0618e43168685033e059c97a8e9f03a2073c61f832f1d424d9c70483111d3530fe985830f1d3608fc74a43039856081474f84970d061a140cf81670a2a2a1419a81d1192a30f41818bf898572c0410d8bdfa5e618e4316802503de29941974b0d85a60e12580c68f0d1a1a0c342801900a201340b4875982d6067c0c7451597f61d640cf925b004a4bd43428c3f040a4bcc31c862d0a2a2dfc3b18b0126d20ca2580c68f0c7218b43458e1106ba2b8e1978c970546039c1c993888a2b067c92d8019004a4bd497986390c5a09c49af821b1c123a6c98580e706520cbc198831185720b92102ca85040608143ac819f24b64bd4012876317f608245bf42058a2a19145428249048a01ac3429375102e20643bd8311040a4e541988b89173220ce1b1837e86232a1412485150c8a4dd440b88190ef6091410192f300d606cc0cf831124b64bd4012876326be20cc104838517324d741c98ed89067080c0cf92f524b600943b1868500d62a14979831116022c34181833116411456542824504064bcc0358685092e06cc0cf925b25ea0094188851504121d8c5bf8b0d16fa0c0c1998b208ec71a3c34586850ec30a9c15282b704dd14563428bfb17f22e245ef833317320e141b187790f0220a43c18763107e0cfc30c86ac862318e4316832926160c4224bc06b092e4e5419a8bf8892f1d640359395066a0cc45428685192a30f4181c36325910816542820904920914101806b272a0cc4325875925e61a3c31c862d0d16) (ReplayFast.packedGroup 6 0x1a0c34280f102d603d471e930502da1b043c8935b1dda4cc436c88230dca1b240c98e7f25ea386422e808a8d931b040918eed0d061a14078816b01ea38f43c893310dae208437582ad0102016c057847909064e9a091c6c101e21a0c0918edd192e095443f86c9087e3c0434180f10d0a05ac3c8802701ea115c23c805b1dce3834724487f89164dd2364d30f2751048e36492f31d221b2476e8c970d061a14078816b01d61b043c892f31d42016c0918e631dbe01fc36280af08f24b7c2948f4c8d8b016c36241238d923b7464b86830d0a03c40b580f5004e1b043c88f071d42048c02d808110fe02bc23c848325ed21fe37588210dae019c02d8e491e8e00c4036806f0496102c7b3859b0809048e36486c11dba325c97987911e0e3a44341868501e205ac07a8ea107d63a5402d812310fe3b7c7208e0d80fe00c49bc487f9d42016c04080af0dd6208438980f1260a05b49b88e250e530df40de41238d061a14078816b01d64bcc1f58e9500b6048c04080af0dde204437f8e6f1e82047a091c05b1dbe398c7a6807f0996048a364c6c926ea1b2443f86c901e21a0c29486c10d921ca407887910d061a140b5801f0c0a0b0c013936900b6385475b8eb31d863834766807f0812393c2c980af1da21bac12593009c2b1b04364872925e603c43c886830d0a05ac00f86050586009c9b48e15047e38ac71984091c4e1b3c7314e338d9e3982713c1e900fe016c2c18e272636120c3968e690f9a30aa70ac6c11dee3bcc0408e15081138ae3678e529c2b3b6477e81e91c4d1386270926c8e531b249ba86c925e621fc360879126d2181416187291dee3b1c7318e11847e1b3a43fc0f10d0614a49d4479181e2034406993151c291ca61d4848101024da4341868501e205ac07592f300b602bc37586ed0dde208441188110dae1aec37f87290f2221fc728933b023d21fe341868501e205ac07a80eb00b607a400a803125f238da3c8c6830d0a03c40b580f51db238cc9988eb28d931b04078805b0d061a1406184790922123c06a93a925e605ac01280eb04de09543648f3b1cc2020497446c98d821a14061868301e205ac012826f04aa03d424893a9017a1e4411b85830d91095612a8e2b1db11e4634280c30d0603c4360816b004a09bc07a80eb25e612449d480d508f2016c9b4887f00fe02bc37588210dae1e4477b8ec7266239023c8c4790d824da424893a901aa030c96c46c18d823cb407887911c220ae47954e118d8238443c880f10d063cac29482b727521a0c34280f102d603ac979805b1dce3d8c771807f25be1c043fd86f1015e03440648e249e571a3c34686830d0a4eda73ace53272239d23c8c479018602f436080f100b61a0c34280d50f224e349d48f2b192e3a84979816b004a03ac07a82371ebe325c75093a901aa11e402d84930b363b9c03f80af0dd6208436b80d500b639247b38031083a01ba795c791271a4ea43608e1101aa11e406180f100b61a0c34292f302d60094075826f1e563d7e21f92a3269a398403f92e89e5711e402d887f00fe02bc37788110dfe3b8e02d811d1cdd21fe23c80c300b64eac04080af1ebe4d223c8c0c3017a1b0407886830d0a4bcc0b5802501ea09bc7508edd046e160c3c884891d221b2620980d508f2030c02d86c92756390403f803110fd1e463608edd017a1a0c34280f102d6009406182370b0609bc750841301aa11e402d93a91dce01fc05786eb0dde208440886d70f223cac1fb4edda5e64d92748c1991cdd389674892f51c491b06078868f0d1a1a0c34282bd01aa1b04982816b003e03d49d98e5d26b6016c23c848b0922123c7918f291e420ea49d846c1857a181436084912752123c23c80d5057a03c402d86830d0a3b7403f82b325e605ac0578e6101d61b12360c4912752122c23c80d5057a03c434186850d824eac7a6807f05664ed2360d3ad192e12449d48479017a035415e80f100b61a0c34292f302d6009407582370b064c34364879305661fec7718e530e021b029d6c4912752122c23c80d5057a03c43418685275a3b1c9d58f4d056a01fc9da53ad89224ea423c82bd01e21a0c342816b004a09bc9d682b3056a3aca9d6c0d527594ede982816b003e03d49d9d3b301894ed6979816b1cc63a5e0758e96a7670384073818ea763104c265806f07ea4ebe3c686d6a75b0af496c4edd81e21a0c34293171db94eae07886830d0a3b7c98bd31702d54ea60cc819d25e639a296cd2d90d93016c04086c926193bf677b84831df94e9e2948f28a5f308fc97c5353a6a60ac475b538fa71e070a9d2c50d1abd4e8e15892f88f37208c3cd53a1856e03129cfc05b015e1bac41086d700e20014702539d80b601bc00383f4a7371a0c22b5371805e117404586e510461e8c9b8539980ce0ae40625397883212aa717c2c71c5d389e02d85831c0a08fc1218e26a71b12342488f46a70302dc06182e8a6ef12449bac2c70c092dc62488b70a6e31a0c209938109554da615782b51d6d4d762488528a5934b2422b4f2d81263cb299fc02f01194cbe197812f064d4c6605b82eca61b11ec02d83a926194c4602d930d88260fda96cc5830c01385606980c91c293d4e7a980aea593008c06252ab89161812927c2c30c093d4e37786db00e13d067b184cb1cdd3cae003806e9e031a0c9554edb80b6))) (q (q (ReplayFast.packedGroup 6 0xb243034e0582da04626fbc021043537ce24783ab080537be36b9313044d37ae1d283f685431e04343429d85421a8414e4de7875610841f24ddf8f4212aa6ebd34b044d374e94a8566967b15d41f2483586f64e42418c6e7253e4d02417c3ab07c920b63438781070120a627f81e087630ec41d78640865b4b8c3544325864a18cc19646e581b61b92413c01d2511145603e85149047017c702482180a64a2235cc0610d7120660c98b3c902303549cb476380fa1d8a402c0e725090c0e0c983028ff7064c76d42238326088a3fac47d26211fbe03e933e80e3016c038406d80b601b2039c05b00e501be02d806e80eb016c03a45678c8e159a113c05f044d023603e808c84bf01fc12f43f780c20fda044c07d01111126040844887eb01841fa43fb80c20fea1fcc06107f108ae02f822a845f017c117422980be08a2116c05f0459047e02e811e8243017409044478102111a045c07d01150c263258308860f192c183430b8c960c2a261c6490985130632484c0897f192425f43058c960c12336c6450cd912f632484bc8ad3191c2b445638c8e158a2b2c6470ac91fae40c87ea8f7720643dd473390321cca3efc8190fbd1f6641488268e8320a43a0470990521c2235fc8110d7d1bde40886f68f33208473c478390421e623c0c7830f011dae3c1876a8ebf1e0c3af47498f061d2239bc7830e6d1c463c187108faf1f643eb47c78fb21f1a3dec7d90f791ece3ec87b28f3f1f643cf470f8fb21c3a3f6c8050fe91f9e40287ec8f3b20143ce47e1900a1f82365c8350d951f3e41a87ee8f9b20d43f347758eea1f3a3d4c7750f511e2e3ba878a8e471f3439147cb8ff61f2a38cc7fb0e311aee41186ba8f0f208c3c3472190461c82343c8310d0d20ae4178686904f209c343480f905a1a1a406c82b0d0d188640786209013203431046cb9012188200ac6cb00291b1e36380148d871b0c00a46bf8d7e005235dc6bb00291cb6068805b0e59372e02f93a29b8f192c9b04dc38a6a4a926e0c64d251515ee327857a846f019c11b467b8c9a19ea27bc68309ed100e03484028af3193c2bc45818c9e16022bec64f0af915fe327857e80f7018c03d467d8c9a19f2340c64d0d0119fe326867e869b1a141a6440580d21012203c069080d36e61d99292992f011c94040f181e237ca583c0f11bdd205e0788de68f2303c46e9477381e2371a3a6c0f11b851d160788df68e7317dc352472d902e01b2380c75b0deb20143a246f181a64cc2377c74d0e711bb62fd846c8dd715d41f146e58f2214b437588210e260b5c0e1440980d21022270c535034a149a1d0c7cd0ee50e661d08697073109662868b4e815f02bc31c862d25e60ca212ac07d019a09e401c8088823b00549bf872c815f096407880af028a37ac6ef8081033e4c140bc816d25ea4bcc0788dd71b8e4d1c6e08dc3055e01740cc8037023a022437288230dda1bd208ec0f104e209d49af8dd2815f03c40578ddf02963c9a057c0f1015e37ac0a58f48815f096476e8c9704aa1a24347839f015e052c71e84e103561bbc74381991df6035c1be811c8ddf120c747411d80ba02043418685023a05a40b69306823b0174075811d0e021fec37886ee89c311ec743930502da096464b82551c7a066402e808109c2035c1be930689c3096477d40af81024bcc0788dd72666371c6e5805d03320df42708dc301da02bc0d58df309064ba2057c0f125e6371c02e80810d064c140b681bd0e321fec37880af08f2120c2948df289c303c46e98dd71b721a3c341868b0d0a4d6407a8dc10546496c13a9367163206ac5928b070bda13846f946ef81021bba71ed2f31ccd0c0e076811c84b34bcc31c862d04b20ca41c9830284b33b7412c8f0901e2377c07282b91c65096697986390c5a09641944e37854a37ee07082ec84b33b7415c825901ca38ca12ccedd01e237ac12c8dfa9c670cc4176425981e2372c0ca80810572325c03386830d0a389471982590b06182411b80c1004a05aa6edc0f11bb506860d080c49c670ae42ca86009c5f07bc1104e2b83de087a713c0b3016e14a212cc0f11ba609646f38df7056611ec03083a908224c7a712c48f1c5d386616186089c2b018c023807a9c1b196c9724dbd891a16d23c8c0db08fe02ba37fc6f1015d1bd623d93388ddf11ec05780db1b791b2626b85448d8312cc93845158dea0232270c6a70676138212cc0f101b2372a091c2bd05d903c609186c10246024c09180f125e61a0c34282c906f209641bd935d0d061a14078816b01d64c140b692f30a2a1b249c8819b1d151b2672581971cd1145609185150d8303c434282c5061e0de43478689260a1b04362c1d107451b06091806b26164e5228ac1230c7218b436092f30f2214541c4832a8d83048c07886830c7218b434286c105520de41bd92f3260a05ac12c832b02da0094075838904de4d4c73a46c18246024c360847926a2048a360c1230d820b2404946c18d061a14078816b01d60094982816d25e6048c02d837904b209bc1bd8e7500fe02bc37586ef1042204438986ff037a0474725412381e21a0c342812302d6009c3608f2308ae122c79646c182463974341868501e205ac07586c10f2202043648ebd192e09547968e0d0d8a066c9bb8f288d8b016c36280ae9c1b11e42408e2f1e411b2604081231cba) (ReplayFast.packedGroup 6 0x52a627e86a4a94f509c9b554a59f8a08e47f354a3847e08ec8b954a18bf21602a4fc06900ce52762aa85b0a93701a40318ff3047645f2a4cc06900c63fcc11f91d4a92f005c0108220a73b1b743c9841327393d060ca8f40a92b0ab441146b98d7208a2a49c63b0c7e0802a48c4fd031d100e2478402a91f166c9fd548d857e0a2c174548b875a113aa44c09d014249ce1a99272a90f0eec3205485856208baa41c0dd00f5520607a816a8397072ca37547f901e1fb42f7547d8fda1f129e0c34f278151ee03380c4a8f320543ee85628f7f1efc0b954778d0a0d3c35254758caa199a94ec6b5253951ce1e494718a96158aa14c6170c3250a2a37c5010a81519e28494670c36185ca36c5ef28d74c0c354546981260b2430054678a124f1ca3254558aaa51529d4c54b275217baa32c50909c5518e2a785eea8c30d642fd809b0545517e1e983db005550f6325943ca8bb1f7c400545b8cbe5166359867ca8af203495a83049dbf3b7c03854558bba15e2a29c27920ad51461588798a7b74f6c297544f8d860c0aa26c1df02a1512e0ef83a2a8931884a23c7b3097951162818472a8870c1c3af881f257d51063f0875aa87f4ad46e353aba7561a1aa1ec1f51b8d50ee40a92d51b8d50e69b99434a86f152c2b254358baa199aa19c5b70af550c622185eea85f17342b2542d8886138aa15c4b1097d50a625f8307284f1d7c3da542584ae0d0c2f894238fda1d9aa10c803101d507e40787e10ac53d7e2408f5ea83b4c542f8541b992e0e8aa0cc2f32581505e28484e4a82b00bca09c06f0eae1fbaa08c1d10739503e369880ea6874d0c406540da72e12f2334c6450cd1502e15f81f7046d39ce73994098d7a4d02a03c2b927f5501602780a0955b2afc55683c7153d500e30a861b09a1500612b8825266a0cf29ffc1fd03fe19029fec07f05561bca9fdc1ef046d3b6e1d58edaa7f302042418798a7ef0ad40ce9320a7eb06a41a48162a7e7196435553f1834603129f7c0e7034a03129f6c48f080d493615b82e88ef70e043bc877b25aa4dcc9265355a6aa204a9f5c4b109c94fa62e4856924cf499c33353e78a96159a9f2c2d724f14f8e30686d310353c9e79383f49cb3396427253e1805e117404553df896249c29eec75701114f6e3eb882aa7b303fc0b553d78aea08829eac05500554f4e0f3827704b94f462ad93cf8cc61902377c2ab05be1bbc12e425f8556079c139825ea79b030c05b8237003601ea978c19325e20482958c34925614f2e2f893c986ba094c1a653c78f8e20f43e287ed0bde4f1630a86a885df038405042e785de02d417353c3a56a1dea9e0c36f05f20d329dfc5030136063a9ded3bd14f617345f853bd8baa172453b52d986ba4b629ddc5490ac94ee62c687cd8f9a1f6a9d9c4af27654ede28693b5a6c614bc3eb883ca7674d8c25f87af10714ec635986a4937b1fb42f94965810201fc4de85f30fda25949d6c649101d4eae3888174a753158c3ef87f287d3192c40743df87be00741f453a78ff21d2492453a3809e119c1d683e0a72f1ecc41553958a1214ba9c8c51309d54e36257937fa6da12f29bcc36306814dc603e807f263d4da641293678f9e17ca9b2c5d50df54d8640787ed0be94d7631d857b0af201541d783e08ecb1d9495a936aa6b707641ce53538ab200aa9a6c50909cd4d2640e92bea68f12c43e193438f5e12fa99fc653257d4cee1608378a67315642ab802aa66712f41de8476a6630d4435241d78cae4afc9c283808397075c0e580c4a63f0b5c13f531b821605d298ac7ed101d4c463888686a6132094179933506854c1e1798342a60b07c41345293810201fc94953018c8e203a301c4910c054be69b987f2a5ef4dec95f52f580fa06e40b952df8e6a4a9695287c2a5b306cc1ce52a5a6e64afa949c54b0be94a4625884e8a517017c3ca931d04b64c840058228a5131a84351846ca50b0eac20f8400901316343f388089d2b06f474a8088a4ff013c04f526d80a208827b3d32d0f1d3d7e1d484151e9b0fdc9d780709e9300dc02e80cb1e920c0c75886e29e9305bc0444f41855e0df41b44f3b8c9e088220dc03501a6092c20d80709e5714040c74f29806a103c1fb8f27a75e01ba791c4f909fe059400c809e9e43010c04f4f09834e03ec0b14f078bf611d2278c4f124a13c0605b80b50c09150e26b853d8a861a5429e4efd85760ba277dc0891d2a06fa77bc0e5009249fa779c19926813bb6067803b08be0232773c047086201ea08ec11d04513b8e01980708b47137c290459d8b3a168c3204295852a1a921dbc3b7076a190276fc44504510e5e1d883e087230e5c1c886a49dbb0aec073838d05c937be0f28def0ee13b6e21084029db311fc3cc41ad80ca06b40624ed18aea17aa1c7c38f0d493b36017841908be01bc763c75701153b0e15e82e8834301940d04ebd871a0bb2745c1b11d153ade1d283f49d6701541f04ea1837e022c74ad32d0e293a461d883e49d1f124471e432186420c6c3204e8b85924a42743c48d080d39fe37b86e69cf34d0c0df4e75891a1002737c2f3067939a60df8e678e2e4a7c1814e6388be022a730c029044139762c984089ca715d46f346d18da208ba361d29b0d8539463e384e285370a6c14c86a49c9f4cd44124e4b87561002724c4cb023d39063cc93089c7b)) (q (ReplayFast.packedGroup 6 0x541409d94faaa0b04ec29e550383ca08e411352d78cce4b5c183550181a608fc1568799267a1b5c001806c9f2701a47c9841321913e4e0318f92a97f01a4a5f84132419212e209884aa9ff106479754fb882601940318fb91f4e14b47e4c4cb12e9258603480632019212e0348063254240620c1c84b0826060a1adc1e91045060e1ad89610306212c7e480690816483420c922d29f253ea392c2b10e4953f611d8deea9cb0b2c11f94c49f931ad47e4841300d252ac8f54fc9882638fca72806904463f22a72c06900ca44527e4d2370a6e4552425c18312c20d6c0348063201a52fc03480632542530420580212032103423e900929f253947e4884b29f704ec2a2484b80ce018c7ee81e500ca3e9c02c86b50d6214dca558fb91fda064c06c82ad047253ec113934b264221245bb884aa9f70ab40c9805906fa089c42192faa6ab4d5437d54f98046005c27f83e0a97f018c7fb549586a2058a8d9c23929293f3e0338063055a0aac7e750078046005c32783e4830746cc1ad80630306050c7fc418386b625848d994bf0816018c2988533081a050c6ed8dd91fe2534c0c186a49f8f11f4031805929f23f9403f82b10f321b8c2f580bd0162018c01180170bee17e42b980a108a23f1c7bb900704ee117404654f98176008413485f90bd553de05d80b105d152fe8d9835b00d2018c0a18ff2a36725841ad84a500d246cc29a94bf02865354702c01708160344034806700ca007c209841d21fe48448cf8193167a45f43b886dd0e3238140df54d38046005c1f285f707c152fe0348143082644e2a4dc413229546ce03484130286483a4b0d4bf12c13e2e20584dc92c33e2c03191b312c210348044961894a19c44d4896100c646cc0328fa71f1601a41de92a10cda20549b684c1098e25d28d9c4131f1701a40318f8b297e4034865c419245942be20585ea9f1712941ad806900c600848578f8b1c7d42be205806900ce018c0a18ff3233e10749088b3d293622527c5d00d0e9a2e26a728b89231538fe034806723651d3620e923886b712947c5835b00d2018c7c7841d219a3e3403390ab08162cf45c490a286b73e2c03480631f1e107486690c901aa3e3471f90cb00ca425403390ab0e9a129420580b10046005c29a85310a6642640c98b3d29a60f9485186a50abe00cc0f2823b0ee21b6436e87210e3208540df81c304e205b41bd835b013a40c413b8347215d53d67c6840b29df008c00b83e09f17104ca774f87847e22525c4c23b112907b603180671f0a02ec05882b5055a3e2c5c48f8683d707b40f586caa9e7199c3658812a9df018ca778f96a9e3198c2da54ef817a02ec30254ed8aaa15eaa59d4b31fc153ae2f585e90aaa15faa74c0bb016217ac2fc82e8a9cf0ad436754e58aea49b22d9d2d5061516be2d9862f0b5d2cf601180171679060e00f801703060462a4bc575292d538e2ba8291043d53860178831011504460b78110a9bf187c30c84d0a9bb3ac49a0429588d20a52a6bc8410f31533e32986a8a5e30ad497854cd8bf6026c23b54bf881652ee33884dca94b0ea422352b78172007c0b2927302d539fe40a92d5060904460458e7f02212116031807d010221147ba84671fe92166423933c8ce3533442c94bb0cf219c495b840b017602c4034806700c6008c00b94a51fe6467ca6a83e5299e0bb4a4c54a5881602ec058806700c6008c00b8413081a3f4c7f883e5299e15d417694a4a56f19e444a8919017602c4034806305da0b647f3841323a9406ea6a8ff28ce3533426d8065299a52ec33c867100ce0cac178832506ba21644838939118a24b449992b70eba1dfc0328063060e406c1c054bd80d2018c7f984111ff53d3600980051e993ea6034806500c63ea42088fa4a8b301a40318fbd08223ed2a2bc20928ad4ade03280630f661f5c969852f2037040c0d9814c90b30ccc35994cd10b219f432f94bf20364adca5e806728b2469295bc4db127d2166a6688590206136c95b8939125a535c49954d9806a01bc1e787870db1535e0338065064a251c1ae93b2a56f53642ed88590206535c95b84a512c14ade25292b6a9af1064a6b54db895e4b4295bc975134612bc96892b7098153660118017299a216426d83e5020616dc03194d9127225844d083c912ea12bc26087b10f561f843db85632806104c7f854d989b6040c252892d0c9224cc9cb92d290b3533426d88590046005ca6c8f8d07ca176c252806912ea268c1f790b8a9b321640328063127224b40a6893303661f5242cd4cd29b2018c032814d03a2136c03494bf241e104c42c892ca9b302f405c80630a4e3fe2a6bc06900c610347f94f8d80d23e34209841921813e3603480631f1e10347c654d58826106490054d38046005c2b883e4a8b3161c90e523d8cc20ccca2c501b80d2018c80d923d083a403a80dc4130822406aa68c5f90d495336a5f94cca99f1784252888ca99b0cd490b54cb85da3faaa64c779298f0b641c24f29874a3ca2a62c06900ce018c7ec94c3a2ce09148cb5441a8820c12a60c063202d52fe05e80b90a4d52ee19a94ba90b3216408588c4a97b01a490754bb817602e40338065064a1984195945905f20de2a5cc37b295552de1bf94b58f0220faa59c2391fdd4efe1ac93bea96303b499e54af87de224aa56c50307c152ae05d80b105d9) (q (ReplayFast.packedGroup 6 0x7b4034806521b203b4033912d0de21b5c7588ef3228e1b64390803100ce01a4896823f0816008c00b802108321074a4d9159167a0f94892855f03ca08541388273256244c20f6c183099a00c4205806900ce019406881ed09321dd40c990eb21ea106420e84a50de208fc88791170db21b743908719038a0194034806721d6008c00b8b3d07ca438c2af81e505ae08523bac4cd03060344018840b00d2019c20c841d094a06fc38b86db00da3de43ba86f1235e2cf48da477580d2479459e91ec8ea701a40339499233d126677d840b030613340f68419083a12643a9806900c6205c0328023002e397c8879115222e19e4a5683948ea703b441a94aa893307b40c1810300ca018c0a784cd083210743ba84d910be218c43b84af0cae199c9bf881483db060c0b7816d099a03440348063102e102c058806700ca016400b8419083a07b472f90ff21d640fc8879115222e027c04e84690cf2119c1388395222643d47d1808108f61bc411f86d70dbe1e643a981b505bd07b600f816d0172060c2668419083a058c0b2816f03da01a40318817081602c40338017093238fc760919f20a646bc8da86791c22027c04e839508ce11ac8cb91b1010211ec734909906923de48b391ab055e2062734c06900ce018c40b8e111d8219e41ca8ed1053d12660c180b902da007c2668419083a05940b7806900c6205c205849920e241f48448e1b210e19e47088395044641a2708c023002e13ec1f044998172007c0b284cd00c6060c08180b100ca005c04f809d0bf612640a684fb00d2018c40b840b1c22401c1c74e1180d2018c40b94ff071d126624c80b1002e027c20c806908ce088c8f244999f46064c06880691c2212647344e11810238448f44fa380d2007c15682b5056247849fa91c09cd3064c07680d110d7016497441ed899a07b435186970a8221ac20584190d4201a40118017256e3e2c2798e6920f921ae351869703da150428285450d4213340c1840b0172008c00f8017010605bc435835302d613cc947841907c205bc068806900ca443c91580ed03261174a70486b89b2217c4318877095e195c26887bd269107b60f68efa8eeb129443541ed899a01a40338f8b0eea414c25281ed1f0e41a20f6c06700d2414c351869d0d42018c40b80bb016207b444a82e504760a3c8254efb8306040c73cc06500c605323bac18302de3e2c3ba84cd006212940c980d1017602c477d886b1cf209c41ab82e51bee3de23bac18300d2019487f903f094a1dd27c5c0b90162007c00b81871f451dd635080bb00d20194010816f10d60d4c1ac8267115e43bc13a82770d461a740348063102e37dc3ba91749ef3539403494c51e4708ec8ba4df7802e37da3bac0bb016207b417244cd80d2018c0c18ff3099a40347f48fb51f1614ac031806900ca3e940c980ed023e4a7c38b87050eea379440b80b90162007c00b80d9037e3ecc0b6816f1ef2027c04e81651e4617ec26f86a50a66403c23f851aa12b05bc84a50998162005c146809ca12b032c0454fe980d2018c0a4900c899b018c03484cd201939a694783e09bc702e400f817d068a058a266c06300d23e2c7f980b9003e05242668e6909f214040b244cd80c601a47f98f8b02923ed40328fa509b214cc80784cd1f161ad403180691bc602ec05894cb25ee1f6449289cd106e0df43554e698306018c0348f8b0a563ed406c8fb31bca205c05880170d4a39a40b6816f1ef2027c2fd809c9cd3060c031806901b201947d281931f1614ac02c8e689f67018c03480651f4a064c02c8e6900d2018c0b78f79017202c400f801702da3e8ea4a809c9f2f05bc7504111806e032c0884f8b80c601a47f9833500c601a47c5900c9f2b01a40318fb3081a3ed27c8c06900c63e44802841720213e462088f81881a402a7bbc40d1eed25862068fe883073e040c1806900c625847f98f8f881a3fc27c6c06500c610347d14961830625840a18f8c9f0b02e400f925a82434a6c0904e799cf201b27c0c4191f013e0e13c808c9f0301a40c18413240225840a190c09c0b15542bc41838816008c00b83e11c0a25840a181828dcb019c03180d91f590e56a74838fa95607b61ca838e8307060c37284851c0a018c20984111f2a3e3c0318f810aea3e0c25481ec9f0301f40408f6908ce3e420f6c06300ce3e140f281ed00ca3e040cd805926424d2c11780bd0176018c2c186071f2d3e3e37284131c0a10440318f9512c219e485746e59c0a25840c194fb094a01a40318f8f083a43342058149213253d40348065212a018c7c790bf0336035403390ab00b21164372903108ce431c9fc86d7167a1dc485146e580d2019484a80631f1e42fc0cd847f01aa016403e802f0dfe145438c86e5038652e485a50bf80ce01a485582ad056a42d485f8389295553ee702814312c14ade05c801f02d648b61a981649f271d7c1854e0583063814242840b0046005c1f084591f26018c4b0850500ce01942098411297a3e247e98fa1108a04f42658fb101b214b491685410ce60164978898316ee261a916c06300ca3f247d04e0592c2060c03490b9027a44e4296806300d23fcc70291389f27018c6ed840b200e008c00b8b898d3e1a541f084fb256d25860c1850500d20084a5f8f932a0a04eca7d89611c7e1d348aa84190a5a2e2491654fb8a0a) (ReplayFast.packedGroup 6 0x3eac7d7803d03ca08e4156811c840b102c2538023002e0e4423283e1030607b4046849907da534ca7c847309b2104423e8703200e03b40318205099614544148081202a14cc7c586a4905303640c9847d0ee303b4435451583da060c0768391094e11f4208846509b2081426783bd055a07b420883fb12d218349c687fe87f74f8c333420581b2064c2958059108e260c08f929f25e24cf438b82ad03862d4c3364015881611f407680bd0176018c02c8fb728b202041d48b3d1f5600f40f280150f2e0fec1028fbe88cb07b41c8840b094a25d426594ba88c711641f043ed894e102c011801707c2102c2538023017a4e6c803808d08c611941c784a708ce102c24c81ed00ce018c1f6807d1ee23dcc2088f7f167a3dbc11c884087db129c233846308b20e4424c808d029207b40c181030172018c00f83ed1f5e3db423e945901b614540cd8fbb09e64adc0c781648a2b00dc03180671f5a0ab402c851504f2525c7d543ed894e119c22c8499030603b40f680b900ce018c02c801f032620a47b88f7308fa036425282ad0ee20fb426581bf1efa05b427981649053064c0c18037019612947cb477b8d3a1a5c35080b1002e0d44a4447718326035c99e4753843615fa381c0bb01724cdc05744a783da126425380630e0625841568391011a05247ca80d71f2219e40c9818301da102c02c87531eee1dc420684a503860fb403f80011fca3f1c57194ea8ee307b423e806309321c0c0f68961072202340a48f9506fa1d4c7bb84a7055a035c0c98183017202c402c801f002e10342528fff0ee206fc0b6809d04e2058c9fa83391fca07a43bac25d0e7a4ff23b8c0591ccd1d4e0f68499094e018c3818961055a0e4404681491f2a035c0c9818301da016403e816f07da12940df43ed8e2e1c4c94f879907da047a381c499072202340a481ed0306102c0318f951f22064c33c94e929ee52aca75827106f60a447bb803702de14de0658e94894f019c031840d1fad0e460f684130721127e19a8982877f042c4ad43918306040c0328063029e02340f681830816018c206847d2012129c1df849f03320e44800449f81da018c02c92e900fa02047bd901308ce53ba1dfc0630176036c24f43918816018c0f6840d20120efca7c8de307210efe04681ed1096018c2069009030603b423e8331077e14dc05c80b103c21c0c25381b31bda019c7ee8b0708160164974819b094a19c448c89a902fe0e5446a88951fda08e43bd44a780ce018c7ee80bb055a127e93e8fec877f018c6f68b07094e127c06780db129e3dec7f683bf08d60e3a29bc063017202c419881e10e0637b40338fdd160e016415a81990a6e4ba4253849f01b6253c7f683bf071d1c0e03e817b1ef514de20594d28723534c0f6806308fa37b40338fdd160e060c076808d0d4a0e3c29b8fed202e0ab406d819b09962162046c1ed030601940318017004212647d080ed081a11f4a5e8ff10e06066c26587711fce023401b803d1eea538c7e2408d905211643ba80630932102c0c180651f4203b40f6847d081a3fc4381819b09961dc47f387530dfa4cb477d94bd00ce3f4c6ec8ddb017602c402c94d3167a3f140f286bb07523fd4231846707223dd40678c07011920a60318499081607b420694ef1fe11dd624c806303da10347f8840b108a1164a77477180c601947d080671fa60ab406d88588e073bec24c806303da1044a5f806700ca3fe429a84a50ce226a4192835d0e051d4e77d849900c607b420894bf030601947d080ed1de60e0c7fc8535094a19c44d48703a6aa26b2378c03701da064c4189094899b008c00b846907c1126620981ec8707066c72441ed80d2133424c94d5099a01a424c81ed083a48420f6c06909321334033919f002e008406a81ed0dae1dc49eb917c83db12640c1806500d243fc07681ed0e060e0c29a920f033653721c1c4cd093201a40c1806521fe0354033919f00b20e0c907819b08fe1dd48ea8753055a1bc4a6b86d68eeb12640f68775017602c475e477580ca019c1924383893207b403285b700ce141433884a513521dd41c1881986ba0c921c1c06923aa06cc8fd838d12320e0c9c2866c8eeb13340348499094a019c7c3919e8e0701a4906849983da01a424c877523d61dd438184cd00d2034c40c8e3f047e0ab4a4b8def23152066034874c8eeb05240f64703899a01a40f6814921951bae16b83848dd3106420e922e89330e4ca5543bf817202c4281882883db13340c1806900ce07b489c912d093244cc1df94f7052e1ba41489125047602c400b809f00d23a0c0318817071e223c280849b11291ba6a7b829700d23a0c0318817071e11a437543bf80d2019486c80ed00ce44b4018840b00b2008c00b904500fa032437487030dce0224045827108b237dc892877103ca1b6435d83bf07c2452a381c069208a0324033912d0062102c36d806d0ee2090c8929159167a1bae20c914a8dd301a482280c900ca43640768067225a00c405d80b90162007c0b6816306721bac8a38199056a3bcc367870304760e84892836906f60b9413882850dd244c2375c01f0172058c19c80bb016201a41c493f52262301c374c06700d244b40f482b1019201f420580590046005c12e873b0e7a1b6c35f86e900da1dc43f78243224a11641df91590dd6452a24cc183099a))))) (q (q (q (ReplayFast.packedGroup 6 0x192c46e5147804a009c13780c308ad436605f80c121b10b0616081a906f144ce2f98abd28721fca898c3d71e41444e0119112a25b193435886a4a24b195c6b95117838e0312889c0bd08ad443e2588503201a1f0c3d79332a1eb153c32a94f2a1df192ca0c50eb8f661f8a741ce830c22184c2fa947d09d13a0e412936125763a0a871d26f252107fe0ff81f10af54366137802908ad414e5df90531789433632992a52019432e1eb9454a18f069c07d8164a1834afc7bfc81525aa4db47bf50bf8c3e12fa85ad427097d42be92592bd25a539fe73f866ca157172430650a39b6e42246cb5053a0a62f2284dd3730cd942662e48182a02f176c2aa9016a12b144c6b34f959f2a12fa702c5db1c094226937900ca0fb19e47d850698cb21aa2829d4671781412e2a588a6a08b3bec30682390b1940fe1bb8328a02f197c2d55015a56a0c2a691c5090a1a348a809d24b1a51403e2d98814a01b12c4a32486b897a1034268474d8e9a21aa803c4b125224af425e50018a2635927ffc01d04413fd632693b083f74c1c0fd8dc69fdb0fbc2c54fe986c630e27f2c1f10afd3f7e286836303724ed27edc10b25a53f5e1e492a89fab12946734fcf817600aa7e3c4d50a753efe02a847687b30f6423b4fb78be63ed63f6883b0d553ece1ee82190afd3ebe08584af14613eb63228649178d3eae1ee84769f53080c1854fa78b923e727d2c5870e3d3e8e2df871e9f3f0cc41924f9d8fb2205437d48c5802a23127cdc2b705d93e660a8842d02993e5e97c85f29f2b509c185492d802a24b27c8c6471ef93e362e594729f1706e40b84f87894a2eaa7c1d09b0a5a43427bfc4bf0c3e0c1a7bec54b26c13dee324810b27553de632992f69eef195c97b4f739d0a14b47ab438f9f0a0e3a7b8c645262112662dc8498807b16ec01e438781960e1a7b7c0d527393db602f93f69ed700e47c14e63819e398a7a6c4b327213b360678ecc8ec700bc3b1482980aa20a2223c47b088d14560d585149e4700dc84a4f218a06533277dc5b927750c0e02e83028fdf03243f741678d061a140b4802702ce030422b81a9015d3b46021948289e306ac2784ebd857e49aa741c61b09d1399e03f93069c931234062494389220b0c0624891891a4a120b9c17311091e760ba810b12cd05ce724879d1122192c34f869300fa12844d389430a8a06cc0ec88730d0e1c440b9479d9c922244325808100fa3a0c733880f0f3a11841e589669d073a0c724864b116a3a5693193709d07392449149439c92224424e84d7128539a645a8e678bf226ca72fc1d928dd24f62ed867d061e16b2497c4d5127a0f2c4974e498c963842448c64b010201fc44885f726d2255271fd26304fd2246448864b1366384698a8def810201fc2f948919c2237bc2fd89552526152c3f987df114e2242708c07f00fa083c14087491bef192c3434def916a4a4c2a587f30fbe229c44048db85f20c9a453c20d285d221644288d70c8e020403f936911b522166f785f9114e0b544424def91b622146f788a7010201f403f827f26ce1cfa6f7c5f911ae236c94985cd0fe2378e3ff860c9b8b16f410593ba99b7009400c8220980f034c35c4b898c7e0caa35ec6bd00dd2d860239344967b122c70c46b99e9a1ae24fdc1e9290927b6028811893cb0f2c9f349d38cba195c32d8db490b3172c42c46c18a261b024e8c5cb0b82174c6d549758f861f1c3ef883d0aca1854356496188261ba24a7c6630aaa16aa3a6c74d2541223e07282ec90d740643a6c4130e99217e42c8cdd0baa2a9a42cc5d70ba62ba2425c3cb07922a72423c5b90b961724670484599ba16fc66d4601805e180241ad45d0c1920c606e8f2090530a142ba821f83e2087a3bdc64107621dc62ae802a8e3f194c5b086a8888f0e9c22d84468e07164c20146e583ee4aba300c0c927ba01b22ffd4c3047e3c8a292c041082e15841e74515891213cc29244cd899a14544f2820d13d91456104820b13f513364e889dd041e274a253c5ff0186180224cc54927724eea232c2b9046d07b6027809c807b19542a494790ccd005601e801503da104c03280631f4d00f60f6841300790236281818e807b018c00a80651b8a00f404681ed08223ea425286791352060e9bd866c807b005424c808d03da11940c18fa9081653e4803852b00ca018c3b98023002e05247cc83e507c2534c59e855f08b23e6c01e838f1f3d00f6031806500ce3e740f282ad0472129c031806500ce3e7411c81e5007a036405880170dc61c4c38f9095042a3dac13882d7013a05b40e244a7a62652bc114446588263e321f6c17b013d0e5625684bc87231aa492b92be870f00dc7cb420583ca46ca08ec727044d0056046840b0046005c253900707da1c0c5c483ed094e0054041840b0046005c1f094d308e500560f68183011a0e4424c84a707da104423e87030816401c0a4806700c600543728fdb1ee23f842528081099a19e408e83951fa10476031806702923eb40c980ed003e047408f933d253e0abc7e787171faa06fc0b693f4823b102c266806300ce05247d69007017a02ec05c84cb1fbe04741578fd50a4e14cca6986a50ef60e1c1bc411d83261dc200ac18303da02341c88499094e0fb4381840b200e0524076806300b21194a7c94d3040a3edca2c801501020ea459e838f07de) (ReplayFast.packedGroup 6 0x16dc3064a1f904a4aec9a644e38966144c9e384e2941707cc10d49f1a02e21fc2d849df8cc20be41a9949890d7196c35545678bde185435543098ace287c43583090c9627c4085880d0f5e4be2184ca1f0ace21ac32589df1416083c40687af256a4dc4512810b061128965278a4d0b924f6a505c64b148a042c40687af2455277e50f856710d6289451f820f146e192c40687af13be282c0858cfe93bf192c40693a50fbe20ac38784f52662319ca398547114e277a633c10b1f1528de325843f146e2d260858f92946f28dc5274a3f9b5e2914647810b03721f546b74a258c962dac51f8d9d02164ac2435c64b169235545128d47041e21ac9b88fa71aa521ae325868718ce0b5c4354cf1841e28c673f86688acf057c21f8a1f1a9a28c42b390890c9651943258d8b101a209410783c90fbe4aec77d900d1b224f746658cb58bbe0cd456cc4db1b81159e50f843f211210fc56c85671b312b663258d8b104a083c95d9297201a173456c4a318c96057c21f90131a69287e8878a31077a192c21f8cb51a2233c4325926b143d34465b58a3f254a344265ad10f14620ef41eb9353196a192c40687af077a4ccc7d784c2a74b4a847be8a4ea6a7192c69f926b147d443e51883ad219a057c6a6864f0bee49cc23383d7077a192c21f8cb526a61acc851910f276a3662887d10f1f3a174c665535387ae10fc9d29353211342245bf53a5894a312a9a9c467077a192c16b9353020647b29a9c353011a06cc32593158fb21de41c24cb5894a32d26a6c64b1a9943360af84549a9b34fc21f815f21c6361267fd2d318e931660dc949b02ed28c686693a5146233c46a68c5926e2394262cc64b10561c3c40687af143e042c9698cff0942316267fc1b902ee2d5c0438cfe9ca3128468e4d4d9efa128468f4cf1894233c2518ce51089611349d290cd299628c46db84fb0bee38142048fd508ee1784524c6cd086d28c68668e51274a13ec2fb94cb1a9a192c342880d0f5e28c41a78ff5149a042c98a4a31a74a433472884fb29963534325882b0e1e209492a880d0f5e17dc9988e0514924b4c5188c75037205dc04184769493042c52494c320d14cc6526810b266135362fb864b1aaa354c70288251a9a49549a99068a74b43343258d3f147e042c40687af097e12bc6b34e51a19a39442298455004e03040b24e518bee394421f94cb0c9653348518e05274a5192a66cd551aa638149d254cb8c963de46aa92a1149d404e41292bb202553162db857ca19b057c72894cb219a114c24592a30c9610fca62864b104a4954a6690a3202e4e92a66cd53202e52ea866ce5106a6193c34285f70a0643343525499869a1b94a4c50cd887e53343598d531b2e43346db54cd8c9610fc35b8e05298a4e96325882524aa4aeca5d900d1b224e9483454bb9a6a52ec6a654cb9ca2192c21f8f79298b3554a32cd9909625192728c64b087e39446c2477b8d0a00ac17f877a943f128450f50bfa7820dbc85f54c38a1a28c2a5fc279061539467288d668acf192ca32880d0c3612cc3ef8d6f16ae083c2b354bd875a1152a5dc50920d152e63dd87c29ca312cc6d3882b0a263942a32c82b0f8e492ca328d7ca95f195c90054ad80960272a55c35d16a5526e3259310a32f14248cb5499866a236a52fc20f041a297aa4bc6630aba1902a4ac20f041a299aa44c4b31aed521e28985091ad15216372834ca8ff18ec318947ea907083c52e547f846616d2a3cc6451ef151d61048ade9cff186473f4b478e1e2d1a1bac2f906ea0d32981d46326064fcaa39c64d0d0a0be433086409fcb3f94134545d8662236aa2cc64b0fb12d4e5a98666a88f492c695543990561f1c9258d2ca4cf499ca38542f896634aaa0cd463260641a23f1d471288e1f8aa06c4af1ac12956107820d14a94b6e28192daa7fb19243ec53f783120a9294ad29528e142263248b6321122daa6c5c6491b1642246ce4a378c9228fc8448a369fcb15647f253dd8c923de46cb53db8ca619a2866c649219a428a9ddc3cb26654ee61e484bca4e71a1493953b589624cca6b1c5131ac54ec610791c0a73b037c04e53918c46189c2d5538584a64f02958c80d256a4ac29b8c2f927820dbc33083330dca0c9a9aac20d14d142d625790b4a6a71434694486b8f021d243af838510d60a0a9a4c5810af60f749a9486b82de0c2a3dec7bd0f66196c43553458a1a4caa435c4af0a1a21aa99bc2f90cc60caa999c64928194cc6324880d0f5e4c569698d7aa5f34b4c5ab50bf8dca236a184d0bf06114bc69e486aa9efb194c90049e587961924415880d1efa1e7c3ef846104ee279295ec3b9290d3e4e7c98686a56f203c3f69462a563083c18552af89160312952c08710561e7c23052a182164302947c1b9105949f61068af48b7716eca3a50c1a8524302935c10b03eb20ac0fa83070f66187c260525789ba468a807c10b2852403a917c20d277548ae9698d6ea403192c97b47d58a1a1f528f6d397098547a634282f927a1479628693daa3c30ecc243845086ef0be41bb834ca383152c8dad2950ac946ce2a5947ea3631a14998500fa01e4afa8d7c65b0a264caa8d5c02708ad465e2868d5aa3170d547fa51758fe61f7ca3851678c8a191c5f849c7802a2512483c015120d250600a894092fb25f428689c6a2b353ac2c0514b8c8a)) (q (ReplayFast.packedGroup 6 0x1394256947295271cd468194c31a5925f618481571eee25f4132cf770cbe1554327868505f251cc132815b16562a4c349867d13be12ec18783b70b612cae2aa94730cbe42549ae4b15861e0d32132c5550bee3eac2bc83d504c925f6325897d0fb220ac41b87c7274a2c5468f94e11b312c56a0b84a11a1525f62fb8fab162a0f5c2bc949b12fa19c258ac7d910561ffc41b87c7274a2c54a0b8fd4962b36446408ccb16c617044d24a59a4be2d32184c15f06112636338850d12e10c267bb898d0bb617842db815706a60be43258a5910561f1c1848b15094a2cda58ad417094a2caa184c64b0fb21ffc18489a5094a313a184c8250f9e20ac3e387d90ffe4b9ca0b8ad70612531252cc64b0fb21ffc92f8b1514b20b64306525f8fb21ffc92f89a518d5497e41287cf0fb21ffc9738c65134b0b5c306498d82be3ddc2f085db02ae192c3ec8837274a20ac3e38fd5282e129466548af87b615f2184c2d30c19055e7bb937102be056c3258f7706a61a140ab882b104a1f1c3e78309115e263417c8661134a34149738d830bb64f3c24e8cc9152642563498c89866a19f2549ce0507a612ea4d2c4b124be13942898cf8931b3454a618d88915f34bc675925f09663492184c64b10561f1c69f8d851b4e12c484a41578c963ddc18487d90d0e20ac3ff87490f8e055c0af8fab0a0632344d68b6f1b120b5ca4d94e52521055e17c85f71f56140c4d2864b104a1f3c41587c70d0e1d243ec87ff149e2634948843f02ae22bc33a89192936535c16a8a92915f22bca4d857916d70ef49da46758a060d4c97382d729ae15544d1949a82af140c2fb85e10ce619d4239818102f63b440ab49a58a06057c7d5864b1b0a2dac4d28c890962526c16b87d90d0e20ac3ff87490f8e13a4a72c43f29af17dc30685b708e615ec041820305050c263258b4518c20c2416b940f29ad26360af8fab131a526c5ae8c7b05ae293ca72815f0bee056ca39857907aa12eaa72c5db0ce60b9c25391f4a9af140c2fb860d08da0f5c65785d71579532e5dc84a117d5511e05b85269eef057c0ff4cf5878a4aa20ffccf51f5a07fc7bb8be0a583206c3f3858c9eef3ddc5e541ff99ea511c5e381ff17722fac7d684b117f24b04938544799ea3eb4a2394cb03fe33d47d694d7177749bc5dd54d7976240345e454cb9ef22feaa23cf7717994f2e5f48bb51b2b20ac41287c70f9e28fa67ac1ff19ea36548518d0ca5ef082456d50a38942361a6cacd950c9620ac41287cf0f8e428ca658a3f1a25428e9da8da51a3a116c8514d958c9620ac3e38d411aa633cc221944699eb33d49e5864b1b2a185c97b54c5a5ce31fa684d2e71a113656325880d26e64ad499983bd1efa480430c86551b2a1554a6250cb83e2432a9e5cf7d1a7133d60ff8cf529ae4f2aa62c66d298a0c12a71c5550af9535ea6b94e18962192c41587c7282e1cd492f8d7ca9af192c41587c7282e50e639a8d02a797192c41587c7287212c492f8f7d1a294b9e973854f279550e67be8da6a12b42542724cf599ea535c32594e1088650e43258a1ea9c3192c41587c70e6a34a267ad4d70c9633d4412925529bb194c28486a8a9af192c675882b104a1f1c3e78a3f1a7d531610194c49777505c9488bbb08862feaa69cbb1177e414e5e2844320a553362569332a997505c9488d21088636daa61c4b124bd52ee00d802907c14f3e3278555279d52be343875f060a186497b54178962505aa4dc5590aae4522a4cc3d50afd51962528b9ea8bb15e42c0855904353eae28185f7012e3eaaa0cc2d519594f7616a827ca74b52ec6aa52a585a60dfa889c8c5002a24cca5789449f5f12bc999477ba2be14b492042658ef6452400f84bb04c91dee01284bb1f5d1d4e17f834c84cb193c7d7877b2532019c03480bb0c0a16d20ffc5f70ea609941eb83dd07aa4f043728d470cc6444c2f481fea2274a948a447538d6e293a132c5f70ea6293c35b85030bee11dc04b826527813f96889846c84cb3f9405d826522911d4e014801d0aae1d4a9a9c8d522914cc625084a517394c0e2a785f0a5f312945d152c18a0e2f52958d2b117c6141c5eb52b18a1a14245e544e38886138a952c0bb04d149ae2e985d514d9060e3228182a293056c0154301a29214b491242ff85fe0c04015522b8ab20802899c64b2581443e2839270a19b2dac64482d706fd432e15b8268a113209495d925ea0270eb4228500d8886287a7d7c64f0d0a0bfc2ac86409f53110ca334fa78a1a3e2e32d86a89cff153c9e593f29b3b176c3404d8b8a1a31b26a6d4b70d55351e1b7945c9a6b08241824a3f888628fa688c44326d2203c41282530fda49541a6835d0acd32b69f186fa991f040c7d44a378b6216b44f8c48f08010c260af83090c9610fc9518a37191e32b440787ed28c6354432f89f0995b192c21f8a1f254610fc33089f11a66348ca0c4c8f861228dc325843f191e50e469c4c8f861228dc325843f143e34dc6478555094a32b42ee8cff219a00a400e83ad043615f267fc5f72195323e69985bf1f39293e32785f724e528de325843f149e28dc6a192a30cc2323c69e89f18aaa176c4f84c8f887e4c0c633c35d13bd293e697843f19d6291640788250fda4aec51fc5ef0c36497a51bcd431a820d4c32786850bee140c35286b70ca64f041299132944b) (q (ReplayFast.packedGroup 6 0x19147bc8bf2a1d74f241bf47718ab61dc2866c2d719ee1aa284cc4b3212b20ac3e384e49f174d5c2694daf8c3e13926b7c5cd15b5321e1058ac493cb345412cc9e504b2055c6d88d9f1a92057c96f8d8c93cb0be4643825913ca36946d4864706a61f6441288370f9e39fc6d193c10cc61b946a34c8784b227945b68beb041e36946b786471916057c6c38c87104a140c95d8dae93cb35bc4f28f8b05f209645be8b8106a6057c5b294170f8a1f1c3f6883d1cfe2de41b783310cc634227c5c9e51ade0964323815f1f16414c9378d96a0a74f041298d66a01b1f3c7d74f8b8c8e2ff410786870e9207449e0836f0662094c1cc82cb04f9279612c864702be27945b28d9116b1279617c82590c8e35bc41292bb02be27946db94171b2d27961a982591ade057c4f28647104a1f6441b92bb0d0e1d24a0b8be119063e2c129834d06ba4d8c6b04f8b841e49224f2c647104a4aec5fe8c991b36083c4f28d210a0636be88792909b4f2b6c6bec5cd1a7135be12c8d410c8e057c69b8d911a5535ae1298fae9acf152c323941c9abf1f3c2f84d398c8e1f6441291c10ffe1f3c30682731f5d34668ba8fae8eeb0aac3ba4d158c8e4262688c6f504a609f2643cda51b0e2db44f28d1298cf509c260486b896634e42724259a6e209640ab886b16d2321c5f2864b15be0b4c633927890d74dc412c886b02be369c6c28d670cb6144c4ef835d0d5a20fc3c090cc8f970d745b7451b8dfe1f2c28d4d0985f2521446d4cfb8c8e443c8d9486ba6e221aa5b7c65b0966144c72c86ac90d7057c12c835316de0be44ef835d19f6191c412925510d646bc6888cf899f7191c6c48d6b1a2a12cc8444b6f84b2057c4ef835d0a06191c67d8d0916de46bc5a88c5d8c8e4f925b7c647104a4aec5b78d6b18ba12cc2744d0997b22d74435820f05ae33da67dcc8d18f646bc6374cf78a9620dc3ee87410fe24f9c1418f8b0bdd31765f6820f221d21ae6ac886b1b112ede04b808c96b7083c5ad4259a6e209625bfc20d29052d6e9aa8b0496834f142f8425982be055c12c8b4116fe31748cb8b5b176e192c7d48bee976f1f64806883720a635ba5adccfb176e196c5ad4c5d9a3236bc6b98bf30966141c325927096ff357c6c74b5b8c9642524f2c44313c92d0612c8c5d24b2191c67b8b4116fe34245ad4cf78c8e209495d943919ee1cd46be4cf78c8e209495d8443249627946964c5d82be096462e86470fb220dc25090eb0a1a33da62ecc5d16cd4b7e324926ea4b3191c92c525f85b2497a937c8252576505a92fc5cd0c19443e21f82d70c8e1a1c3a482830106203c3f093e71b330ef42374c5d9b322f8a5e7c7d90ef21baa12cc25902ae057c62e910f02ae465c9378bcf0c96497a937c65b0e6a1f1c41e86a8a21f055c6afd1971ab62f6c32d864b065931766b98d8f0e6a1f1c415864b17e509660af910f18ba191c6af825924bf4b8c8754d5f8c8e357c92cc5090fb2209441b92bb09ca185c3544d5f8c8e140c3ec883721d6191c40786f50fc20b5c28692b11abe083c14193e723663e2e04183bd087e11ba62ec6471b163e2c41292bb0e6a505c62e4f8ba5c63e2a887c64702be443c5ad8d9116cd443e32388252576443c5f1873517ad443e3238d990e6a35f49d88661066a16dc2e5868109b6331a6ccc6471b324ec433083350b6e172c34084db199d43ae63386aea12b319c9954f8b9f1631b2829cc6726c53f9632d832c84b3142412c4fd58c8e1f626c5c5091b153ed67da8faf8a9617c27bbc65b26893656a2094368efb1df41bf4d91a4de1cd269cd4b909a534ce948947d0bdd347e1e493b49a1f110c1e590069a170f2c7d74d098966443a681c5070a5d33be1db84089777191c8e04569a1d615a20abc15f02ad2ec692c92be8efb1b4c3be493d8cae4b7a33ac55512791486248852083ff0b64588415782ae07fc5ec867502ae2ec40ff815709422eca5b1c2d705aa2a420ffc67502ae2d8c5dd8fab19de07fa4c6c60d0ffe26343fe4cef8bee0f5c2f085790ab2155c9a94bbb96c6055c5e0864927952d8e33a815716c62ec61eb8fab0bee07fc2f0857929364ac43384b6382ae534c3248bba9657122422946758cea07fa52cc2d50c1926363f892551cfd19d69b886750b6e055c4c68b9517822bfc50fc64911a92636a3284a50c922be45c688d5a81e269233ac157247a26347d58b2b07aa287c5f68be9172a2f0457f88d517b2192417f88250fb21a1c95d87cf0ffe1d24948843f0ce9287e0ab9465131a2cac1de8157276a4be24c6c98d02ae2ed44c68157176226340ab8bb30c92055c5dd498d82ae26345f48bc117b219246ca498da5f2414c24d8bab0886192450f849b175d0c26286906882af3ddc9b8815684cb0b6452e415782be0c24132815692fb0f14999415792fa055c325898d14b12a4ea2f857894b320943e7882b0f8e1f6441b835305f2296454984a11a1d2a4e2508d0894b32a4c50f8509282e110c8348cee931b3eac2fb897d0612055c7bb898d07ae51724c6c35316560ef47d585f70c96263452c8d391336526c6814a5985f24ed452c4b2b9f56140c2fb8fe5293615e252ccd511972170452c498d86a617dc17c8fab0c962cac41287cf16c6340c4c6949a9a0715e4a3983bd2999332e19a868096c74b9c6994b2b8a1220ac33887c72936) (ReplayFast.packedGroup 6 0x94c14f493980d2019c0328663290618f419745af817a02ec30285ae92330b2c1cd45af9232005449c8fb3135216bc4d185c30ce2005449c806900ca26b44d085e122423f2491f49ad935a005449c85af1346196482293f306ba019c0328333064941162a48837107220ec3ee87eb0da641122d7c06900ce177c2d74fb392323ecc4d189ad0caa50d4409925500ce01949f9835d1f3d47be2ea94189f6701a403389ad29e2194c00a893900ce01a42d785dd13421754031854724d232b412282391fc5246648c82d91f6626b403380690b5e005449c85df135216dc6564fb3923202c405d82ed134647bc4d48655286a206c3698fb2a3df0b6403480650ce247bc7e490f89f670b642e1860c8933196424c4e0d8136383272fc6b51cbd3dae2fd8fb2819b03347b5547d8bf251f28b3c64b22cd29963428a64a5d31984358833529993d1e3418f4701264a8c057467580ba4ba2238c65f0ce911be238869f08dd3dbe0c9811e9e4f106401a806e8ff73dbc209929b0ff600440018f26a97f1f644068779256a52fc1c251ed8c9247b2a6bc2e305c20312a69c10b26d5533626c867ea98b014c1f053ef8b7e19a2893c2bd27dd43960dc852ea14b0a9c15282e104dd413689390a5209a3d2487254b986c63532a51c1250655526e1b18b82a6174c2c05754858c7a18bc1944537806e065429b45a58b4a1902795c35703b23caaa41c6630b6151f62ac82170af536ee0608453015d34e66dd8b5293a7274c69c546584ae09f2a29c2f328b94e9610493a4a38b094c73751bd8d2e063a8b6d1bd28a645b28b7c4af197541ae8b791c520d609dc8bb516fa2de09cc13c905ea2df413413a916ea8bb0d8c19f42e5816202ec1724c3f987e1a92a20c2b704cd50ee02a8578a26b14b489a4e638076398aa1cc1a902d54d3e7c2818f14ca03d49a78053015e50be1d6802aa84311542ab83ad0afd047e076811ea5bf4b7c5814a6580520094341816b14ca0304a06d39b015d4f9ea438d610a1a361a7d6c64b1f594f2e19393c5826e0cba9d8c2c5046d4e9e1b18380a74b4a949e18dc6a6af11342365225a2ba48941be91f0a1334264a068d36a6ab18c451b53538cc649643205345806201ba0fdc20903f53e2e7c58fc529464592126c20904994c261048dc6a5f331a41b18c1ea5cf02d40598378a5bf2e2c12b8bf8a4df104420e8ff2a4b30bec92c4d5180ce02ec6a85175824a053a87ac64521e93e2e8ba8f8aa4b30bf401551ff858e08da5d8c6531761470635486af0cb230ec1b18c92a27f194c1c8510380be54027e3d1a51ff2476c8818223227d348e6918fc6a35f468c8c0823b1fed32162838c84a2eb091411c8fd2a27b26b44cd8507130d44967fd91dd047e469a88bc09b2889443e31f8326a19b192c9845095a3fe47641be913c867b0d8c19e4fe785b229d27e3cd250a2634ba7c5d19529463f9a7bccc830a12322a783c5012259396607b80f90c81073e0e791168347068c1bc4d2d9a5a46541218fe69c1b140c7834da7866a0c9a47ac8f50a1a23ba6ccd43b0df535561b193f29aa3019405c8379064916ce2d987fe9a7319546bc4d2d8482092c7e94c9f894a128464f4d2985b2508268fcb9b05b229ea68ec1d30a85345632b89329a1709e43004cfb8a9617ba67bc50528dd056668a815898bb195c5a94b678cc616b24bac3cb22e9056617c8159224a25d25a7c15713bf1ad40ec835306de4dba4bac97502be342c84c864713be343c68e49df9a42279468049758c8e34ac6ab815f13ca34da0acc15902be191c4ba8d7b1b6e27946cb497592ea055c35a81d90a02277c5a7909916ae34ac6a886c919892d5e32389e4969f057c6d38b649687196c7c586a893bf055c35a81d90a0235fc6ab84af1aa21b2467449758c8e25d46bd8db713ca057c6cb497592ea055c28089df02be2d3c84c8c8716b22d0c63b4b4f82ae14041a98c8316ca358416b865b17c2083c67b86ab06ba0d3412993a71f5d2d0e67d93330ac234e24efc1570a0234ac5a58c690cb6057c69b8513219a082c56149759afe355c2578b811932191c0ab850102be366c41587c709d2443c1078bfc8fc7197c62e4159a6e22d3c0ac86610c8e055c28087e3168625d43238d1f13ca330a4bac1570a022d0c25886b109aa3f1c33d850513be16dc272835d16de25d45ab820f17a52d0e25886b10c8e20949da92bb079213948e08ce68fc734a44f28d5482b32d3c3308b43096235442a584df02ae14040ac87e316ce34cc6438c471652443c69c856127692d9e2588d511a5a2cda3f1c6b10a0213547e38b670cf614a40bd85b7091236643f14d2d8962354435886471a5a3f1c28290949aa30f242e587e29a5b12c43238c4f10561f1c274910f041e2eba62ec6b109aa177c33d4b4398ba197c6968c8716863de46934d2d969a3de46a84c5d82ae1ac42808c5d190e2d0c69c85b70b9619ec26a8caa990f196c28984b31cb21aa262ec647169a31ac696882b09661f1c2748c87221d2d3e9b88b4e96cf1ac426a8544969f277c1ae815f235e191c62e8b671c1a2d3a8e0c5051f8d46be6408b191afa2a428bac3c9194d34766a993bb1a39342e6b08d0b1a1944961a981570a021a142fe912ca13312c4a174f798b7234e24f2c513213109661de843882af09644f281571ef248047be91249ef3)))) (q (q (ReplayFast.packedGroup 6 0x4c0038727265a1c8406682150a9a0f0ca0f499b8bee16024c9c631221d25b606480708acf25b43f685ef0ace1844971496d9076203c30786aa928b25b44a28ae90b722bb24c3cae914f6083c53349718412082c5f8496d8baa17242df8ae692b7011c50549458b9a170c6d548f9806623e249ec03300dd1d4638c875083e707cc9364267a7fe099a48cc48909e6522a481c4df02c923e6122806c91eb0ea424083f691df00bc03748e1863e0c541cc46ef83ce09cc37748d183264e3c9a048bf808e088410d88bb8bf215e243dca1b142e142450a48718d621512431c5550bb615ea428c0e52711212624383b30811208e94583f7001a004c411481da7e60b64a5b4819857a4c6493d450f8a1e1aa23e8c6931c091ee6119821a8f57198433e474b8c8e19a430a91b48da3122422746c38d560d7448c46bd839a0dcc1cc467b866207441cc467181b611fc3a546518a961f843f689a10ac9188602a942e8b5f20dc35445898d62135433d458580ca03ec0154525855a301a24fc19f02c50fce02d8f52877f166c76d438f88b61492189c30d062e33ba111c48107520fd20f5d4430ef106ee85a936a81e7034c03840b981722cbc079413b8a1a44fa083c0d1060600c435e40f3817223347be8986817302e41118982817304ec2d7806700ca02e4081814301e619c44e6832506ba0e3a079c13b0b5e07ac4d640b9827602f405c8527021a16bc1df801501e619c426d8fb281e70524034806700ca018c02c914b139a26b442488dd12d2041c1898331032624940dd892512d212bc32d8849113e0fcc9b18837107220fc9b687bb0f020dfc16680f309a211f433a43f3924a019c1ae8363278a0be447f4313895e2d0a083cfbb213a44bc8ab90dd0062041c18943bf8b5e0194031814d0366088c4d689cd00ce019429787d124aa20649b14223827616bc33881eb89b63f2209dc13b03d60194031815283d704ec05e80b90a4e16bc034806700ca088c1f986450ca64cfc4099255077e14349b19237236e446c86882b5098e3e940768199268207ac36843bf87e6088c09d88cd227e25c44ad933f103e1e040328063029e06cc86083bf10c6074448993a70f550fce111813b017a02e4293849f0b5e01a4033806500c601642868671298248dc8db911b21a23d54424803101da053c0d989690627131c32d850d0a5e1f4c3e8936d24aa07ac9549363074a1b0c7794223821a02ec058806900ca261c11189cd0ce24b1449382ed11460b6487b84cb23d5088e00a8947130e01a40319253102a4db4310896c827704ec4c381030b5e0194031896d25a61ecc9b6881d0fa6088c0aa81b310e214ba111c98724a60cd44e6413b820602f405c85270b5e019c032801f002e008408c816d06261434a608671236e446c90b813b002a457406883f3056a088ca7e91f1231e086c13882910ec642421f9c50d26520e3e9d989688627007c00b81190b5e040c466895b062643044d6833500ca018c0bc8154862719c48608982821b22ec1c7887b0ce2452c328810d12d212bc26887d90f71043645d887b0ce20e3c2c28851017a02e4293810d0cc626fc1f9806700ca43b445f89cd11ba21242d7806312d20c4c1ae836506ce0c940a48143225e42b40dd81070ce90c4e9db93b3235a06cc08183130299043645d887b0ce20e3c4e688dd229616bc4b484af1092194402c8663137e0fc42c486a9168620dc41e936d10161f5c96980f305ea14bc086944e917f19c44e685af128a25a245dc38f10f619c44c1487b8cc20e3c4d685ae90e301a4032920d09964402428c5af124a19c4489850d124d1886a1a92a8871f18841c747ab90c6057c47746218ca248021c7c38f0b5e5064466438f8b5e161432880bd01724afc40992550c42198c293838f124241a4493438f8ca24afc40f878100ce019403187ab10a20e3c1c0837f03660b2c7e38313235a400c111910a871f194495f881d0fae439443d881527264b54033806506ba0c94451838f127a266a1c7c62302be13f44818dc72612080c10688bb260e26e41ac85f904a60e3c14f48518ca24afc40e87d721ca198c409925526520d8c49e8851117e41a443848bf82be23e2428d06913251eae32892bf103a1f5c87288e110a24ca41b188bf02be24f446846218cc6261c7d1897a8b0b23d44d492690ca2198c1988f9f06ba0dbc9948645130e25b44e08903095e539417987ab0f6618843db881d2806161433348f9a0d223e2a21d39322793e7e03380651f3d03ce07980ed097d44f6179833e91eb26a493494e9130e53bc47a82f30ca20194031944302060efc89e8862a9df019c032836f1f3d53a65979268a9cb0194031896d25a6040c085814d03a221eaa70c4af09a126a62d788cd017a02e429388e10a1a26a40348331241d26a62d788cd11c2143405e80b90a4e49a4a70806700ca43b44668331135153867d2866311b1506628688e0928b12bc0348063283220dc41e936d0f7a12f44a29435877a10d2a0cc6510d5149a62d78661139a26b44c189690ca249a4354513d83a244f2934c06500c620dc41e936d0fae4b4c2978103036644f6198814c92e316bc89e850d0a1225c27e4c0151f6724cc2868946935b27342868982935301a4033919f099646924d1c06700ca18f4317832a912b0bcc36545af8b5e22524d0cfaf0406) (ReplayFast.packedGroup 6 0x3d02207c40b081e1c0c81890370b363a1a3b7c26f2a221b7438c94f327891cb6a7f902901a609bca889435205a0df43b7902b062a0c5c186901f29ca1cb4a04476fa9fe034c137833905f23d043b783a10db630aca728323203d500e8158011862a0c3c18b830d203e004481653f9855a1b6c9a5952aa73f08fc069939ea67b0eaca0152fba042169681a8149205513860cb93f884df009ca86903104de11e42428481267a40da137d44301f6407c81a826f206e16940c9902109c240ea2d2c0fb203e1694075867504de40dc01380812066122497d533da0664bee2798456a21f01fc97d89fa89c312442704e978912443a137d03b1d2e40a407d901f0336543481884cb0b4a03ac15e9443267a009c012807f0102409c13790329d2f034c013802520763a5c03f8081204e40cc161826f891609bc0b084569d2f03ec80f85a50336543474b90309d1f3a3c81b40ff81fe0404a5b5533816e1002a98c349204d5436a86848d206e03ec80f84790336510c07585a5090e40cc0408674aa5f0efc81c552daa3a01c2a95c23f2a5254760028226aa1b03fc08080271c0237fc204859d207554060759340a9f340cc2c18848a9eb54441208243205253d47b454b78b4216a432045a58b4a40eaa3fc4132a391696a3f82a9004a16941379027056654322d2c2a9003e51fc0138019004a38046ff82ff020208dc2cf85a4a92f40c49429034a8ff409415890270552009413782b1204e0ad41a4902ca827066c0cb901f296e40827e8c0291fa240eaa03c19b033a5402712c2fb28fe525a396c19301d6000ca79872c8023066402e9443280e53e436b86db0f1a3ac49a0801120763894818847d0fea53bc2c19412a9f3510c7008dff1e4e40bc1d8806f0816104c20e90312072166c20254078332001c00180332682408c38294070f2e160c3fa94f8825f40b40cc901f032a04bc8105529847e03ca7e1cfc30705549e12d89faaa4b109c6dc55238f5212aaa21c0d501b2510aa90c06f000e0fdaa8fc40d1d6d1c0e242870320615476a0c8f688e07120c81d903307661c0aa8dd3ff04dd034e06b80d32887510c81048f981a623e2a8cc59b046d545e20e80d508fe0fcaa8ac5952075544e26583f8aa230db481d550f81aa0fcaa86d4352059542e0cc94ee9c6738cc81553d783de4f5aa84c31d0c820ec4a83c0fd09750e3e1d3838eaa0b0df43cc87130de60e8418a8f41203e0ce433a93c501d653caa7fc19329fd5406a7d901ea9f353e481854ffa03e0654a7dc31f205953e62d3903aa9ef1114038412182421e4aa7ac06301ca0312a79c16d02c553c60ca82af0f3153be03f82b3264153a6113844500e94f561d893d4a9cb019c7008dff11f201b4811802d03de00d401583b1205d382670481c28b47168c22354c1a89e40a406d8245006601c436b878d2076124424590372066088c265901f296f04c481a54b381c63da4a278245006601caa45c401016e01eaa3ac60b2051513e20994439ed2051c81a5435861e40aa1adc07f06b5506681a814b2055505627992a2a73f160c1568edf273e11f4818941520753b7e000800b1dbd50562c9860b2071504ea059026a81b40ac09b90348ecb1d9489e540388421c0a952d2a5278634d27f4cfe919214f1606881bca76f31a4506810b17354ece281846c9bd337847f08de8a753193c717538f81da19d29c4c05507cd4d260649414a2c7012c08c4fe1809e193c7f0512580a604627f0c3ad1fc13f4624784089f9b502ca0382a49f3f013c7cf4fc380220fd211ec23d230a469c11d8ffa847b3f0c121823d1f893f0e8b282491fa534b669691249f8308f41218fcc938303fc0b142479382091c8b18fc11382091c8b18fc294d729ac52a8a94848f27041238249047a3f427e0c2411f8132263308c88a6530cd41924f8188263e02993c0e5258b012403d52b989b2147a946c01b251700a41f2527b86c649e293ac605129d05de043810b02ed49b6085913282e320ac38781708ddf036c3775269a5a619249cb51b38c8e46ca6afc5fb24e91ba6a3282571abe1cfa20ac5b7082a1ba291bc5b72479458e121824b0492458a90bc4b309c947c60dc9314a36f0324017845d282546d62fb9348a35b17dc2bc4c078ba2301a8c7c47708e60ef421f93a88ea70d448c782630ea5463e0b0802aa2d30d2c320515d85ee04141835157879651c2897d12f1be9446e88d8bc6a13b104c20c909d1e8544be2098f42a24f04c4194511b87962ee2887c4f32519442e9cc85ac8457079411d822a9cc329d45f2820b15fd2da602a8e6107c9297e52f947516d1440630e8304a1db193c32685eaa1bb193c023822103e2087434e86991da2325c15150ad81b60b7a84ecf3500aa3e7a848c1e520070ab41144fed832e0e1a3c2c78d0f093f8623383e69f971524a0f4fc981aa3c9a7ddca41021635027d9c049105d3e7e327882e93b7042c4ed41dd8d361a440ee85449eab198c197434385e6095c1a14f538d564c9ca1b465185961942779ce59005533be32083190b69301e1068a3095cf17e42bd4a158922449a505c5c11fd927064e094b31f9527064e0823f047645e24e0d169048a46624dcc2f5060d26b612382391fc126a602d80d305561bfa4d0c0290042006c1a987528a9b50341d680ae87874aa425792b8819b12449a8401384f2)) (q (ReplayFast.packedGroup 6 0x36a2008c9d1002120d62e688351b890eee1dd84549053192c93c4823904646ec8c8823b2039208e7e08fe3049245aa340c4db0cc21a02404c12705f240fa3bec3cb0ac51dbe2aa85dd115d1db6028804702a51cb63be860c8e471b947aa4703a45a0d32374c067058e4aba069c0d320da413c13990628d9f1a4c350839a8d732b7c5588abd079648d2310cd5d0a1a360a2f6c34f07391696318863f065113b635a835726b5139e22193c709cd03360668092825f019c09744c3891a06c220dc10b294e130a201c27b0e020c121f9c5f90afd0efe08a93be873f12bc1e584bc836306c4293438b8bf6055a1adc5fb222d0cee31e862f064d0a1e2a786e884df11fc0ce879884530b249f841f786ae0e7a069c0d3238e09dc8bc40d384f209d48b840ad8d2a46f2038c0d91db100464238844801f000c002c0e105124932001c005000617b48124003a056169400182b5205a0ab481483890562409c137951105ce0a1c1a493f5292205aa002d02900060abc81682ad286a4092001c00308fa40c4056940d203e004406380b7016a50647b48005204a11ec81d903307661b3ca7a8e5d2071001623e903108fe40dc81d85a7077d000e0019025286a003a001c00f281a407ca0c8f691bfa034c1bd80030dba07dc38c902103264eac9e240038006004406394191ed201b40388001000907de1c5902a81a7000c0078011016a5444069800500e21b5c98983791b9654c2038c011281a407c0c99021033640dc06394191ed23c9c03a902f289e40c44489034800b01c48148003281a407c00880c7016e50647b4805b0f324c8452991030dae4d2c00280750452102c1f78583080e40c2069d40d203e004406394191ed2029c36740718006503480f8011018e50647b480e72042064c3674003a81a407c00880c7016e02d4a0c8f6900b608fca7a823b205240e481180e72042064c06987990dae01c4001867481a7503480f801101ce40840c980d280e3004406380b728323da4793806f205e104ca4b400fa05a003c812833b06b640bc137807f204e07dc0409033002202c4310902300120004a06901f016e50642f6902901d240d403886d71d624a148188383206e097e29a8e9680e350647b482450022031c05b80712966097a1adc33b00120004a06901f0332004406394191ed21064a04806e8677503480f81990022031c05a94191ed2016c3cc93210dae4c742f6833b205240bc204841b048a40e4811948f27f640c42c1840e8677503480f819928323da402d8011018e1e6436b80b7016209bc7008dff0bda40a4074902b061a0c5c097902300660914a5983f304bf40c420e952e825f07bc9ea400fa81a407c81681990022031c05b94191ed2016ca7394fd048608fc81190392052034c3cc93210cea1b5c9a58003001e3c9c037822f205e104c2c18edb2061034e008940d203e031ca0c8f6900fe0024813934110524a6c81786dd1e4d004612f9031067600442469413206d004612f903100d204bc008902528323da411f951101a61b5c9898dcb09da409a069c25f206250647b4812f0022409411f80d3081201d4817840b1c950cee19d825f206204bc0089025055a50647b4823f01a60d6c817803508320fcc76f808129f10d6e1ad90270676097c8188069025e004481282ad28323da4069805b2a220eac2019321010240cc24384ed818a0b0c81d440384be40c4276840104be1c0c818435b8676097c818812f0022409415694191ed208fc069805b00fe0d6c99085830db6102481783ab09da100c81d44eda8323da40978011204a102c9fc4409806a1064039433ba06a0cec23f90368677097c8188891205e50647b480ad04be40c40978011204a11ec20c9033273e212212fc3eb025e004481282ad28323da411f80d32a220cec209847d20761ae42c1825f204e0b0c0628065203e1024420805b26420fcc9a5951c88130664816819b1d1d0596276816484bf004481281e928323da4209812f00224094156823f01a653a2008d4191ed2097c15f9027058a40b400892fa84bf04bc165825f28ea40e212fd515081240c40979511046e097ca3d44098b361022097d029025e01a4a88872320760af406247238eda40a2097c72d0eda54449cc902520621c8c81d812f249e409a097c47d28323da4a21805b20560e24816812f29de4d2c4fd476d818638ca396c12320751c8e2c184a720751b7e11d81e5006601cc10ac2150e461b7a381c48f207517b6a0c94031ed108ae115803329ed07e60fc8236899310a42cd93cd080d103e23e840d1bd50cee8189025081e408c19d903a881f0ab4030944308f202dc81d848b092240cc81b808128fe504c41186f30f32161c12d86d7207240d4a968ee71ed10cee15682cb091640cc248903728fe0204a21847928323da401994c107e6065c810425fa076122c8198491206e51fc1d4808103c60184a2184791bfa08940f781f72046409c1558273280e1bcc99087750c161cf498e825f07ea0fdc2f684c9098a132c404901f067653ea204cfd12a310efe2468409005247fc81d4011a0560efc0089028877f0acc03f94ff01a2019c02d826f2a220b2c396824b048a40ac81c90232a0a07bc23c87030eda01bc207902f00aa0efa3b6c47900ce09bc0168035205e0efea1783bf20661204818470386fa1b5c3b7876d0672) (q (ReplayFast.packedGroup 6 0x93e2958f79248505460f78f5b046e030c05f93b108ca01e477385b7008e4ea403182210bc215b40a8812d062a0c8c18e88e110fe14a42a1909519164f6c64641519eb6011c0f790d70442178411b82a923fe4ec423280791dce16dc101822500d6436c0d981510662086c13890f721be442406b819505be070c127871b0e621cdc1d092d5103e3d041b58dc70df6347a86fc37d2219436e7ad81ef23fe441c0a290dea1af07bc7ad8237055247fc9d8940b08ca132409c8129027e43fc86b90db21f60df487950db88fa018488680d9032a070c389879900fe43c27adc047062d21fe341887e9c5f14b486d487f8c8212e625c84b700551ba60cf81ef0b3f011c1108555117d0f9e1fe80ff00550c5e0f78f1e833f07bc21783e7033e47fc232842d1eb5067e374842f085a07bc02380631c5e0f5ca2f819f1062045406f887f062d067e2178e2f00c607bc03c86e9008e108c7c383d324b2086c2cf93a9239e05140cf51cf808e07bc031842f08463e1c717859f2752473a50eca21165e28728e7d3550d1a40dc0b34f8783de253c1104f5b8c1647d2374c1ef008e018c110812528bd06f67c381bc833f067c1eb80df0cc6253c9aa83290dd24c2c9704e6d94ce0b5c54c4317a75207bc11081510ade15dc1eb911728be0c5c08086410d0652f4057487f861e3e621f3c04703de08841e9887f03de47fc2cf83e71eb6011c9d4806328be39b418f80fd015e4d4a736d1ff0b3e39b49aa487f9eb6011c0f780630442517c092912087cf21fc1d681ef008e0f9c11b80c304420f5c2284f5b885a108c0f7804700c63d6c232940b276247fc110945f01d648fc8e793410332489a8e7c47d253e01748f991cf244e036ca854f5b87ce167c2168047275207bc03182211eb64d561e9945f02024d4a1f3c6630846011c4a793550b5638ac2fd855b07cd4d6e1388b60a6ab4d547175357808e0882717c0471c5d4d564a7842328a9033606680aea69f27b4892857ea68711a493f4f67809a088216fc37d05bd2d263258b489bbf3d9c77644e188f603642708dde8a4b104c29252fb97da144c5e64d639ac63682977c5090a0e331a957c45b0bdd3bce03180451de52d6e4b88a86960b2d6c53e820b041a2c12956c18f09fa50e2951d491034d0aae03f82ab2641416e03f807d20b5496e0d5848924b6009c9cd41ed88e607b42364f278b9a3c9a94ac64725293de67bc8c9881c7038c70a52638caa171433352538bba53b291ac55507e507ae0f58380a45b0b241bc51c785b227828e0c23728160ae414e4751802e007c0318750952751f454951bd8b4a0b145c44e5380aa394a3a8c11902a50b7e0ca80d705be1d440e151bba94e50aa8c8c61928b9463657a82d9193145c60dc93a69fa318f47e8516b85e636561068d94a253042c87751178c7a0bf45494a0f941e4cfc9db463f856a0acc8c946338c6618ac31c863f2a35440e9f38d9aa1cf1294682c49d1a09408632c9020a14f1214a894f8188223e024d6c245135926a603f89a8a07318ec81c50378d0a40da0acc55f02b1429624094a480e710740394be98c4e2fa2340c3350d0141b623e951e91df0324477496d805e25b20eec4d703b91af619886bc93a719944e941a7834e4bba316c62d0c6a129c2d8848f0d064a8c9a880aea0c7533c8e0504f8c92512281fc355214940ee32594aea07312dc9aa50378d1e4d3a81ac4fb26ad274e32989d2811f023c1ec4cc99976333c2868cc897f736e423943ed8c8a192c5f040df81be0fb21f1c237055219d20c2c04f075a119c1f14073806609240394165835603d40c28164971318c45c44be98c5e18f431a884697a713fc2fb83d708d92eae168860c8e432f4c5fd865b0e422fa42868baaa067055c818c5fb24e53e1e38b929f06052fe62af85e297eb4ab49294bef8bbe516a5d5cbfb175644fc5fc4bc58f2e103a5d5d03117562f4c5f7883710724db43dd8bc497df2fec3908be9061232d45fa4bc589b62f1425792a909a20ef41f584331f0e2fba818c721094a2fa2529c35714a540bea05834ca05b1554a4e93770b553e1e3908be90bc23e1a815c23304012fbe7ea8bee90e3074c2808870a0530ccc2765027a08a41a2438c4d910e1409632d8363106652d435650238d6a14042a24ad9a18e0ca2390cbc50c9220349b98bfb25d21c845fc4a798bf646c2393c64f29a11c869b28a7885ef177c56c42558bb648f2109c4fb0bee11341ea8474802708e40f2805f04f200e403e872700264cb439086bb04aa084c17b8105226540862a7858c941f31ac0858a0ea03f021c9318282906b0b5441a501d8c8e19246584fe380a60f927e8c32906560b140fc4fc18ae217927b4c64926853c9e1068edb8c96203c34387e10ebe3b6a76fc20f0fba4b5476dd1010ac93b661068a5a9d2f0cec2d64e8f835e149a72ec36326c538ce8539129209e439c8c6845d0de1328620b8ca09c0310b41ef4dff802a271c5bb89468ff711f43fd4dfd832606fa6d7c3d713352ace9c987c11b5e0cfa553c16302d206ac27b484b90962a9c5594deb810609d48b64dcb876e1002650c45f0ac23282556c025005252ec8da83e4954f2ab442583c5154d212e4258aac9b8b013c7484d8388ee13ec22b846e98571ad4a3b4a53866250424e8c257260522be025809e908f0edc2024845a7ce) (ReplayFast.packedGroup 6 0x40c26989c7118a430449641d780ca019c192835d036610d426989c7002a075c49944e183a61d42269c06700ca2e244d194731aa113262a492c0886b10d4493443980d2019427044358172244c48384d70992249432992bf102a4db405e80bb00d201942698439086a160c30384e1a476132c88f44358a2e146432984348873241c03480630b6e10e41de92a9121910d60348065086a44742659238886b248495f881b0da6241c421806900ce018c2ee891d111642ac16d8435077a4fa410282451fb9134e264913f1249132648380bd017601a403380650fc6135449086070cb2244c91d911f2372132c2c392450bc22474813888a8633351c78442678c820d2c133431792c23e0480842bf894a1284605419b8ab207bc2bd416988ba1fba0b1c08d0a061a8423b40eb94be3982049c8310d9a13fc376407780ee16a405580eb0992538c7688233046a024c072885105d201ec91e8355003201141808169026a051c20080c103360dbc956816284f34ac497d8bd883370d541ce83290d260be481f41698992169c922409380ee02ac07584c929c6024c0a38dc106024862049c5a702d2024c11980770b4216a405580eb0992538c0cd81411de637041808f16833705a4768807701d61324055831f03360afc8ee9077217644148a082791e910afe6dc8e3283370c7c2d394e3060232246dc86930d2e02b423782a70dca41e40cd91732142448c8708deb1e91066e2668ca1226e05bc85b41699da201dc2d480ab099205a420080b7018201ec022819b191237043498697015a04d415383291a1227020cdc0ab01d613242d3807729c60c049104169815603ac26494e300ee051c6e083010b4e4882069c74928c901de0a58133028a04fc198833500ee3b4405580eb0992538c4288301053a034c7688db908021234719853d0ef6297c57f407782d218a403b86e50d461a5c35091b1270501de1988169291601dc76880ab03361a7c18b86e483370cd4198830f1da2052c0998145027e02ac07584c903360afc37243018602172442f430190b2217c2e68aa8857f1a4c768831883374e0c31b86290d4a52342d3818f29c613c429f82bf03361b941388a7908fe05cc9de8301209a1ae4106885e86030c047178f83226a066407682af01b619d20cdc6e504e2066a15fd48d22ce49043ec8815277a43449128a0e82d336e40b4830f015e0c34a5b4169a9160c3c03b80191da2051409f80630d3a18ac34d818f057e134c1a6816889a73b4419886e50d3a1a6418cc0ab062f214415342bf8d3618ac34e8317057e36e427b81ab1c910c5e1a68db9154d0b7e1399048849f0f941f085f729d903ae024842300f60eac21195328157011c0f780eb00f602d405b93fb01561324725859e833744748af90931e92434a055c0eb008e01ec05580b726e9038e18e887f2a1102ae05580e3027e050490640e3815603ac76880e3210e052c83840e3815603ac071915b01560b7c02380eb1da201ec05a93fb1f0e4f5c867824f0de102ae02380eb00f602d49fd8f8727ae0b7c02380eb00f602d49fd858301c63b44055819b081e1e4c94d8317027e050483a431780060c0c823419b815603ac768907f029641ba055c1ef01d6011c071807b018e02d49fd858301560b7c23e80631f0e164433193a900fa0c5c26981410296138484b80ed0cea06640cd9145229e0c6443f8e2689c311f40c9867501da42da269c47d229a064c33a80ed218604fc9024317881e134c3c7855f265a38ac1388eec85bf011c075807b016a4fec0f78f8705be0c5c2c18ed10442157c2ba90432222134e22f803b081a0e942078785079d0c5e18a813524350b7e9ad82df222a052c87f42df81d6325c0718ed1063e04a418a8135212a4324843922322aa05bc29b40ab81d6325c0718ed101562d8413882df22320c7c09a9223055e47aa16fd08b2476456c7a48141219d02ae5b080ab008e03ac03d80b527f607bc7c3858301c60b7c18b91610282088484f857501da454c2699340862f03ac768804700f607bc13880b527f6160c18b813f0282486a18bc2210aea0c5c7a483032106134e5e28704862f000c8628ddf081d0b7e0758c9705be43e418a91de85bf0abc16f81350296441a16fd11f063e48a2090c19b09960484853424fa462117c84540eb82a203ac09f824f008e07bc18b91ff2435067e381816a82a303ac09f81510236067c0f786e927620b7a1f1c52d09c1093e0a080eb82a2046c0cf81ef049e08dc9d880b501d63b9c0a582de86270d441a640eb83de093c8ff940b008e08dc11080c3017e4ec423281510236067c9d4806309a60b7c0a288bf0c6a4ce418980eb23ea48a48e8923b22c2066403f80d706fa0f8c46884850a56149c92144d383de093c2328151099247fc9d8940b23ea48a486a91d1247611f406d819901da01fc1f1436b8dfa1e1c1e74323956a173468b424f83de011c78f86e882a3067c0a8824f03de011c031812504424ce445f424f82a2093c0f791ff2762067c16f814b223d0b7ea4288be849f1ba40a8cf5b02a201e477381ef23fe447a0a8c15103de3d6c11b80c3017e47fc9d8846500f23b9c2db80472752018c096831506460c74470812504424ce42f0887f0a52425412789d30cce204c92a87b706d60b7c25784b318bd0dae63c94dd18d90b7e2698d8b1909)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af246cc357292123465bf8a72919b02cca23472385f20dbc9e090c70e4505460a8843691934e3441b48c58cc64f2c21d8b0707fa198c19795070b3922fe69194ce9167026423b48ab875627c2451c1ab0a4d227e14f8f67054517662368dc508e5173e2ec85ce9137006404a92ac8b9f173c575489980aa10da44bcb2f17ad220e2e488828bdb0dbc2f648938cc60aec15e8e9685fb0bf4a51488d9b8e4f0c419488b89ae206a443c23329050e462868390910717545978ac890ff0d74129831290ef0db4916484386e60312420c4b118ce4daa418ccc90a12144c65e41f78d6a07640fb48238d6a512a40dc1d9204509b69ff826c9027431c197480b8c8e507a3dfc7bf09d11fbe80687da8f6f02d494147859dfa0e723bdc77b08ba116c837477ba406117c839477194da083c52b475389c20caa0e0c35903811d4671b829e81c7285c5fa8a12802b0054071471b802a250a381c01510fd0f9e00a83e68973005425c46fd802a2a4a378c015222d1ba600a8aac8d9b00543b846b9802a4f52114c0150451194600a87528c7b00549a94609802a4ce22d0c01529ad167e00a8a148adf00548a441cf802a073a29ec015285d138600a925885ff005417f44d3802a46d221ec01528bd10e600a93a0886b005474540c5802a0312015c01500550fd65d28f2715490f360dc94c686ff06cc29e436194f205621afccbf0cae48045d342e5821606ea0e5c0150182072a12cc37f04a60b2ca3042078bf6462a0ebc20f1db5034e0699436838b0d749f241c18bf6026c152410d8da6194430640d381a61f92077ccb712ea337205ec2d714ad02e62fb928680b3039c7cd402384662d9a00ac01500b20ccc02c8023017102ee2a78a0a81630e941e640a58d6a077c1ce40698d6a0d5c775405980b2444a033d1230a5a460a032c2391b9d018e7d8852d1ff1016605c859f0662005201ec1c5014a0702011c4d909c1008698986d72a51007e23e83f4802f19842c4401583ae01a40318335002a016400f8207002e227c44b88990bc6096401e40178042005c0eb801f0442016419a80bb0162019c03182ed0bc6091a00fc065003e02ec02c80bd002a043426b860700462264451889308723e8a011c01f002a043426b802280cb00540eb801f021a135c19a889f0047016421a80bb01620b6417685a0803f075c19a843500ca018c077801f00461d7496a87b30ef2531c0d98983040e053c4b4810325a5081e2698014804703bc00f8015040e134c011420780b2075c19a89bf086a019c03282f1065e0d7440e89cc804710d40eb8335003e2374077914b00ca018c1838103029e06cc15094c6803f03bc00a801f0b6e016421a806700ca018c01188d905b21ae41038815103e1e04a63837f03660d74197863d25aa0c1c17281030856053a172c3051a6a080c1f988b2840f199c32b897a81df01640eb833501dd007e02c81d7066a007c077c89f1132008e32a93ee803f019c03280ef040e0cbc1ae80230406007a011c43503ae0cd48a5806700c6091c1659278803f005403180170042086c00f856f09a610f200fc5f901de081c0eb83350c9e3e143208579077a25a446e8023003e260c25d82e50f6a1d7c6e3830b11fe042c0af887685cb4aa44b4420783ae0cd446e8969002e0084178863d05ca260c101821b060a17e43ae85790f660ef495440ef80ce0194077835d065e0bc431e820705ca080c182875f103e498c1af42e580ce018c1238ae705c90d7e02c80bb0162019c031897b0cae4afc40a92d5060a0bb41018246840f019c03280ef06ba0cbc178805911b2232446685c5095e43d439040ef886a016407788d924c6207c3c0837f05b210d2077c43505b210d41bf877925aa10d405d80b100ce018c2ea82ed1fde466435c823b0609016600a866300b21774a4f405983ae016419a843501de26d444b85d505b22d4c32b897881df10d407782d901de075c02c8335086a081c46e820d06fe1de4108c7dd25aa4404453420780ce018c05d80b105da008400b822101de091c2db843501de01646038c5d119903be0eb8335113e01642e48b771145016600a81d7066a452c21a806700ca01641ae8f5512720bc417c85b70bba1824420889f1106221c44b889306be0d8432b8a310cce0fec96b82070422205416e889b0fe233ec2a59267074e11ec40580ef17bd182621a82d906ba24e42db81d7066a182446e85d1119918261ae81d7002a24e42ee85b7066a18244e18c071361182630687ff0fba412c4da89790ba3195c1fd401583ae0cd400a8435138e223446285d10c1216dc16c8d1507f5182600a820d1276082445585f9040610d4033806500c626b457394ed0c7a18bc49f832f0b8a1954a5545d183ae231419a89c7002a223400b80210d9a174449f85c524c6195440a881b25aa1f9c1828dc70c3a0bc447386090436162c2c68015128e24fc4e380bd00ca3e946ff835d062624cc70c84cb2241182605e80bb00ce018c30488228ba30054331949f127625042e88bba8d9b16dc21a81d7118a0cd44e38015111a17a416c86630d720c143af881f1a2a199a35cc06700ca0bc430c8d388ceb0d6404d85fb054d18de1ac85f91e0d16a6052806e8b4302f405d860723e9075e05c81d70b3f135c2704537832e06fa270c06500c613840aa44d389ae02e20ebc1d71cf2) (ReplayFast.packedGroup 6 0x27445794d398c7618d47e84d238afe10bc2bd433b81fe0cea47fc8ff110502be05783891bb5345672c934e99f710042da4cd985f640aa664d421015d220e441816a90470cc44114667821650a47bf866699731774a714ca18d460a9a646c42b09b91d46a0582310ea12c56a058b14921b1ad44864c8589ea0d6a5facbf51cd9319e2e6943685170a2c0fb45ff8bfe3f6411c8fea97eb0b645fa47ef8fde50da62fc5cd16e531762e18da29817173455a42ef958617346a4404d809a0bba5fac2d516452f5e54385cd18712f161e58fca974f2d640438d0096cf367c52381b919210f1e16a83fa850f0b5414340ef878e03ba5b0c6471ba52d4e7f48db0969b110c7414183802a060a583c5490b191f366728ca708863332377c6ef0c19162e0438e3e8acb15242c587cd0ac92bde34194a88c0f02d405b8606878f0f1c6a483c50792345a1e3c3c7079233ca553d247154d2436341890c941736942868d7a8cd719ac6c74845a7ce211488185071afd153634686830d1602bc2a68a0a95c3021c141474d8e9a30745244ab1804e0f92556c4a5093a2ac252fca5f15492926524841708324062553cca70942335a549c50307bd297e2868aaa94ab29547e94587a352161c9094a579b7226fa52ac413233d2926919841d201128c62d393ec942f132c3ac4a15a2ca414413b9192941f477c11f8ffc941711dc22949db88be4d224e9c285219520c64188cc925de33624e6c031005e000a20ac0d103850c5e20a8316938f49bc4e349bf937e406a4e3cffb082648424e1c5db28b526fea6a8f8e827304e4a0d4569879215a47eb45638c92203c3f083c90ac6186c99949b59f7a41f47dc49b18d0613f439346cda7a21b3431e49ad82ba00aa4d1ced1054d266e7688fd293073b4477b82a692f713cc0d5930e92f317dca75899a92eb19d402c81c092d33c8429e835a92c32954535820b15ed2506253921a926724cc5f641cb817e072a449c2b911252256325889486c3140c1b049398cb225023fdc40b12711d6606887fa89a7011426940238aba008a2eac68d206d01162ab85d4808700640b3868f0d1a1a143418043008a1d624a7c64b297d251e323880c9287173482249418b9a409a49fc2cb1bd51ba600d86e89277035ca784071832e01c2115c23b045524e620e909c8b8b17149ed40bb8cba02ea490d209081a4842473c09900a611da02bc09700ad2316048808c917f0b5c41946c38ffe20dc361860c910703d4795487b86a6063a410c3eb29c10bbe14882ee902f135c35a93868ee712bc48946fda32e239a310c6210a124002372c4b1285919964248a48882b105420884172009191609e8143073918b61ac87268bab0f548d640ffa81603fa2e9c04d00a2063a0e7c1cf031d16fe2aa949d075628da2ced2e31f4d15f628086b525650e4625c84f684d30be473f418b8bf24a7200ac5d5002905de182861f0979005600a85bf165e2b2a00ac015040609a20a8d4ed0d3e1a4ca7185450dca150200ac8830b6e53b42fb855515ce00540a884d7072206cc0e9818b28f23dc455b8ac514d205dc4f14391a9da1a7c349854482a349ac2e98f7d155500562ea801502a10486014812082a717e437e415193a616fc5778ae107222b2a090c027003a4bac2fc892c81ff08dc15c829e802b220c00a815307b60f4c27083bd0aaa198c32785b701fe108c492949d0af608cc34587030c7a12b42be40ff910600540a983db07a6138407f81510c9e16dc331949d0aaa16b4316859d07fe493c9a894930e06231207fc883002a054c1ed83d30c9e16dc119802b02422c1c07f843a824300540a9841f0466220c00a815307b60f4c015864f0aaa198c27087030a3e160c092840b024218f425683bd0afb175432287d9266620dc45f8ac484d340ec0c5d47914f9054e2db88830aaa15f40a8c203102d038e0a8857c802b199426e8269110616dc2aa8ae7043217e42bc947d0cc6193c07183d507562084a4e835901562c1c1cb8015061a054c0aa818b03a21adc39340e38cca137444185b70aaa09a42fc8579077a2b9c10c820324d651f4331864f146e00ac1f084e101561c0c4908b07066218f472c86b7095a49dc8ba81b303c2372c3a6887b01c61dcc8078cb88dcb2244816426984d249ac101903a82a70c3418e815284d3220c49d85f70d3e198c33285b729c60ef44a080c3016e0ba496294050dca00a41d783ad075609a426e902d0e9a41ac27b8939164d1b96441893b0d1616dca7186630aaa28dc3328941016e4b144a193cf095a17dca0280c305d20ef433284dd0dca24fa4a1c30d063a138402984dd02a5250644185b729c6198c4a083ab129e527411a8604928315543318a37080208d493a493fa8f241ac9998b4c9277220c2db94ed0aaa15e402a866304364bac0cd8a3692734ccc9da916e92672e1c1b18b94925b16dc21e86090af1249e1988373024e0c92492c42301565272490c125065602ac58388979cb2054a40bd4792076225a3b9d33f227e20549bf8d2282431dcc40b812101e1208602a85550cc6193c2db94bb07c24d7426e83ab293a02ac58393cf10420054186815283c302dc06081e090f709e4418887b254232e248ec443256d244e0858f68921b13e43524907a8164fec14f48ff803202820fcc5a503f1239e6b18d8091c307241ce48dd93b6)) (q (ReplayFast.packedGroup 6 0x14094812b235d00169e0940b13060d3c1b780a5130e129c800800520f242f48a1815f02de292a4c3d3c12816260c4e9836f064a2bb4098812d235d260e1b78325073204c44a0497181a23902368c4f30da116ee3238f808993195426485ba926b137c28f493189221502420cf411605207e0ea80c48fcb087475687458e8a261a2e9c5d3043517b67d585ec8e8b1d144b8949516051d16574897116e51bee35894cc8cfb197c6ce45ed8bee1824a4c856e8b8b098c7d58968878f198435983330bda4b2a16dc65f0cf90b3e5d085c505b60f1c6238b29059e3304661854f0df64dc460646fb85e6509216dc5c50df60b3c1e38c4705b632fc3a2863728d240a23a2c3c7188e171435982db197e1bec3a88cbb059e331c3278cbd1062147c3a28c9d1f52330a3a2c6b31abe129c7b145c5998e0b3c6608cc50b8a2a8237dccab1426331c55086fb198a0f1c62386b325960ccc33085ed2252303237dc2cf0b8a33022ffc2d30e010f1e55082cf1982192c2e18d28859f0b3c65f8ba105b73c9c55042cf8e8a16dc2ed8cc5059e20049b986fb198d0b3e3f287450b6e2a842ed8cc517420f1c59485f9103e40342ca86630aaa160c49a89310c1a0b2c16c82cf05b6311c1aa8cc724ba1c7c0ce847f0de64c841d0931d06d20fe46e382030bfe260c1f9481f8ebe207c33643c7878e2bdc52c47b985aa1c023a2cba10cc615543278cc70f722ca42fc8ae728fa15e4550820304320ef42df80ab0e8a32740228f831fb232ac3818cbb10823034342888d820218f2420cdc710824b54081810b0ef2284c9df81b303a24e9c623474588b21d146628255188e22344be8c0c911b198c327868511191d16331864f002a36643a28c0d111b0be41cb47b9998e2a841388ba10c960b5410491ef198a0954623888d181a0be43dc8c9d1bbe284c1a98f47a7ca4f2493247b98cc6155402291ad07ba28dc3dc824e8fcb2a847a38cc3204e311c5d0864b198e1f9465f82551f3a33123f2c20d20961fbc3f282530ebe4f046e38c0ca04f3d1c62385b7002a3314199945a9e8f330c5d082d9198e409c662902b0b6e173465f85551e8e30344be870104062b9c5944f479986331c16c9027198a40ac2e68cbf202e0fac7a3865f0c9a0dec17c8dcb15620cd48ef502b8cbe193416c8ba106f618343ff88070fba1e048258833197e303480b85db0d0a0be46e58ab123ed409e00a8cac8e030824a328701261133ee1628cfa9fff104c4e64b1d9ffe2a5416a8b1ca04b1daca295023975e371c60a501b99d231341b18c12a033526c5c64f1f8432085c01549cd939a01ba6b9c50d20492fe60688074879f2a64543836315e90e96030808109024c82113c2ad2a05079620686e70f124c741d2840f079e160c5fc401383ca08e400982ad044d2e5e0f280130472400a535c40f0b720f3a4b0c96114d62e5c1048b1c96872494a2a477180aa013c3b046cd8d0a1b32135c15704d51bf678f87708cd719ac37e8d7292fb0b64446452f8c961346412933528a50fc6257897c86d712bc32c850d1f4e23245a18837107220f49b687bb0fae4b4c268852f007e0c0c1f8836aa0231ad4802500fa4ca23541019432a00b193c8024f938c963e4a142c285043940362c993ec9baf079415a8dd6a01311ec22d881088df03742374fc380fe5142242ceb10f1a132c2428fc28cd71bf4335429385260b9a558c0c32631006600c8ab0a00b17dc9305001894e147c422921e9b7b12446de467d8bb619f27ffc2d905ae29827f7c26319b101661528059054d0efe02283bf1fb13f761ac85fb0136140c61f4fd9a8fa00ac10c84d29faf178491e4bd38d0613ec103432186420532424c84925da4eca332ccff17a617dc1eb8665250d3f462a7941c9f97042c9a394169f7f1ffc041874105053ef6282946c9f7309e48344fa58b863e3a7d1c5e10d013e6e1de92889f1f503c52c4f878c92192c5cf4753808e04d43a94f858a0617dc61f47398a061ce27c1c3d507ba13827c0c6490c962f0a7bfc53d08e53df617383010bd645e27bcc5cd13c13dc6526810b1aa53d6e6a7810b14953d560858ac29e832d2c08589f29e3f08341058af897770dc497e4b7f841a2eea2b4c20d0ad1186e999861b10152bf6286865b23ca4b6499548d191a22dfc1058afc83f3198432681f906493bde34986a1074523861ab837311c12f163238bc49de7191c77545ed85f20dbc89385ec976f0d5c0e88bb6919323247d34eeb8cba14341964a0b941636da366c2f90d9925862af89609dcf198c27093cb065208cc2c24ea19da211da74bc263134133ee06182c919f53a2e5dd872083a714040e986c89cf301241f24e6d8a06025c7df43d98a06025c1ec4e61807239260658ea094af295c9d945b58b6a10942d64e37a35605aa719d2ab06b538be6f687631c392ede08b8bb69c5714b40754e2780523ffa0e5c1ab039523fe47f816a9bff191c10792648a4b08fc2924cd98aba3362133d35f04cd2496217892491370d6444d452588fa1492378c2fb0de137ae44182970af9377e16a901e9ba71ad40ef8dc485170dbc14593c09b8b0cc42f64d8b8bd63c5a57bc6190ffe4b5469a4921a5b24e5218bc317029624824d8c35715ed1d461ac89b0872314f41c840ff8ea203fa6b1c4af1129354606192c28d8b0d5c19886c495e7) (q (ReplayFast.packedGroup 6 0x42a44c1805d03260e1c828809302da390415480c5091e46a2058cfc91d364022025d1a301620a6402582cd01f2467402983ab105e531427f85f717f503e6166829902823f4c0c0847b15ed012e058898301f222bc27f94ad0532012c37680f789ae36e2025c28d01f2012c14c83ab083e449497680f7049d0a36058898301f222bc27f94ad053205047e98eb91d764c941468415053646548c991a50a72036c23f912b03020aac8ce841d1ca6469a14cc983016203e40a08fd30a563aec8cf82cd14aa11f406a8181233a0fac22c866f0956160c3d286db000e23bc49e905122ca52b423584ff0aea0a6489685e6882b14c4299829a87d706048ce80d501f202c4295898324fe531482883ad11de4684370845d2a450b3626b80b0830303e4058852b15da3f2474d881081f303e40c0905082f311642338975095503e6058850102da14ac04182cd233a261c7e981792256032420583eb14aa1a4c1d58bfb2989032606488ef01f21b748d287190a6d0fae280854528de224452a42cda34605040b68ecd1fa504f647780c91d8d02c605891a281f3036401788ef0db24cb404593e108b22462038c19701b21e943d380710db61c644778075127a105482882cd22ca4c948ca40b181f204f40a0812b22563f4c87480b1233e107c8ce8fc90dae1e0c1f583a523490fae7e486e10f521b7438c80d90a5a11fc6fe881102da2bb21d2c48d0a2a06ac2d191a0816304f4895812b21d2064c0a08fd301b203e43ac84cb234a02c421583a4847b46a421a919a800f469c1f58fd3263a1b6c477806f00ea41440038d2d047a1fd42c382bd26f90e967e980f9081614540d591a1074a1b6c477807520a234b411e818126490e964c183a502cb0aa459480c4816304ac874813d225605047e987590996469407c840b130646747e486d9265a02c4828818102ca1454a5686ed115d2bb64c1845908be22bc82840f9a34603e409e912a81f3468c5b8812b21d2064c41381411fa603e48ce8aed1f921b5c7588b792a02458a5bcd19d1f921b6499690510162467c4f8c9f123512dc68d181411fa603e48ce816d03023b3482840f9a34604f4895812b21d205047e980f9233e1d6426591a50356149c594c4912351292e8d3860b232a2dc48d440f980a63ae475d882f1652449497685551cb2197c92b40f781f203dc1d58eb91d76292a594c11500a60eac01591a300a620bc5948e5325da137432f85be96531ba499e91a895ef36e48d04aed883205047e94ab3828e468a31fc63f2a2d2a8620f91a283430af424581a09497165c20249c7884e468a4d4c13121d1167e23f91a90b3e4692155c05b032e14b423f89a905561c6436d81c305b22fe24d6c7571dd9261e0a091a293073c048d4497588f6468248cc919234102c647786d90f0e1b5c3c6802f08be41b47919269016121fe305919480e3016c3d287a10db601c4000806e8e872a140c98739826a43a210fc21f23251c0e32388248cdf11f406a84ab0f4a4c7436d95208c63391c72286a48bd3026c8c745d58bb6066a2e2c64f0e711536a32943f0e85034e16a820b0b9a034a269c4a724410f661299306877f19846d3434b8b5a16c4247924e833717dc330864d0d06381467f855507ba3e0c3208703033640e2109c167038f193c1ac809b038e4efc07a82132062357c3a88f85287203042a64213838e4efc07a8213038208641ec421389a61a240e393bf01ea026c32783bf1e3e0f541098e0d257a0d2c86c93d8877f071c9df80f5077e19d42e28fab0c120fcc1ea802b04c617522e2c675056e134c344864f02be3214a8d44d38d12071c9df80f50c9e18c43178f6b0b8a134c1f9866f07ae0f5431e85e88bab09840b545c58baa071c9df80f501363c7c1ea82131c1a171486c816a8b8b071c9df80f50b8a17563178f6b038e4efc07a81c107b3085c4b441c7877e026c2fc81c71f563c84a2283d512ea085c78f815b02ba0f648a380c3271651821ecce37042626b21dfc3d9077e15d479044e58d6a294a1ecc3bf0a06193c04d85f9038219d415b8e3303a24efc07a8bb70c1215fc1eb83d50baa00ac10385e90a062fec71243bf83a20efa002cbf71b6a0f647ad8a4b1a9e1924272800518761f649368db3106e0bc430c812910fe1aaa272cb7907b2292c6a78bf7130e2d221eccbf71b6a260c6c9864b104a4aeca4483d909c9260e002815f18751d5622185668ddf192c41688290d0e06cc165875f277e323c33a42598c96209499a913c800b00146da41eb83d6040c9b5875525aa4cd43bc82591cdd07ae9df81b303d519ee2848ab28a5f192c4124005800a324c2978bf683eb19240fa43d98a2635da19fc5fb07b225a218bc6ab10761b4c7da86ef1ea500160028c3b13062fdc179864b062e19ec1ae8e4f067d0c5e5768bf7000a30ec165831705c22de43808db2862f0c5c35a898317ee07440028c3b1aee368c6a781bb0942040c68d80ad277e4bf218bc98314a60dc419881d106ae0e8c5fb83171b46271c55084a11a352a865768f271b560f5c2fb913125b60ba24e3cda3094a338218bc983066207441ab83a31036222c6708e5f1d0e2bb42f485d7062e4c9c4e34a1384124f724c3c20915d9260e5fb80051876292c179926d1a9d001619880048253192ca0e861d226500169e0836f15da502c192898313a6) (ReplayFast.packedGroup 6 0xce41a481e304ba464a04fc061233a001c04f90e901ee007c045c8ab2351007e8cf801f0116295200fc05d23420ea436d931d01b2012c854801f01264d147e940f7806e4144030919d009e00fc29680d9032e141402e89830e2e06fc0e1816d05a202749a1919505120a4407d90c70722524c27b409f855200fc29680d9032e260c04f91952352034494f87171c11034602590a901da01848ce800701a200fa04fc09f235103461c188ab233d027e02590a901da01848ce803f0a5a03640cb860b05a2469c0e1933d0e2e467c94f838280c3001c01b9051007e14b402e91a10162266a003c03f0a5a01748d08007233e01848ce80b1138e3f4a030c0071542467a003c40b00c2467400391a280c301748d083a9007e14b406c848308b602c42558fd30f4a024c98e801e800f102c01b9051007e14b406c8197130610b421580070e2e1e9403081be8127060401f408b826a468a036c78b0df101860b6817924fd00fe8d191a500da00fc030803714aa3b448284061809642a48d2808b1fa600c4068806f0dae3ac418191a500da467c02590a901163f4c01880d100de1b5c4c181af00c2065411e406180ba468424080610102260c0b287988117022c01f8983258900de02580372151022e02e91a100da467c24083a9233a024c04586d9013e0fdc03080811f9203647e987430b060aa430191a88127467402e91a100da467c240804b215214ac06c845b016212ac7e987a30f4e4cb438c8f2320a2024c0b681351bfa43a204fc05d234201b48cf84810f1e4c743d2808b0a56036422d84aa811701748d080718f3601c201fc09f0116012c854809f233a00fc205805d234201b48cf83a9090214ac06c845b016212ac7e987a508624c743c48a6b234d027e205805d234201b48cf83a90902018402590a9130610b42158fd3234e0364018806f000e1b5c3c683f70b0e10d48cd819529de464c0d5871a8117467402e91a1149610c47e98fc90dae1e0c038c935088d01b60d9805d234222448ce806d084e3f4c0588fc90a561b5c3c183a480db03dc2468401003a012c4c1807b1d1e053202ec04b2152022c895805d20a200de0b7803680bb022c8958111234a065c088809f02da01b4045912b02224694296847f00ba467c06c84592346043c6dc84ab084e01c47e9411180ba50548cf409f811644ac06c91a5032214b40df405d813e01740d584f30a510176036805d233a103423e808b2256036422c91a50322065c29681bf095605b43d28071263a04447e9409f80da01748ce840d08fa022c89580d908b2122422591a50322065c29681bf095605b43d08485218e43a2036c06d013e13cc229409f811644ac06c8983234a065c2968191037e05b404f419180ba46748d187170db63f247e981912a4a467a0c8c05d233a1c5c36d8fc91fa64c748d28111830241b2087c05d233a102c2068db9233d022e02e919d2346260c5598fd301aa043c045919f090e36e421291a7026243a408880c5032239ca088d1a31566022c8cf84871b72109409890e900ba46747e98fc90db602fc7e980d500b6260c088919b033206842cf843929de464a0d0c87f234d044616491a88117468c4d491a3021e01748ce8ab31fa63f2436b8eb10706022a087c04b215203b44d440cf881a11f41c184cb0e0a1e5c75b405da346012c854805d20a20b348cf8037019e05bc89581471fa629544e686d7026243a4242808b84be469202ec05d00db122c8d4405d88ce404a01bc3e100da01540888fd3006e465402e8d2d0c0209c4045405d806e46540888fd307c201b402a857500ba1d8c1388275043d01767298a54806f04441f0810f04e200dc2058a5507564e04200403782223f4c1f0804b2152017407690e9006e260c09e845908ba46841d686d1234a0a6489581a1235104461f0806d00aa0442036c3e100da0124088c98300f610b48d1406d855601b4087cfd3009642a402e80ed21d20f840418763081629541d591a3080a1004098866327022ac46a3831901930d64951405d80ba468a045c275159a464a036c2710106260c155924d142901761f080cf009642a401b805d1fa6022c8d0845d27c204f4373840b14aa107436d86f7075622448d3806d021e469407b8e53080a100426e91650556176c1069381156219ac5e983de811701747e983e1019e012c04182cd233e29547ff86d71d62022c895825f234a0e0c4d4408b87c20a6406491a50a56145202ec3e1077a012c8548049085a051c895813521d20fac8cf805d23420eb4045819308c60e1a045c52b0a5a14548d2405d88fa0174067803700fa11741d4808b02221b9c37186f7253e1afc3c1810f1ede0bd422484c7099e154c82743eb87c2051c895813521d2064c02590a911224694166852d234211741c343e1809642a48ce8ecd1cc63f4c373929f2346051c09a912b06070c0c87442cd883e36e2155cfd322ca46547c58d0a8533012c854816f0a5a032204fc09f003a114206bc0d70e510a3687480ed0705093e23583de8303132c39c91a281ef03dc1d58aa113e103e622c845d07c2013c82840f781ee0db48d440f7a346467429580f70a6a469423f80f9028e3f4a07ccfc901621b848d087a9102211648f040f7a3464674295912b01f23f4c05880f7234103e62138db90e7246748d0845b08f6020406c852b0096)))) (q (q (ReplayFast.packedGroup 6 0x51c42fd92af17690a3e144930117c90a2604e828904aa0af45f5428984ea02741aa8be714ea170c1448beb0d660ccc5f684a70cb23c6c146c7d90d850a265f38a750b861954334409d813a0a2213cc5db1911027653a8279013a2f9c2eb85cd174a33fc5f2427997da1c8413a8b95051a32b4306872d17d61ffc3fe835d12661fc492a835105f20d3412985f116820a3c13c428d9fce2e5204ec09d0b8629d204ecbed172a09d40458649051a35549f9823d06ba0be4390809d06250a3641d86d305562e5213ac2bd17d60a345ca923715fe29d416a8274851b0a3439042bd802a0af217ac3d328a90af615e8668859b46cc22d880a857b195c5e642998b9a29d2146cbcd05120a64045864927fa203c3f487ff0fc20aac2db868117da2e944f28f8d01760a345ec42ab9fce183214ccbcd17d6195c00a8fe707f50a3e2a5854f051b2f942ea8be685132fb40458bb528f22fac5e68721275a1f841f88ba51f461a045f285b722ad09d630687ff27fa022a134c6b32821097e325882a84bb13c48b4424d85aa0b5c54d40bd817a2a2a022c0451fb108f60c18c35047a3e8c12e423d847a093461a903b170d093611e808b04be30145c3824d1842040c2578f9484bf09a460785d7150508f65c3823d1506097460782091616071c144423d851a280c101825f186a09d411e428d84ba303c2fb8289893a305a13ac25d181e218c61885c7150508f6501825f186a09a4602823d259509a604586491a522a0a12fc08b002a199c5c3425d985e2e1c7938a82847b308419b84db181e08f412e8c310f621f9c05d8c3284bb022c25784bf0206093211ecb87181e022c11e8a82849b308496584db181e2a0c19b808b170e08f461883ef0cba093428288cd1d0e0f0c85c83bd078a0f2408589bf182e30bc5018fab00f509361268c3706e20dcc33086b318424b2c26d8c0f15060cdc0458b87047a30c41f7864d04ba0744362825f241e144c61389b111b20a5c97e425f880e10145f480b7003a0ed403d8ddb064109766108c0f18620fbc501810b1c7242e44e08846849b308496584db181e2a0c19b808b170e08f461883ef0d66294c6448a03021642e480690bc847b1acc16d945b185e16dc2b44229974e28ca111c20d15b5087e16c927a841713fc53c41c386a209a20e0c10b03e906be1e282ce834b50ec2bd41a185f2204a0cdc28f04261c9a0ccc5570afd06468ef9187048a3ff20c5cb0515d62dd41048bf283031d1474e4179899a03ac0dc896082cb140c2fd85e8823f196c28686490659044627a9250821f193c0c540f989f617dc1b780f901f719441ea903481f317dc1ee88b281ef042c51d40df802a19b2049c3d90381022e5e08093066a022a04fc80307d1022e0688c61013e34ec32580930cc22af40458b4505b2037c67581c701ee306c17c8351258e1f641ae87ff11b60ca41a6860d218e502c2db819a81ef350c04f8d3b01260344630808b168a17e455e897d06c6080c40e88631a79037e04f8d3b012612747d18cae81a3027c69d80931fae32bc068849d19d503460458b450126350c5e98d2f190e349204fcf27157902761298fd08117022c049cd4128f2350a045cd3f011631841e38c1b17821ee455e408b9a7e022c6928c1b01262cbc6a0409385ae09c433083351782192c41487d906ba1cc446d8d09044a1a5c64485b7049a2af2045cabd0bfe2f02038c3630cb63532037c42125d90186038806f00c21d2c018407192c201c416c82d700622cbc52d4071811601bc018806100e233c476c408b806201842e8407194e2082c57d406f963a00c403093e30cd9018600a80318062018462f8a6680c32fd43a28031277a459c3439265287a00fc3c087490ebe094c5eb93e50dd60a0c18582f906ba05bc1a6835300bb3de4523403197ea08743a282e71efa00c426b9176806308745fa87451efa102c8b38687007e01743c087370e921d7c5b98bf115d2367c375825105060c2c25081b9006101765fa874522ce1a1c94b8edb007e1e0439b874914f62c0c5f586eb04a20a0c0dc8ecc80973b6c745403f95322e6c7938c90806300c409e40378d421a4c3c28ef6803f02d415e910a800f468c01f840b009642a401b8fd30062007c003912b00ba46840408983084a107c8d3919d01aa3f24058845b074e536436b85610f064594223860b09be17348ca91a913a6370c2478229234a466c285863e807f01748d0803f233a00dc7e984191f9202c436b86d90a561e0c038844725de469201fc08b003f001c895801f0262468a00fc03721d2467c02e91a1009642a47e98031003e295401f8222803f3f4c00f90e9233e132c8d291a314aa001c8958535034a012c854803100ba46848cf80d500de1b5c3c190a509be14848d4403f8f261e5c94d86e10b52047a01bc007156644aa00fc45900ba4684003912b08ba116c828919d009e037a003c04b2152260c01f8197006e0364296905100c24674049845924fe05b40df8717253e001c8cf801f0519001e030919d0126001c02e91a1075603e2049c03720a2001c049805b1335024e01f852d01b201748d08483032e020402590a9013e0f8c9908a851c824a7c991816d013a467c00f8a5521d2024ca58409d80c246741d5809d21d203448d4409d930600dc8288061233a013c04e827101f6431c784802b0ca2) (ReplayFast.packedGroup 6 0x126c03e8081004e016443b907b0772100c0d390410716423428584cb210a002c03e808100fe386482e400b80fa02040058009014e02a42c185a720aa08bc395929b26810ee620180590936009c040807d00fe417406180c1262d009e02c8403004e122c14083ba804f0e2c02c840309360ee41dd845500fa01fc43b9059089e51841308026889f01fc03e81a7207a4184291905b0996142a013c16b004e03d49c593bf089d115605f8e36877701f424d807f20c90ee602c840305010e2e201851e80b30ee43269033093601f403f80590692415c33b905e80b33a5c0ad849b07720d64326903307163c844b48e6d00a601621dcc49b010201f41dc833520e50ee620183bb08aa0ee4a39440382be100c0e385bb1c2201fc47d90cd0e41100e263840300fe26bc11e808b26f21924727450b922a26241b188f089e31f1c323882a89d7399c47144cd91ca399c46144c780fe239486688c28937020403f84c702be126c48d89a7135e08f42f9942326f1131e24d89af131e321c4bb449b8136100e250808100fe24244ac89550be6519c3fc894d0ed6057c9bc88ea850343648a3816a84f7399c0dec7670dea4c7a007c00f037a09a626c92ca837b06f42638878837b271446f81bd04d226dc94987f90ed6399c1b7890084d309a400786b5010201fc3a88e83133109a645c89c51142237c03e807f041209a439f828084d3020403f9366837b237c007850100fe06f4480868504d2043c45089b70b9a08343f789c484d306f4480800f03ee0b2c0ec86b5010201f403f88b91142082413d84030e7e187c95d815f133233dc27541bd9cce1d9c0d7c7ed00fe02042f989c481474a444b5400f899a13c400789cf130a13c4266800f035e02044cc896b25221f043e987c90e220dec05180a700fa196c8578d0310d6237c98d81bc835f1334278800f1332141c4c2400f82e606bc46992cb12be136c49b8973066e1acc326807d00fe267428f849b0a1a1ef44a68769107a399c9b188f306ba0d3c939839b0c8a219c085800f216106be965817309b60cdc359864d010201f428587c90e221dac2908e670a5209a44ae9007263606bc939886484d30cdc35992cb09b6142c3e4876b1cce14a41a787c10fa609a44b7892116dd09a628384b3066e1acc96584db0a161f243b58e670a520d3c38887c30f761ebc040807d200e4c6c1de853112ca4b4442d89490f9609a2298c64d1c0a14c442d835f094224aa298d3b919ea21bc81989528a43142c3e187bb0f5e233c46388cb0966141c9dc94db0a42235a294c50b0f861eec3d788ed11e223a425885072772536c47b852185b62592285c0812522492c4ae44f1899a26ac4c7897709660204274809d0f921dac73383c70479133627884cc835f06bc4a544f1878e1acc32684f111da230403e8f7b02e626c442a44f18d66193427984f1013913ce03f90cc89e3238c44288cf136204ec42944cd810201fc46f89c5099a240473384cf937a1d9a266c4c702be21e2263c8df12d601f47bd437186e2210a223c447013912365108c5b0372344a244cb99054d121e6ed8b7b00f512160838e6a890347548fd837d227111ee34391330ebe0bcc1858a8704122c3a235ce9702ad119e0f78f6688c708341048b3a88a715cc2f244518b662962225c2d515c1112625284a11de60daa223d36b047910e62e48004882b09148be41ff817a0b540ff43ef8d0e2d843af91008277128409d850d0cb616ec19643219e4e02f209dc3ef1f460c841f78cff0816157c09d800506d6129c67f813b000a0c2441f878122e233fc0028c6906623c6c77543ef894a143432d85af28b21f0439a87f10642105409d833907de406220ac13b0a1a4d8c41b883d27261fc433d87d721ca129489e8b8d07df2eb45d186b3066e2f4c16d8af90e4227445d4432186423f7c1f7432188720c8420a842189b64b2a20ac321084210e420a8e5d196a315a20ac837107e3f543c0917118a90c860b684a5173a0c84793828e87df10e40b6841507de129462143ef84aa0fba20ac439023e157c2239363107e1e0420a917118a1111e1b18fd718a110e609d811f19e510862058ef302760dac679840b1de60dac7d18cec882b3f5c67643ef87de12946518309106e4b545ce94d319350fbe2528a1087d70d6434f93f687cb0ccc6ed43e3841250f21f0c64b105250f434382cb04061dac8e2829e87b3140431643c38922228a02cc69300b202b209ec02f0279035e0ca80d6876b2d0c92943a9875e0f921d2c05f1f850e0e31783828243048471342918aba221a0cdc62502ce1a2c347868d0d1229942e98291187e06a43418b010442066c6dd4139827e04e21c3c40b0e990e0e3138d38861b0c3458a436189b2206a05ec319154a0b3c53680bd14fe192c19083031556297c32d836115160d8c99543618d660d5c19b8afc817b0c841818871017909a619b8268817b0b3c52f832106060f1c19a815f0a3e0d8405e82e723b50d861908aab059e0d8454e815f1546071c5ab828e86c31284552435f86a61a141b085c5051d0c864ea8a9f059e1dcc5364319a5d20c0e0c18aa8804300cc0108226857b313416b8b3485570d4c1a642998c9620341049014851f0d7c66e8cb119be4ba4167811f19a10a2616c8070813b1c8413a809d06aa0a245f2854b05320a3c3f087ed021a)) (q (ReplayFast.packedGroup 6 0x116c06a94d88773177490c40fd81fa225a1c5c5770bba1bc42ee8f19279e0d06080843c849b093459282d914d10aae7e782368503178c21085e484ff17e41098cc884f70d2495142778412112a13ac2db0d26218a136c49d1a0d09966c391f1190507f661681fba5ee50f20e5c5c314b106be5b182651631069e0d381831b3606bc7d18cce835f06bc0c18d9a834f069c6c741bd86a63c1a0d7c4a525d236220d3cbe31e4e2b720bdc1b9179d05d68b6893f04ee45ca0b9c48926ad044e85a844681f33d5453d40a98cc2332a053cc6318d624e463240a395763c9c698409989420272040c6b50396220a03fc09b1e5501f617882aa804f16f4917400fa4da187c489400d8c921a1a005c5c31319002671f845d26d10006000800b00122724329801507f60b6444e400b800200546f7909b0fe5002600080df0016205400487f1252600043908c071139002640a8009001a20540048720801b2054006864f0f822724007834f004e39a445a807d134e2434054407d8f820204250934d12aa03e44ca4027902a1d0403e807f04fe0b5444e400fa726399c47d40098f824e4c384808100fa00244718e67120a25bc98d929110fa057c4ce400d936600244dd400b80022cbc48a40098002020403f8f97267d0006000800d001e0004005870b0f5e230c4878fdb1229000600080271102002c0008027001222c497a870f0efe0f32013c00b0002009c03e807f263e1d1c38792f500b2192c74a4059a5d209d2005c0010016003c427885710c2192474a400d8016003c03e885700b2230a004d2e9004d0006004800b010201f4000899d10fa25bc94887c90e22029a000c00d00020264004808b131e020403e92910f921c4498d809c80030024040807f01461fdc3e380a900023a0c004808100fe3e444c840018012026401386b101461fdc3e380a90f3e1fe43b587110fda002c0b3800f00fe044c48b9379000223cc4a683512009044e05187f70f8e1f3c04084e90c262092051c009010201fc05185f3015302044ca8f4d12fd028e95d8def0146259a04cc00b010201fc04c87c50fda17cc43940998012002c43380811e9a2192006c00b013221f4439800b001200344334099801e0024040807d0132267449481b90f7e12cc4c440998012020404c92f50e0e1c4495d934d1bee234a04cc009001e020403e88c3122e4d343e4871100b100360409466801300244718009001e24a4054800d135e4bd4385896f0f5e042c9698988801b0264004890506a2009c0058167001902a6004800b10f90266005809909e6214a04cc00900fa25bc04c87690e1e029e98d88e281330024275406d8c8e1a1a02cd31b121d0026004800b010201fc02c806d10e6133c04c406d810201fc03692f50e1a1c1c3f693350be64de447d406d801e131a02cc00900da016204cc00b001e01fc42a937910ad01b6040807f0be61fe43b5806d001e1332036c08100fe17cc3fc876b004e4de4974823c80b3003c004800b00fa01fc43988fb12464de43b4870f0f3a1c82004c0270016059c1a880590132029c00489a7001b13e40b9912c80130d44013800b02ce020403f85f30ff21fdc3f687f10e221e7c3ff80a9000221b435884f90e4e21bc92f884c800300340048001010201f403f8461275a0fa47c88175093a0f4403681128153009c9748950814f02a425080a710b902a62508954814f020403f92f50e1a1c443f681a6813301641a8800f12462424007800b004e059c040807d00fe17cc25087f712361e7c35884f908c21c9c48a849d125e247c32d853b0a963ef202cc00f010201fc02c89230be61fb41f488c280b3009c27d800b02ce0d442fd912d00b218ec25b80a7134e25fc286865b0131029e040807f0be61f3c2b38f91104a0d7432486511ed6258a02cc35100b21854307802709f6002c0b385fb225a020403f9361014d016602c8505004e13ec005816706a217ec896800b0133020403f817b28d617ca02cc02709f6002c0b383510bf644b427b8099015201640bdc873134e4bd438392550d5102a627d800b02ce0d4401385fb225a01fc3078615283a029e0058873134e4c4497a409989f6002c0b38351004e17ec896808101321a9c2b38873134e06e45a392f4813313ec27b80270016059c1a885fb225a01644d3850d12fd016622684fb010201fc2f98fb70f9e0d7432885fb013211dc1ee85bb1049009e4e2808100fe4da432588de8017009c0af800b133201640d787c4804f002c0138900814719244124059801602040514027801613cc46f400b801e4ba4013800b02ad009e26380270016016419a808100fe472c16091fd06c6029a02cc661004e002c040807d00fe22a402c835d066a41cc8e5817b1d7a44ec193837d03fa51048eb4059810201fc02c84970582470c169888880b3020419a91fc804f145403f8059004e0cd48e640278016009c05481bd1162143445641bd8016009c05481bd047a143447841bd804e01fc1a087670fda1bd43b581bd00fa01fc98f8922837b020403f81a78bea184434340a980fa01fc49488bd01522412013c00b0a16069c2868026834f22f4482807f11c607ec45240a9837a0d02053c07d00fe24a445e890504f6238a02cc00b0c9a4d7c14084f50cc209b2013c07d00fe246c4d7823d116206f49bc400b8102009c03e849b211e) (q (ReplayFast.packedGroup 6 0xaf632c831712864fca107c0bd041e17e4147807d0bf60ccc33082bd060632942508cd4860701f491e85b7078e03f48b580e2857b1bec03e420f841e01f491e85b706661a8434980bd057a0b6c2538f1b1f1e0a3432c8b30857b02f4107807d247a16dc19986a10d260a3c10e86fd059e0af41cd839d01ce3b0c8c342bd86ba1a7c349865b1ea61c845998edf05aa20dc8b986ad26c63b74282854119a9083e05e807d078e07ae6738baf182a1ee459b40e3a662027203ec183175a0e840718a1907b2313403e83590bf207ac609901b07c107ae32581eb194e33941078ccd19d21b04167420f81c6057c50c407d87b20af459a830301c628641ec8c4d0c961a1ca1e93e524ca1d7c609835d04a601f418241eb81c628641ec8c4d0c9607ac60986870f021d2410781c7166a0af49f286eb06ba06cc20181031f260c0e104830288070d4c281818f0106056c98f828304a6080c4d085ec841f0f643258c4d01c6286434387490f0207ac6098353051e100c59a82bd041e1bac7c982830366040c041808c88070a3c32580e314320f64626880f0fda07ac60986ef06ba0be46728d6b062507ae67480e314320f64626836303d6100c59a43fb8fe620e49788fae81c7038c1d0c3a1051d038e22780e3166a17e48ac83bd038232da071c3d9189a192c0bd8cd701c60fea227c20307f72d2465b43d9975a0f6450c8cb7021643bc1f48c130dea0fec59a8bad2782094c50980bc87f70fec14783a117590fee1ec844f19ae286421183fa889f33a45d6864b0fb220dc7d382ce87b30f642278c1308aa0a3c672815708b60c040b2445b87b22a9a22acce5089e304c1ec8157038e113c609815f07b2335c6538ccd1f5233a2227c3d919ae2eb405e844f19ca11540e384a1194d113e1f18b3487b32eb44ef8c130d6a3394674844f166a11543a884230f9a02040fb835d0acd07de21186b50ea20f640fb804d04fd115605e82f3051e0c046ca444f8f720c0a201d3a506050da62a7836887433c9c18142df955a02f20bad16d02ea0b7c83341d586ae0754048948101190da632e8d6284b7155ca3e85f91e3e00ac3b88580844f052c3a94213842600145e8864b01bf4dec06f4213866a089c12d820317a2084c639943d18460d4456582d910520d7433088db05f240ba12dc36919fa089c12d8d6d074228bc2018ae70c6a18dc2508d6488070da467e825b1ada178424e82ce87430da467e8d2717a2096c6b6810b0742178416783c503e90e865e8822704b635b42fc8581077a07021b4cbd104b635b411381c7145e003c693425b97a23c9c565422797a2089c6b68b5503ae089c12d8d6c869717842c4422796aa0d2c974822686972d541a58227844e00121a5cd651f4612941674213852648dc109425b8b9a2b2a109cacb17a235d41b4825b04262dfc6b6425b86962f44325945716a9084e69382931aca35d4359835504261c9c6938bd1052635e412d850317a628bc7e58d5c842735e45e8864b0d06084c6ae862127be33f21b4c26905250d2e5e8829305e60f1c611429383060012113c22717a1096e2508cfc844f40ec1048aca814f009c0538c68804f009c6328cb5044d009e0538c69066a160c54685c3004e318c0538c6909a61784113cc4525d2100a053d47918d5009e635855f0b06089c01380a71519089e32c93f312862a32013c5b9044e18343ff87dd171e009c546422788fe067432c85b912160abc06d82930742096c1b484550eb6089c24c8b070fd21f745c7820f004e0d2a113c227089d115632c85b90a921f843f38efb044e1632227cdc7171d112e1ae913c863344cc30f8f6881af065415780d70e320c62222c2171fdd08be222822e884713fc109810e8807129404543fb996e2eb4653810b275a07d489987ed0c3a4abc67243278c9e345208ec32702390006000938e87cf00044b843d3800239021e8c001127509be000826e8777000428d43b98002543a1c5c00117bd0d2e0008670840b0004102434180023db2193c0010d750c6600086fe857f0004990429380021bca10dc0010d8d076e00086be825f12440d840fd857e08f2071c31904122eb2028c3410aaa177407e88bb0af21a4c16d838b002a014411a80ab01c60ffc2d3812f04360c7c1b980c50f5a076c0a6421b8d421a4c367839d1daa039c9cc40e38bba1554071412f97ea0a4c8ef40518bba155407e838b00a215e434982db0d1622ec1a08203002a193c331949d0b5a0ffc9a886051326224c4ad86cf1a5a2fd45788a7b14ce153454340518aaa177407e85790d4222ec3318d0900a20c7ca4e85ad07fe4d42028c5550bba03f42bc83410cc622ec85f838b0d420a4c684835d05f21a2c34982db002a33fc327832b046604bc02883e701c504be5fa90b304361db426b94cb02ae20a49db40fd8cc60e2c1a089251bb6177407e83d307b613849e785770522040449640fd87fe1774331864f0aaa107c1a089251bb60f4c1ed84e1279e03f421e8023025e4d4419343418bba155432786631972494c3b783d30d1618f41a0841f084603f421e8233069633621a0ccb924a61a2c1e9864f0aaa1dbc31e85dd05220d021c5c5dd0aaa193c78c83b905220e2c65c876f07a6223421e438b8aaa17741dc948301560a441c584368773177467f91e1242a102c2af83b9083e109c9048ffb074e) (ReplayFast.packedGroup 6 0x73a02dc01500e2007c205864f0c9a0b9c138888f0bc60bb46fd8583018e0774466808f0466016c6e48dcf1be237440cb805f08fe0ac4887405b8c9e336c02d8ecb1dc2387c0f482b1045e23ba02dc64d00b63dcc2968c8d1c06276c740405b88fe0274045805b06be380a02dc05b032e039c1f387631c160ac470740e782da042c4f68e2d1c6227341d286d6811f01c417382ed03ba23346fd888f04e2007c205808f1ce237347558e070a5a4d243b1809d0642022a047c07105da031c32680150c9e178c2c18ab1111e102c3138623011e18142da408f9bda08ac7644071802a16dc0c182bb0c9a1a7431582b7069a0b2c3278643007e49e45a983cf0096083407a8bd500e22ff200fc01f27160aec15c86230c564cba018c4311e25007e1c683930c4618ac8938f12802b102c34d864f0d3a193434c801f002a00c405b80e501ce03840ee843b086e0ef409e818104e20734167901305de25149de83ad011e070414884571e7601740af87608303193c326821d0e8a06046e68e71028604dc0ff41cd8d361a7434886991bea3a347108f170ec6050c0b78630827b0ef407080e5016e02cc327864d05c60a143a282551b9a381c75282ef128a23bc23e85830dae1e341fb83f9096a4cca07ac64f0c9a30e45c5820d150d00c613080f504c2005400f840b0d36193c31386230c9a18a44a285830b624e44018848b0922205c27b88451e963cfc47a878f0f2e1e1c370813d1d5602ac44c93a8827b01cc1c78df11e6610b47ab403184c204f400ac40b0d361a743488699002a3c5c147814b029200c209ec69d0d220cc40c082e30b420dc40e6839c81eb0cc478b401f88161a6c34e86910d32007c00a8f171eb205242138031828604dc7468df5090a18c200fc01f0c9e19341ff8238803f00c407a801e80bb193c326805c803f007c17080c506e6073434e869126dd007e32786270c46193476a938105d2095400f894481eb102c327864d016602dc07280e701c20b8c142874504aa37347388e07128a0ff407a91e10646117475340f59c0e23bc36c932d0d3211646c1813d1e4605b471480f5224900c6205864f0c9a1a64558826101ca03840ee82cf23c20ecc22c8d83077a4a14018836b04e237d49a48e2086d719343278031277a0bbc13881c11c5d0b3e34d869908e61934327803104e20b3c191864f0c9a128457285cd1b3d0c8e327864d06450d7e3b193490643117c0e042cf9bea3d3c8db8e2084c32ac4130864f0c4e188c32680c5003e08e64a28238851f00547ac42858c9e168410e41818c9e193410e818084ab193c32687e48473129c7b242338c9e0a12107cdf500b244bc6f984191e6907fe72681071c5102f608b8115057221440b6869d0d3209c46fd8fcd046625a405e81431c5e102c8768386817b188c315832902563c4a03ec3631059016603e92e900b20a3c1fa805903fe02f45d741ff80b202f411c8b9e817b0c84147405983fe01f4107866100b2095470288630bb602f419a80a9257216fc4188235015648747fc824b23b62ac47258605202d083e03e833500fa083c02c81ff1c0a218c16d80550d2a1754a5d8c1d254e405c1e1839083ff07fc6718cd3196608e608f82ce841f08e41af828f064202745c681b9041e02f21afc239051e01f41e380bd1e4e2ebc04e836b170508e614780bd1f0e016403e864d1e4e2ebc4fb82390d6626c211ccb8d043e057c5c1420f8736531a0ffcf8703fe0f6432c820f017a0d5403e86b30b860d7a107c3d903fe160c03e820f0472312c1d08c1105f202f440e835d0626502c1df4239817a07fc1ec820f0c961f6441b88250f9e070c3ff87e90b8640843068d29047250f45ff420f87b2083c0ff444f8c9634a21eccce70a9e07fc02c807d175e192c05e85c30fb2507434387ff04a61d7c30682cb05b2313c1aa83c7053e080c811439b9faa1de21b5c13b059d083e10780bc86bf0ccc14641ff86be07fc16b837b0b06129c1b580bc837b1a140de815686d7170c7c782e71e0507fe1af837b017a07fc2e1809f15f10d7e7c3836b06be2be21b5c39b017a0f642e1836b0c963e3a1b5cb2700fa2cdc2af92cb09b20b3c59684a106d50f662c1828f043a08342de85e500fa0cdc8c2439b971a2c44325835f9f4a02f2107cb8d103a0b6480c835105f2002c39041eb85ae52e202cc44f0736083c0f58b8d07b21a4c03e864d0bee17ec1af901d15f227dc0bd8058889f07ac5d7439b83d6083c5c6839b05b202f21cdc1eb173a113c2fc8721051e0e6c166444f87b20be40f586a10d2601f439085fd017a002c13c8ba887b302f40f5820f171a2e0c5d78289059d07ae10781eb189e0c84147820f03d6312c35086930d161a7c3938b1100fa02f40ff870117fe0be40058279189107ae0f5869f0d4201f43458321051e083c34987270bee192c3438781017a07fc10f94c7152e06cc1ae844f1f4a0f6413c8ca2889f01f433086a10d261a2c34f872716120cd468443d98c961a8434f880d256a203c37a82091a6a284c13b82831f260bc4129808302060d340c789fe83d71a7c350868b06420a3c3498727166e17dc6548ce70c9602f410481eb1bbe0be450d83d902be187c84481a687b30b4c35092a5060a0d743ad8d1106990e866aa9025107d0e6e2e680bc859b152c16643178b9a45aa181c7e107d1))))) (q (q (q (ReplayFast.packedGroup 6 0x102c767858300e23afc7e486d70f1a103c76085931da501c63278e531fc24e247608ec501364c3408c879700e238b202dc02d0022193c01a80210c9a3b5c75a806b1dfe17ac02d80f51ddd01c6370934480b7160c008805b1de2103ca93879480b70044063402d806a0044327864d00b608740f88ae304e23cec016805500e202cc6ea8eb51c263bbc0358eed08be106477f81e500b23bc4063c4251df102ce038805b03e23cec02a802d0c9e08741388ae3004200d432680b3049608fc7058ebf1d9e3bb422f85eb03ca3b042c984251eb902ce02d8ae300e207c479d8055005a193c10e8271004200d43268dcf1b7e378403580c680e3016c57181f11e760154016864f043a09c401080350c9a01c40598dbf1bc2182c063ceed08be37d46fc81e50b263792059c5830c1602cc79a8ebf1e7214942c98f2e8167160c20486d70db21e34996840f1dda388471185931c3501c60088dd51c263bbc4d6840880b7008401a80110c9e189c311864d00e6375474c8eb5016616c402d8eff04e20c0442c86df0ac201c477740b3802201cc74c80351d6a375406a864d0042160c32785eb081608aa039c64d006a019401085830022193c34e8699018e02cc6e7860b212237d46fc872f0bd601cc2c9879708160a9c073cde511ea103c6f440b38042193401a8065018e160c008864f0d3a1a6406a80b30c163b3c76985eb00e6164c20582a71d823b8c36b878d261a103c7628fe11d7d02ce010864d006a019406380330b06193c84893130dae54a42058859020e17ac05984091f3e3cd2063c583006a373474985250c163a9475685931d5d019606380651b9a08fc7494065848a0192063c0111baa3a6411d8eb480e700842c1864f0c9a17ac2058035002201cc6ea8e991d6a035411540738b6e160c0398dcd1d263abc29285931d4901ce06d864f0c9a1d140c58b770e3e0abc23f819d040a373c01983b880b7016c305864d0c9e004403b8e9880e3107c77c405b806a008400882470b06193c6fa8eff1d9e3ab412a80d521224d2c0c58b770e3e11fc1a04021806a0044327864d0bc625146fa8eff1d9e08fc7b2820f0816016c59e8f4f0042193c10e8ae304e238844b6875702d1016e326864f128a178c0088eff047e0ab406a8ee503d253a2010c0211d5900d6008864f0d3a193434c8225006a178c4a2940b1bea3bfc038805b1d5a0a7c122874514c61324530405b8022193c34e869903de016a038c64f04e208740088eff1d5a09cc772403580e6039c039812f020e00d40638070820f193c326840b0bd644ba063c0c70b2a060c12a40c780b2189c31185ab08563d72038c64f025e00d410e810700e6031c2ca8070818f44bc21b805880e301c42c1864f0c4e188c32685ab0bd6102c7a28f391d5e103c9d780c6825f01cc2cd85a71ec900d6039803501cf37d42ca8df8806b01cc01a8f430b2a3d1201ac10700e6160c008869d0d3200d42ca912f00b210dc07382a71d5a3f8401980c7025e3d3a01ac271020e160c32786270c4619342d585eb081604dc79c8035081e1e3c3cb932d0dc23bb40638e2308ce3aba09bc0110d3a1a6407382a71fc23abc7a88033018e04be9d7930c820f01cc0088eff0b2a3c1207ac42b1df101ce008860b1baa107402c85b70b063c142d38ef1086e10ec07980d50022039c74c824900e61b6499680f51c2600cc7af8fe11de903d636e87190022050c0a481371c6a39dc72a8f2302de12846fe40f38022182c77440e780aa4ea206cc5b90871031e12280f281673ab4008864f0d3a193434c82a700ef060c3a24071816637840208dcc80d7004412182411ba9016e44f821c803f10d4197401595860f2c55a401180b60054327864d0bd600540088071146201ac00f407180d60054313862300ee01c451b8df5003a4a0203bc01100d60054327864d27da179c00fcf431bea3b4464b801e802301ac00a864f0c9a01dc2f380111bea023e7ac814b1e2d01de038806b002a193c31386230c9a16b49c88077060237d203bc0e500f6007403b406b802a031c6dc869b0d3201ac0478bfa80d701c400a80c71b7201ac02c864f0c9a0f7c52484dd0a560c047a780b11e69031e00a80590c9e1934063841d0bd63d0a063c015017b104c02c40b3806a00cc751408f9f3e11b2038c01521d9016e00a864f0c9a0c0200fc0590d36193c34c8df5081a3cd41ef80190dd201247bf401580b60cc400f80150c9e0a042ca8f1c803f007c02d80150c9e0a0200fc015017a00c405e858300b6102c00f80b3016e031c14280071bb208ac74e401f803e02f404780710d3a016c348839d002a160c07381ad08f20ffc789864d191a39ec6ec8f0b1e1e036479440e78d3a1a441ce86270c46055421285b5025e39ec6ec8f0f1cae285c78a40bd8662016a000ce651d0a3b247928f3d1c86036415a847d0001023e02d801f0d3a1a4415d936e80e31a6c34886c880b7007c34d86910d92005402d801f0816193432785e300c20ae46fd82710b2a2ac44478071011e323407380bd1c2d039e1878315028638ec73e8ddd020e396a05ecdd913b63c2a047cf25061e3c4a038c271011e19341ae80710306388c05e8c8d1eb902f632680bd0dce1b6c4778dc91bc2117c24640bd9dda3ce2047c69b0c9a1a6422c8477191a38749a48dec80e30ae434d869d017a) (ReplayFast.packedGroup 6 0x140494e844b04fd01ce10f81a680e32d940388b65003e069c0398b4f19060b5c6a6865b1ac101ce00f835d00e613940ab407386ba365c00f835316ca01946868c8305ae0be41a682531a6e1924004406580ea363403283d700b201e4000801f00ea36340e385f700e61a140ab857d190634dc32488d516c901966cb801f00ea36347d581c716ca01942a385570ab215bc69b8c2d0c92095ca0e4065803e01d46c68d97038e2d942fb81a70afe019406180b7260a031c61682570166016470a8791011e30b405b80c316ca320c6a882eb05ae0d8c8df40c7800201d46c685f70af216dc2bf8203003e071c5b2868502ae15f464180b905ae3efc4d24065800201d46c685f70af216dc2bf8203003e071c5b2850300ca1a141a981570afa4b6c64182d7134a1ffc3a0828304fa020c129847506ea0ddc9644065985a007c03a8d8d038e0192059c0751b1a17dc2bf82031b2e007c0e38b6519fe00141438ada811f0d5c80884a51b0d01e62eb8ada80eb35bc00f807516ca075c5f0407582ca365a039cb6500e307f45f0406b82ae007a032cb6503f62f8202ec49d00b1007e0c1805d1472007c69b90991225007e0c1801f25d22f8202ed2e9003d00d61e48058802f178400b401f834e01ac01a801f00ba300c504813b18d900d6035805d00ca27e401a8b8480cb017403580711402069c51580651ae501c60d3864b037201f43ec8779079a2a02035c09d00ba08f41798a3524da022a02ec18300ba01ac51c8661066a0be456c406b80ba0d740d3801f141228ac32d8d4d00cb0b644ec405d834e007c0c1805d00ca192c0358c83163201c41ae864b003e4b9432d8c6c80e30be400f831300ea32041298c7d0a965072035c18305f201ac6c3866100e6431c038407380d601940d3835d1b0a262c32587d9105a159c41492e5106e06dc0da82d10cb61abc24183ba80d70194325818300ba069c00f82f9037201ac039928f06ba0d9c1b2831304a601d44cb8d970fb250740b88265106e18542a885530212041416e850f071501d600082f90626098c86385f906a21a1433081a106520c3443193cf1c0a040435c407383724c5400f81ae80d701ac5af8f2714b901ae0dc864b05f201ac381882d0f9e0d7418990c704a63ebc6cb866100e30cd4194406b8c961f643bc83cd15a9019600f8b93013a06e403287d90ef2531c5394065813a007c28f92b11d123d843db81e10c09017600f805d013a2e4c0bd8649177d017600f864b00ba320c0bd8d8680bb192c02e817b001e022a02ec01f001e009a010c0010415007e01083ed01be007a02dc20d042100861e392e9004227e45c2809d006b2f2c09d81a680434ba41e38021006228d411e82e51ab100c6210802d894a0162010c42100b21294068401f97c2007c61682f3147249b469b401f80420dbc6cb8be114720be41898253003e04a2010cadb16ca0fb440692b517c23e9498480050e4630b200fc10b1a6d00460b281588003000401a8f5c80030084016806b0266052c0088001085210bc79e805b1cca3cc47ab80ed019d0006000808f004100062db8021005a0004327821d027e051405580310c4e188c326894505de4ef42d8848f003e01949df805d0216016a00fc0710023008401686990d3a0004327821d008e3cec00884890266037405586230c56007a038c0010042011c79d81f10d321a74327821d0d36004424480dd19b618ac31484f706da0314164819e80cb008400080ab0c46189c8f085b0800300b4010814b00e200c4032810300d600b401080110c9e1a7432686991d523d64214842f1e7a3cc43a282a7053e03740a2813305863a14732819301da033c7ab84350002165448340718022182c77c405b80b60082035c02100221a7434c8071134601aa038d0dd004101ae010802d02963aa4018864f0c9a1d12018c02d00420514018806b005a008403c81330922188c3158435065e0b1c0d580c480d700c4282864f00b201ac89f85ce80d700b401080110c9e1934321814b1df23d642f38ed121ba160c2ca8e1d1d522e5c7644065806a01940164035806a00b2018c02d004200c402dc14b00c900c603580210d361a74081818f1da200b4010814b081601ac0b680310022193c02d8ef91d0a3d5c06d819708fe3dcc04581bf0e261c743d484ab0796267c6d083d1176101ae0168021029600b4018801100ca3be47428f5701b611fc7b9808b013a042c4348a4301ae2ec2032ce43027e008202dc02100223be4798842f0c163d6201ac14b004100c601680210d361a440a5853e805b0084327802d00b200c420b84111e163ecc7874031805a193c3268d8a805b008407980311e2d008601a80110c9e19340108583005a016c0328dd51dae3ad406a872526261b5c03a840b10b217ac77f406580b600b4010803500e6019406a806b00b2182c34c80110d3a193c10e889f03c6006c1518e2719b6160c03a86d72626400c038406b8c9e193420585eb0ff50196016869900221a743278073043a227c0f182a30c9a016c0108583006a373c30590031bea37e439785eb0b261e5c20580e680b700b401080350022193c34e864d0d32019410e82a300b602cc6e78dd100d637d42f5840b0b0627ec39787971bf2164c07340b38d32004434e864f043a227c00d82a31c4e336c32680d5049608fc76785eb00e3)) (q (ReplayFast.packedGroup 6 0x2cac057402186c2222c0348021005e060c077402f80d2222c01083df0d6a0d840ec85010a5609c41ab816d06f60c042f591511e6e00f405987170e2a1b6c996807f1e5642040658089007200bc8c48139201501fe79b8ed100fe0a5c805918911f2479a034c88b0d6a14042fc810f0ea2039c04081f7012a0cc424340158306000488d820d002900060b4815f000201a20b4cd9f1ae2352408f8db080032fc46b8864b0002005c4f28db082bf291c5f8800f1a9104ce4a78c58800336c4000837b0266367c5b38d7117e2192c8f241339b62057c09980011921057e0998171192104ce099816f02be07449df8bf1187205a46b8416f833a05bc6cf419d86f601a66488069192204ce5b98bf11b5a2d3c61c87b915d101a60998069187104ce35a8501051602ea034c33106721ad40ec850100d213b447085a106ba24c479681330a3a397a0c0c15f002d05c60b891671ae23ddc6cf41719b3e0dec5a9815f002e459c6c88d7082df128468b400195d205c48b3837b00c205bc1ae800082df05bc54b400185f22ba416c815f06a21a0c1a682531b5a002c002866303021de43ff94c70c1a06cc42f8543283a151c0004181a7fa35220b8c37b1fd205bc1bd8fe9152d05be3bb92550d56196c6b84169820606ec6a440ff8bf20d4417c821704c648ac9e080fe82ab1a140a5846b067d010e0aa80431b6105566ab8649038e29445fe810b10561ecc9698d7e80872ff4181927d00862bd20a5c5fb09fe02ca0a4c5910b3201920a2c69f1941050e5c8814318e23c9c54741438286314c0a284a118dd051663c81450d62050c62980a71722192c63a8911275a1fb40a482790425050e5c88a8f0296050c503414b8bee31d40a281c7037a2c5c3dc8c0082931f6441b9303123a518c9f990690566110425084a3033a0eea0a1c0a70216050a049cdc70406024a0a2cc7928f231da0a1cf2718e207d487783bd18020fa45a4829922664ff43f68203162e0bc441b923506a2084c63a8e7f18f10006000825c827f000414a413d80021b3209bc0011f0904ce0008dea825f00044d841218002243208cc0010bb104260008846820f00042cb4105800215f207ac00104cd03ce000903281db00046e540e7800230aa06fc0011c49037600086b881b7000467740d7800207ca06ac0011abd03460008e90819f00041cb40c7800247a205dc001236102ce000929c814700041db407f80020a6a038c001076101ae00086a480cb0004320404398ce36da013c4fb002d008600085010d6a0d542fd802100fe357c04d88e714ca08843b0401f937e016200bc01f00ca005c013804306ae1acc03585c5078e0ccc470807100d240a44418637177501ae00f802703a2007c0328017004e010c19986b311c20f1c1ab839d074601ac281820703aa3bf2035c06b002e09b402c406b8002007c0328017004e010c91e85b706661acc47083c706ae0164035807901660e8c6f580e30ac6028a059c02703a2007a021c3330d664b2c1ab83e50086051c36a839c80f3000419986b311c207447ee406b843a01ac01380650666007c35988e1078e01e4034888301c223fa03cc01700e3439c02c406b91a2019401383331d3e0f1c00f86b311c20d5c28181d51fea074401b402780d6019401392e918f5009e016801780ca01c47eb806500e217840d3806b18da009c32d801718f614347d388c910720ef426d87bb104210ca00bc065002e01c603280b309aa4b2c0358c6d00f22a4403284d5259601ac5c987e318fe15240d3865b003e08342de8939106a229c2b28b190fb61f7c2628359112a01c2059c079034e01ac0328421066a31b463d82f71522143449c8c7e80f301ac032842118f901ae03c806b00ca2f6c05980cf00d601e45ed8065177e02ec0638bdd078a176c2aa91ad1765033e1de80c780d601e45ed8065016601ac0d3807917b602ec5ee855500ca2efc53982d90bae18343ff880726da1e044198b85072a51ca05dc06b018e01e45ed8a7305b2019433085c30c1a20043fe87eb24aa033c05d8bca819f019402c81a706963ee2063c06b0e4101e60358a7324be3f543ff406b80d6019403c85b70b961a0402c407980ca01ac00f8f27018e0b2c16b8edb04062aec52e85630cea016455786810bbe01e2063c06b1faa378a047c5c100b101e65e28ad680d70194974806a80eb0d8c1f0406b80d601d4047807900b2007c0e38d0500f2007c0e38c9e811f019404780b39f460162047c4a516b901d66c081a70c96209492a8fa71ab501ae03a806b034e007c56a820912fa30a41a982f900e501ae035805900f33e8c032406b80d6175c2528ad280d7192c0e2806b034e0b5c138837b003e0b9c8f1836302ae023a035c1a704e201942db85e100b201e40358363011f129411e407985ae1cb203ad2e900c901ce10482d30c963d1a038cc7d1902300c17c83fa80cb0194a3c81a680cb2f840388d8d04462f840328d0d00e23634036875f060a18745b083cb1a6d01c60008071003e01cc0328d0d0bf21a1403a857d214501d60d3807500e201cc6cb8c8307da17e43ec8825106e1f3c0e1800529da2b6c2db8d2880eb01c400f807319060fb40328d0d042e086456d8d611a6e0fc46948059024215ba039c001185a2b6c5f083ed00e217e400f80651a1a2094a1e9335040601cc64184a11b0e) (q (ReplayFast.packedGroup 6 0xa9c41292bb02ce0012106c25104fa018413c8001277a0c041458297054e0f2c00681bf0ed60834148913c852f34744bd835a8517000414593bd169215840e04251800209f42e681ef83d205cc08f81e483bf4aa40b94099839e088c04c821083b335f40494167a9860602066c1a70216066a05cc6b503be371405c84d7066203340818f09289902e60b3826903b2017405c814b03de002a05cc26900ba076405c810b044613fc11c80cd01f20a5416a82b11f5a077c35a85410a0a203410492b50e661eec69a8251017a537a05cc26903ea08ac257805d042e033407c829505aa059c99984ff077a00d415b8059000240442fb897901724a2475093251b723faa0ecc0cd04d2022405284af03b20a5c50e41d984d2033409c80f902ce052c6e981d8852f00f499941d9833e0f8c14a40f981f208120b3c167019b1ad428081d90a82040c79584e506ae076428086b5019a00dc1c486c4819b496c06640e183ea078c1048092806f0e8c03580e1052e00da125ca9310f506fe32383ee80ef0004106800b00ed0546331815082e3092c0df85070389034e069800b02e2203434387af0f021bac0d988d50a860acc11592a903e9034e0058171027202740dc87d90ef2034a163c40b0955016620680588587104402c42c18952016215bc41900b10ad620e80588567105c02c42b18bae0162157c4df097505ae26f816a802f13bc00b42a5889a005a0b0c161002d0a3e25b801684ab13f400b424589f2005a09fc683002d048600d87708067091401940ff888a03fa08dc3af1fc5043652b8058813319244f24045852e04fa005c00b000200140228217277a0b32022c00b000200148b3880f277a17ec8d9843f252a3e6c086400b834e011410b80990016001414284450236005c25c82190ede017208dc4e30455002e149809906a2011410b85f9034e001400584a1013a048400b828f03e9002e08d825505f2002a147c54f088634ca04cc28f0d0607dc0d38fad013213e408782a48133011404c8216851f07d47d68045042e005c9d6882b0fda1f1c14742a583f6087c08d428f947e0012022c1a704ee011400b8fad13ca08aa022c42303f63eb43ec87ff0456196c972836303ee058402285b704aa1832142c5550cc602ca13bc1f5034e02749fe88371f4e08aa069cb0d02350026147800503ee3eb408d82d501a6002400082170bee49947c78fd1040616dca76829283d707ac1b1860f0c32500210ad2f10be107ce13b80fa83e3042c3ea41ef8216088a019c03311f209cc0f382148377172c02c415d8d4611a45b482a4825f44e433c915481d7027411e80eb2879005600087ef002a3462002c1f1000a1c841428318800b07bc390815d000a07cc0dd8363025d07be0f78180826706e409941ef82ba1c8429792bb03de144c90b418383063eea01cc18300710a9e0c18c0a8003060c00040438306010a151c18316b503e60c180f88537060c23d4229830608a214ac183108100fe0c1803e8523060c1e7428f83064b7a145c1831ef10a1e0c18f40850b060c7b8427f8306317213ec18305dd09e60c18bd684db060c5fa42678306471a132c183231909860c193b684bb060c97c42558306347a125c183290d09260c18874848f060c45b424383062602120c183139508e60c18d2a8467060c612422f830635a2115c18317a9089e0c18c08844b060c6454223830633ca110c183167d085e0c18bb88423060c680420f8306316a105c1831a25081e0c18956840b060c4f041ff830629020fec18313e507ee0c18b9a83ef060c5c541f583062f1a0f9c183192907c60c18d5283df060c6bd41e983062b920f2c18315e9078e0c18b4a83bb060c5b641db83062c8a0ebc183170107560c18c98839f060c69041cd830631020e2c1831afd06fe0c18da8837b060c6ab41bb830630f20dac183183106be0c18b0e835b060c60f41ab830623f20d3c18317f906860c18a0c833f060c502419d83062a1a0cdc18314a106660c18ab482ff060c5ac417383062b3a0b8c183160505be0c18a6682bb060c6db4139830627f208dc18314f503ee0c18a98814b060c519409383062b0a044c183144d00160c18d530306029461e8005149a192440692b5011100163908183000a00846d280a5187a192c4068687256a1dac0498e50814b060c1b782f901f6005c00283551b6e0cc40528d7b1416400432d86630652046c43540fb8e42060c09c8183000a0d542fc81211b4a394400285f9000a05749e0826306de0d5419880fb04323dac1ee9235067505760c1815d0e423dc48778c3c82bb060c6a98649187a0574002872102d3203441292b5266a024a0aec183000a00847288da482730574000400583061c845be8005027230f20afc18302b2293c000400583060d3c5be836f0662342433180050e422bc43258fa482bb3c9c578413987c62bc2097c18304b230f2078c5f707aa0662077c3490581039e05582268197057400b40b38d0a0be403240af82fe01aa04dced1192e05ca044d4d30e410206097801680ff13dc00b406983b61cea01ec3c500b100be34486c506ae00f40e88069013618d4345802126b24bcc0178ed10842348c1988e9f1f320054786402fa5e64d64341802f029a03c419b8183108901a6345868514ca1d8201ec1d103361a243624039983e43bc5e3402f8d06) (ReplayFast.packedGroup 6 0x65c149865b077617742aa80cb02a6091a01fc00904f202a405381db041e089c32487d9106e07eca1e8203007e17e4250805d044a3474929850520c501ce1ac85b715ce151c12d9431019500260048139001207ec06e822680130024325807302b205541a9813d000901ce004864b01521a1c3c086eb03661d2416b882906c609c403a825d036a01cc09683bd007a067414d82091f4a040c141829301060364a2a412d85ae20a41b1812d04be1ecc32586870ebe05da039c001054606fa004c27100e602a42fe80050d4200240aa8fad027b0be434387d9101e23543c0828b106e1fb42db86eb040639fc0d9815105250026138800880e701cc0fb81f5117e1e0400640a99f5a02a409e8169001504f600280a9027a050c0a281d703b60a240bf4145800a1ee4004414381f607940f5816e815304f40d68227028606bc054814500c1052e32d86a90a2e09bc3d082c6828b33fc50f82b1033902a609e82270c922354149813d0151050e0e38001027a07dc793819c827b057c0394139800a01cc0af820f0286138c0c04133813a3eb409c81b9052d047608e80a5023e066a096c2090339048625f9427088d04760858132821f083c9c98779041a20ca06fc39f255200041de80de820306ec30d40df997200141b4829281bb0f8c07d40d98d42063a054c5c30339023e05b80b506ae056c462406587be17ec19a8b690032198434686a30a06009c0ae8469028a023c5588064811f0f7c2fd83c7207e048494540659c96493c06f87611012240a011c3351bb601947fd8023011e4842011cc890d2a1a4c19a80a90cc236e415b80232411019664486950d260cd40548ddb0cc2023c15a8ff31b720acc7f88023a50a0eac976848f00460364239804f105e138494c85550202019206cceb310c60f7a047c2c3017a3fea025c059056e3fca00ac3c7011e012c0478663078e072c00a836f05f20cc44048329024a240a047c331078e0dbc9e084a70396502c4938325000e0494481801513a627b41cc90bd025a283c07c404b8132198c9e089d304060044131836f05f20d4441186bd06620ca40928903011e086400082510095023e2c2828f0279005604c8685011e091408780050172052c9e082530002152c7d780150fe6037413e408f85f2002c0a780050022023c06c800120a6026206cc5f9246a494c1de802d03fe0704045408f800a02641bd835104e20a4c2a78659023a036400081a50b6e023ca3e94a102c210f20d2c5f90c961834165829f04a6072206cc2930a9e196408e833907f603643ef87eb057a4084a1b860d114e0ab48568dd70e9d053e00580110c9620343d780cc81bb1f7c3d792d302e608442e6877c819b06f40e280cd25a5026606e80010132251c3ef80050a96002c45381e481330374000800505f2026208ec7ff0ffa1fc492a82148133152c323835104e20ce4005880f104a1f6440691b31ace1fb492a8779256a094c10a83130c32196c1ae83050286090c35788290702079c24182dd0131037600580110c9600143ec88250ffe20dc3e7811d033606840e1829301ba099c512411d800a053c32587d9106e20943e7880d256a1ffc3f482f906a2042c9368b49038245744dc861d0c32080c02083bd042a48d4a5081d504820a4c2db94630b1a2eac22783a7023903762aa86850bf2198c14280ff05f253b445d810101b9053e07f80050022192c2fc86850112029c0de87d9104a1de441b87cf03860a4c2aa866301260c9c69494c7079a16dc15881b30116069426b83b505ea16140a741d381fa43bc0714171851e01fa0b2c1a71f5a14147f2822a82af067c08581ac80eb09547d688252576059403a817100ea3eb40b2869f00e609540d680a7037a0d8c0ab41718dca001203acfad0d0e1e0441293350d3e01cc2818217036a083c0e7943d05e61a8c34f833d106601d4139822082af4cac30b815682cb14040b8825482af49c40024105802201cc0ab869303a501ce039864903020414871843f16d64eca082c0110d0a055c0828005030201cc258864904f20d4c844820f02ca085a145c2d70f021d241454297834e02748f2822a851743ac924415980220564000415f8d2600440af4279830200440eb8c8702fd07a61a6818104a62d320e5c011169d06fe1e581be82cb0be432482d727ca0d741a682531bfe00040b281c985263f44002416585ae15548074073812606f400881e3030201cc14981cb0ffa49548348513047101ce0498073056200440f18fad1f1d01ce3428155020a029c00881e301260d4c03082f528aa0f6c17f807303e9056e0e4881e82ab00440ab4099832e1dd2008c0050016056c0aa835d03020044010809916de075204cc18102b612cc13c80010c8e422404c815506ba1bba0adc15506ba06040088021038a050c3aa86ef0421055617c831304a609e40008d670009010e32d81728023060400881e904f200042e6804302ca0012021c0430022082c0b884e70009004613c800109e20044021828b000900460ad804304f200041a9829701e61adc002836f02aa06ec008429785f2142411193eb0f8a1f1c3f6883d000a3ebc9e486ae8517110c9a68f4d045d010e0c0804304f2000400281cf1a1e06f213cc181000a071c00580990886192c522420d841e0b640cc416780020184180864704fa0944145820d052e)))) (q (q (ReplayFast.packedGroup 6 0x45f7802d000200fc01d8269158e49a4045403f8002270c5f78021007e013401680b900a2018607b808a809b3c9c028403f80022fbc016803f04d2022a01fc31900a100ee05c802111ba014201bc56b064d00860e88020805f196432d821280430004034802100c200bc1ef8575247900be00083570d660e8c0348021009a018464b839d02da4b2c020802f02560f1c951402f8002007c6dc86b3201a00bc7438e7508e2389a017c77b005e0adc905402f9f623fc47ba8fa100c600ec0c98e488043000401f83570d6600bc0108189006d00860008067007e0d5c359839d00e6040c03a800100c201a401f802106ae1acc1ce835d00a21d9407e4075878e0002039c18f029a09ec1f5406780020d5c35983a3007e0b8c030839d25960504768807b031e226c1a483ea807f00043598357073a0e8c15d92dd00020184034803f07be0d5c35983a327020e7497f816d00a209a40d8801f00e636e4425877b08c601dc03380b122fd00fe01f800106ae1acc1d18ed5138600040308069254e0f1c91e8fc102d601d201fc001138600041ab86b307464e04030803e80ef3fe47e28fb100c63dd40cb8e6080d3000421080010d660d5c1ce83a3057601a4134826b01e62edc281938105d23b540478091022a04dc0b5821d247a17942938cd900560a940b8407580021acc0404073843a45ec89b8e2b240d01a603c800080a30004210805080c310840004051800209a4016809c80873e2405e90b8808348f4000403f880e007a01cd20b00b2484a00ac405003d0046000865f0bb60b6c2df87d0801b000432f80a3055e041a004cf09093e0532002c0bf25990006000822b03ea002400280b924d1001613b80018022000400281570071000600480150002192c9cb800c8003000404982d504e2038400881ad0c9600249c2926480030004002864b0012097c40787b30dea00fc07c8209270a4f7201fcf9304124b4c0b9400184e20002008c64b05e60044343875f060e001400480b903050046325800510561ecc179803f0022047c93680a4807f00140664011811204ec11c400d800a078c14a92d302fd001601f800900420184008943d00ee071c03480050416073c08f8210800b002401f802100c20044a1e8077038e01a4325882b0f66080c41282f300820cc402e84a1000a014411782930a9e0032020c1c501be00f495440118086040c004803f004200440e893bf008101a604584a10445018601f8009004207bc0494043807e004401cc319007100fe004800102aa041413c80b9007e0ac41048450807f024c9348172800300fc002864b001202e44128043266a0184793800100d206bc7d28f8f05260ac467f804080d3192c00480b90fb220dc3dc81dd1f4e05fa030c16f06860672021c1d703ca0f8c0e64041847a12840da403f9f5a0a6a006c649095e196c365400b806a0402004c00d001600240d081fb04c21924343875f01f60a64a6981db0132089a005c009001a002c01f8649034e07dc00487d9106e0d8c357850501a500fe32480050d0e1dac3af803f0082534c0e640418c921a1c3af810b0616203c3f6871100860d8c1b281ab24da07048ae89b90252187402085ef074e086c39e93d32635010e32492e50c3249b201fc19b28a6067a005c09904da0034324800910561ecc3ec88370ffe002c30685b70086018401f819b014a081450e8fa719fe199413f403f801a192404c87d90ffe20dc030882b0f6609b430680430b6e1de4005803f039e081c10881991f4e2a5ca638365036e052a030c09900c1010e15982b103bd00fe04c80090cca36bc1018b49026500360058005001206f40538089044601f404c81e3012607640008fad11aa05ec2db82b10cca022a005c00b014e06f403e809903c60b5c00480891f5a038480f400b8012002c01f800d008619243ec877900d208cc32d859d065a08f4282829100ba531c26b837e80d32a5c0ce4043801a0024005864901321f6441b80430d56196c9f2817e8087003400280090016192440687af256a00fc1b3836500121924021816501a5010e04c84590012010c25782291ef60292021c009275a1fb432487d90ef2010c08e84a3092a1bac034810b04920f4a034c4c1060e187495740438012091c0fe82871ef63e4c260915d137204a404293d3078201a2006c03f0012089c0d0809903b600343a481f303f500fe004800b0c92203495a803f0342534c0fd403f8fb220dc1b1821f00861aaa005c649000a07540cd800d0ebe00fc0e6807303ae534c005407385ae095c2c5403f8132075c0438f7b034d0026054800903aa06f40e78649007e075c00293e506ba01cc0e6835305f207a2039c03f03ae0ce40a281e4807f099404c81cd034e43bc081943d040607541ac8075001a1e04324882525760e140d9818f012a0014a6180cb007e00043048ae70b6e027a01fc31703c900260028fad007e002413c80a900e6085c26881b480e701cc0008167059901ce004827900e601f60fa81ad04ba0962039cfad007e002413c80a900e6085c0da810f28a501ce41293350f9e01f4039836323224b92039c00d0ebe1e0413c816d03ee06ac0d7807304060c140ce861d298e2a5c2f7819506ca110425084a307a501f69d686d304f2183425084950946017416882d9033a209492a836300fa355497287550d5e) (ReplayFast.packedGroup 6 0x26ca5d811305bd006e01d80090256026c0148043003e04c40938ddb0092149c00d82f9004a033c027805d005500960148ddb0076026c00f804900360be400481270a4e04ac02181310046019c00a845901e600f401593a308d2046405d806b0abe02040f68607068e3ff405e917d239200cc8ea401b8012049c293803b0256026c0148043003e04c4092801500361164012802b030a013c1d48026805700ec04d802301fa00ac05e8ff900c63fb47ba402ba41e41c42968fec804f3c240b5850300fd009601d809b0052008c00a8009003e049c00d812501e20f742b58025004e0c6c05382010055009e01d809b003e01247c193ca804b00a401d809b003e0054004812700360f740788131024a0aac118947b01223c2200dcddb0076026c02494bb01c60b7c00d831d281647fc11b80cf230e0ae40278209053a0174051401b800e3e2c05c918704763ff2004c03b013600a40118ddb003600940138407003e0f7c2b88031254e053401d809b0046019c6ed800902fa02ba018c03b0136040c0e940278186041407c40258076026c0148023007a009400f810d080e101441380f70299009601d809b0052008c01e801b00ce376c0248025029a00dc281806b031a00ec04d8029004600f40248ddb003600940a6803702da014c9768459002a51141d684e1065202940828e3d00ee02f490940258076026c0128f830bc90096024832b06520b1406f401b870600ec04d80290046019c6ed801500920be4054810906560ca4256801f0096502c9d8835d251a01c4a5d85710036009452780ff055e009c018934f010212f40a687b10f6a06cc9ce87ed0f0211cc0ba8381087e01e4a31806c8053005401d809b009204d4768838300721a1417c880901520cac19491bd279a502c9d8947b004a00a407282af0302015401380731cf21ba42fb8067068a01aa039c11108dd015614e803b0136034a01cc03b026a050404d8ed1028e00540248039019a0ca49e6940b0c720bec20380f908ca470405a80bf02ea4b1402c805500ea1284039405582c6270201cc03b013602c49628105080e38f401c40158076026c024801500aa04d403d80ab0706045419280b30161015608e82030076026c0248ddb004615b4229808f080e042406180c105f201540448ddb0092042417c88491e11023e01d809b004604742ba801e80ab012408a80f90166021a023c049011e00ea00ac03b0136007402380550029023e098808e823b00ec04d8e270092039c2f28022822b46f49fd8b88822708dc7c540fb8076026c00f40e9894e3c6a02cc48100b2044a069c05d02ea028e0168b38812b449400f4083837207c2026ca7114ee12bc026407d882a475201dd21b1282028c0418593241a00ec06980e501d100ee4a080a30b2648342ca8007012a01f434b8693010616dc07d858323b203a47888ed1007641d45cb9180822747e48e9837d226d03a605e8ff6811f0cac19282f901bd00c604780311452288c40e805a8123071c048808101d103f62db8113000302f4000408981c650f407e4037904e00dc7f1403d8bee179201ac08f006a00f40444001825e0002089c9b50001008e011800080cb01940004021804205e2087c02110ed042e3d58000820f09d4000410580423542077c02101dd04060108ab081f719f400040f983f2000207bc02103c1038601087b681bf00840d140dd80420c4206cc021111d034e0108122819b4ca400040cb8042214205cc021103102c601092e6815351cc00040a780424cea052c021259d028e6e08000813f0084402409b89b6000204cc4d90001025632f80008127008454a408f8042029a044c02118a9021e0108378810b176c00040838bbe0002040c02105cd01f633f800080f3008458f407580422c6a039c021162501b60108b2080cf19cc000405b8062275a028c3350001013601a9332809319840004041800202ac01185db0b362da400f403f82c602340248019251a1a8429e94448077026c10e400f958a29f40078ad113c612bc01d800115d64ccc9dd83bd006a2adc26d8f21004208740c5824d05ce45da01dc021000212bc4f18a9b14fa192c01d8ab70bee071c534824d1ed24ccc343880f27ca040c1de87810e921fb41ae8e05070a2bbc0d9840315e62a2201dc001095e4ccc7d1803c80630084000803b014e00fc9748335011600c41e687771e4e49540168fa305ee352c1848d448063000401080a725d2022c0dc802d00024ba404583351f460bdc55f8ac11de600c201fc0210002029c53792e9011606e4a63878100da2f0c7d1802c80772ae40008bbd00764ba4045403b8042192c05382a1079900c601080a717922b1402d94c8804300041998001004209a401f80310076022c25783c7024100fe000802104d200c45634021800201340208421005a00040288021078e09a4210803f0c96022c11e84472376106c3ae813f007a1ecc25f84af042633e47d285f7004e462c5a8402180020f1c13480210062022c0898a2c809b0004033804d06aa10841588269007e0084028864b0d6600c4521802f051900c6018800080cf0004210826900a2042c034404d80021084134803f00420144033810b009a192c0168fa5147901a6016808a80cf00041348031011501360008269007e00844f389ef13d227ac22489f4808300fc1408040807f)) (q (ReplayFast.packedGroup 5 0x26c008802300120214003859b029a003402140078076026c003823b002602f415b801508024a14713917a802b00ec04d80fb16d245f2009c007047e04047c58b69056e474a006c03b0136002400880230b3600340808041017a01f2006c0090076026c0088023063a166c09380850a4e001601d809b1bb6012400e40038022376c00480490076026c0118085000a000c08b800d00263f8c08d8de70ab6031c08780da802700ec09580090136004401180851bb6012400f859b09862e2406b81a9000e017c00493370022160c04380dd05523f1c7c5822d08fe003c9a5801505820afa006c03b000a000c09580090136004401180cd0b36007c01d80050006026c08183bd23da01a2002c0090076026c0088023010a019c6ed8131000a03342d294850b3602a400f83df01aa0032002c0090076026c0088023010a004c1ef8004802700ec004809b0022008c04280671bb60354079800d805a03aa002c0090076026c0088023010a012400f82df0b36163c02382bb19f6389c7c540038076026c00880231bb60024024814d024a001418d8003003e003407681810209000e008814d000a0c7c003803b0636002404d8023010a16ec03385b71bb601241ef8b6901a211649df80f3012e020408280a500064a140154005802205340928127001200ec04d8023010a019c6ed8049002606240c3806b049e007c6dc859b0b1e236c4c9816b00fe00144668dbd0189004e008814d001200ec04d8023010a004c1258a9307be4a8c22c86a1288a2fec28a802b0085004e0a6803b0136008c024801b0026007c040859b06b2236c951401b8076053409281270136008c04280670a064efc04680f3043a1a840b5805708ea0a947734013829a00ec04d8023010a012400f82df0b363e2c46d80c90439004600480490076009c0148011026a05040a38ed1004a00fc0568e010216004c01785910b3608d401880ef00b2169401a80f504e2006a018c29d01a500be00480270052004401d81350282051c0098ed1007e009402482fd019a4cdc95680ef06b2034a014c09b0075009e01d809b00120044016809d0116002c03083188023041c0558010804b032c06c82bb0199004e024803b1c4e039a001d0b30006004c850401d803e0f7c0688459009e00aa00dd0fd216e41bc7a49136802b144428c8ac6801300ec04d80290046376c00a80490012101c037840502122fa42f282f9003a02dc061803b01360fcc07881010c66028406940098052005400d80090a0a124408080e90322003c017832c8013006c061803b001204ac04d80290086007c09880150202009422c802b2746129c24940258076) (q (ReplayFast.packedGroup 3 0x26401d40018076002400880030136008c0428001001e016c005804d15922774049808315bd0006004803b0136004401180030002038404f80470b2a01040c84001801200ec04d8011004602140028fb1000e166c0004005801a002401d809b0022008c00285931ff90016024800d000a0bf4004803b01360044011808500ce000c6ed809501f605347c48b6907be049c7c5845902020204022852700550016004803b0136004401180850006376c024859b008203ec7e2801907be008489285fb00ca05347c4831d000a052408c8935002d0036004803b0136004401180850006001c2cd800d104e3f8c00f400d8076) (ReplayFast.packedGroup 0 0x510002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34364 : (runProg 6 (evenMask 217) (s34364,get4 s34364 0) p34364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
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
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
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
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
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
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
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
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h54 h55 h56 h61 h64 h76 h77 h84 h90 h91 h106 h107 h117 h120 h127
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
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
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
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s34364 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R Z6852 u44 44),(R u1 Z4 1)⟩,⟨Z859,Z4971,(R Z7741 u28 28),Z859⟩,⟨(R Z1813 u107 107),(R Z5512 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6032,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4123 u84 84),Z7014,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5107 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5628 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3121,Z6318,Z3121,Z3121⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4415,(R (R Z7253 u28 28) u44 44),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1280 121),(R (R Z5204 u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2390 126),(R Z5723 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,Z6528,Z3427,Z3427⟩⟩,⟨⟨(R u77 Z683 77),(R Z4613 u107 107),(R (R Z7527 u28 28) u44 44),(R u77 Z683 77)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5312 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2612,Z5817,Z2612,Z2612⟩,⟨Z3619,Z6731,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,Z6886,(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5010,(R (R Z7768 u28 28) u55 55),(R (R Z914 u84 84) u90 90)⟩,⟨Z1847,(R Z5552 u107 107),Z1847,Z1847⟩,⟨(R (R u57 Z2948 57) u61 61),Z6094,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4183 u84 84),(R Z7085 u28 28),(R Z296 u69 69)⟩,⟨Z1125,(R (R Z5129 u84 84) u107 107),Z1125,Z1125⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5657,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3208 126),Z6368,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4450,(R Z7292 u55 55),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1386 91),(R Z5243 u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2449 u107 107),(R Z5752 u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3489,Z6576,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z736 71),Z4650,(R Z7591 u28 28),(R u71 Z736 71)⟩,⟨Z1657,(R (R Z5354 u90 90) u107 107),Z1657,Z1657⟩,⟨Z2655,(R Z5842 u127 127),Z2655,Z2655⟩,⟨Z3689,(R Z6754 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3903 u84 84),Z6911,(R u1 Z45 1)⟩,⟨Z977,Z5040,(R Z7849 u44 44),Z977⟩,⟨Z1874,(R Z5586 u127 127),Z1874,Z1874⟩,⟨(R u121 Z2964 121),Z6148,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4259 u90 90),Z7145,(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z5152 u84 84) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u46 46),(R Z5675 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3322,Z6422,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z587 76),(R Z4498 u117 117),(R Z7451 u28 28),(R u76 Z587 76)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),(R Z5267 u127 127),(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨(R Z2504 u104 104),(R Z5772 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3528,Z6644,Z3528,Z3528⟩⟩,⟨⟨(R Z781 u12 12),(R Z4706 u127 127),Z7636,(R Z781 u12 12)⟩,⟨Z1717,(R (R Z5375 u90 90) u106 106),Z1717,Z1717⟩,⟨(R u56 Z2672 56),Z5956,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3735,Z6793,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4083 u106 106),Z6979,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5067 u84 84),Z1047,Z1047⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5610 u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6208,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4310 u90 90) u127 127),(R Z7205 u28 28),(R u71 Z363 71)⟩,⟨Z1210,(R Z5173 u84 84),Z1210,Z1210⟩,⟨Z2306,Z5700,Z2306,Z2306⟩,⟨Z3359,Z6482,Z3359,Z3359⟩⟩,⟨⟨(R u77 Z644 77),(R Z4562 u106 106),(R (R Z7485 u44 44) u55 55),(R u77 Z644 77)⟩,⟨Z1556,Z5287,Z1556,Z1556⟩,⟨Z2576,(R Z5794 u107 107),Z2576,Z2576⟩,⟨Z3589,(R Z6705 u55 55),Z3589,Z3589⟩⟩,⟨⟨Z808,(R Z4919 u84 84),Z7698,Z808⟩,⟨(R Z1760 u106 106),(R Z5395 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2706,Z5998,Z2706,Z2706⟩,⟨Z3780,Z6816,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R Z6859 u44 44),(R u1 Z12 1)⟩,⟨Z875,Z4983,(R Z7746 u28 28),Z875⟩,⟨(R Z1817 u107 107),Z5519,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6048,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z268,(R Z4135 u84 84),Z7020,Z268⟩,⟨Z1105,(R (R Z5114 u84 84) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5634 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3195 126),Z6337,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z457,Z4427,(R Z7261 u44 44),Z457⟩,⟨(R Z1312 u28 28),Z5223,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2404,Z5727,Z2404,Z2404⟩,⟨Z3452,(R Z6536 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u77 Z687 77),(R (R Z4619 u107 107) u127 127),Z7544,(R u77 Z687 77)⟩,⟨Z1637,(R (R Z5336 u90 90) u117 117),Z1637,Z1637⟩,⟨Z2629,(R Z5822 u127 127),Z2629,Z2629⟩,⟨Z3635,(R Z6738 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z6890,(R u65 Z33 65)⟩,⟨Z940,(R (R Z5020 u106 106) u127 127),(R (R Z7793 u44 44) u55 55),Z940⟩,⟨Z1854,Z5560,Z1854,Z1854⟩,⟨(R u121 Z2952 121),Z6114,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R Z7097 u28 28),(R u7 Z309 7)⟩,⟨Z1129,(R Z5136 u84 84),Z1129,Z1129⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5662 u127 127),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z6386 u44 44),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4467 u127 127),Z7409,(R u76 Z574 76)⟩,⟨(R u91 Z1390 91),(R Z5249 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3501,Z6592,Z3501,Z3501⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z4666,(R (R Z7596 u28 28) u55 55),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u1 Z1672 1),(R Z5358 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z5852 u127 127),Z2659,Z2659⟩,⟨Z3696,Z6762,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R Z6949 u28 28),(R u65 Z65 65)⟩,⟨Z986,(R Z5047 u117 117),Z986,Z986⟩,⟨Z1894,Z5593,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6168 u55 55),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4274 u90 90) u106 106),(R Z7154 u44 44),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2206,Z5680,Z2206,Z2206⟩,⟨Z3326,(R Z6434 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z591 76),(R Z4511 u127 127),(R Z7457 u44 44),(R u76 Z591 76)⟩,⟨(R u77 Z1487 77),(R (R Z5273 u106 106) u117 117),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u57 Z2509 57),(R Z5777 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z6660 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z787,(R (R Z4719 u117 117) u127 127),(R Z7645 u28 28),Z787⟩,⟨Z1726,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1726,Z1726⟩,⟨(R u56 Z2677 56),Z5970,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3741,(R Z6802 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4093,Z6985,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5072 u84 84) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1968,(R Z5615 u106 106),Z1968,Z1968⟩,⟨(R (R Z3093 u28 28) u64 64),Z6224,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),Z4375,(R Z7217 u28 28),(R Z386 u104 104)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5181 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R Z5707 u127 127),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3378,(R Z6494 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z4582 u106 106),Z7499,(R u77 (R Z650 u69 69) 77)⟩,⟨(R Z1574 u27 27),Z5292,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2586 u54 54),(R Z5800 u107 107),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3595,Z6713,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),(R Z4928 u107 107),Z7712,(R u1 Z823 1)⟩,⟨(R Z1764 u106 106),(R (R Z5399 u90 90) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6006,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3786,Z6831,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,Z6867,(R u1 Z16 1)⟩,⟨Z884,Z4991,(R Z7752 u28 28),Z884⟩,⟨(R u40 Z1824 40),(R Z5528 u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z2935 57),Z6056,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z288,(R Z4147 u84 84),(R Z7031 u44 44),Z288⟩,⟨Z1114,(R Z5119 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5641,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z6348 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4433 u107 107),(R Z7271 u55 55),(R Z462 u12 12)⟩,⟨(R u91 Z1373 91),Z5235,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2411,(R Z5734 u117 117),Z2411,Z2411⟩,⟨Z3458,(R (R Z6553 u28 28) u44 44),Z3458,Z3458⟩⟩,⟨⟨Z705,Z4627,(R Z7566 u55 55),Z705⟩,⟨Z1646,(R (R Z5343 u90 90) u107 107),Z1646,Z1646⟩,⟨Z2643,(R Z5828 u117 117),Z2643,Z2643⟩,⟨Z3645,Z6742,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z6894,(R u1 Z37 1)⟩,⟨(R u91 Z954 91),(R (R Z5025 u107 107) u117 117),(R Z7802 u55 55),(R u91 Z954 91)⟩,⟨Z1864,Z5567,Z1864,Z1864⟩,⟨(R u121 Z2956 121),Z6122,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4227,Z7115,(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5141 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z5666 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),(R Z6400 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4477 u107 107),Z7427,(R u76 Z579 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5253,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2481,(R Z5762 u106 106),Z2481,Z2481⟩,⟨Z3509,(R Z6614 u44 44),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R Z4678 u117 117),Z7612,(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5363 u90 90) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,(R Z5862 u127 127),Z2663,Z2663⟩,⟨Z3712,(R Z6783 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4058 u90 90),(R Z6961 u28 28),(R u65 Z69 65)⟩,⟨(R Z996 u28 28),(R Z5056 u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5598 u106 106),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z3018,Z6184,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R Z4282 u90 90),(R Z7167 u44 44),(R u7 Z339 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2210 u44 44),Z5687,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z6444,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z595 76),Z4527,Z7466,(R u76 Z595 76)⟩,⟨(R u126 Z1535 126),(R Z5278 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2524 57),(R (R Z5782 u106 106) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3548,(R Z6670 u55 55),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z796 76),(R Z4904 u84 84),(R (R Z7684 u44 44) u55 55),(R u76 Z796 76)⟩,⟨Z1736,(R (R Z5385 u90 90) u107 107),Z1736,Z1736⟩,⟨Z2681,Z5982,Z2681,Z2681⟩,⟨Z3758,Z6807,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z164,Z4102,(R Z6994 u28 28),Z164⟩,⟨Z1076,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1076,Z1076⟩,⟨(R Z1973 u104 104),(R Z5619 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3105,Z6294,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z401 1),(R Z4387 u107 107),(R Z7237 u55 55),(R u1 Z401 1)⟩,⟨Z1235,(R (R Z5188 u84 84) u117 117),Z1235,Z1235⟩,⟨(R u77 Z2334 77),(R (R Z5713 u106 106) u117 117),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3386,Z6506,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R Z4590 u107 107),Z7510,(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R u91 Z1584 91),Z5298,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2598,(R Z5805 u107 107),Z2598,Z2598⟩,⟨Z3610,Z6718,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),(R Z4933 u117 117),(R Z7727 u44 44),(R u65 Z843 65)⟩,⟨Z1779,(R Z5406 u90 90),Z1779,Z1779⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6018,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3803,(R Z6840 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z6879 u44 44),(R u65 Z21 65)⟩,⟨Z909,Z5000,(R (R Z7764 u28 28) u44 44),Z909⟩,⟨(R u40 Z1831 40),Z5540,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2941 57),Z6068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,(R Z4170 u84 84),Z7075,Z292⟩,⟨Z1119,(R Z5125 u84 84),Z1119,Z1119⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5652 u127 127),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u126 Z3204 126),Z6358,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4442,(R Z7277 u55 55),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1378 91),Z5239,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2420,(R Z5742 u127 127),Z2420,Z2420⟩,⟨Z3472,(R Z6564 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),Z4643,Z7586,(R u7 Z722 7)⟩,⟨Z1653,(R (R Z5348 u90 90) u117 117),Z1653,Z1653⟩,⟨Z2648,(R (R Z5834 u117 117) u127 127),Z2648,Z2648⟩,⟨Z3661,Z6749,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,Z6899,(R u1 Z41 1)⟩,⟨Z971,Z5034,(R Z7828 u44 44),Z971⟩,⟨Z1868,Z5575,Z1868,Z1868⟩,⟨(R u121 Z2960 121),(R Z6132 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R Z7130 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R (R Z5671 u106 106) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z6410 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z583 76),Z4486,(R Z7446 u28 28),(R u76 Z583 76)⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨Z2499,(R (R Z5767 u106 106) u127 127),Z2499,Z2499⟩,⟨Z3519,(R Z6626 u55 55),Z3519,Z3519⟩⟩,⟨⟨Z774,(R Z4690 u127 127),(R (R Z7629 u44 44) u55 55),Z774⟩,⟨(R u65 Z1703 65),(R Z5371 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2667 56),Z5874,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3718,(R Z6789 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,Z4074,Z6973,Z88⟩,⟨Z1038,(R (R Z5063 u84 84) u106 106),Z1038,Z1038⟩,⟨Z1924,(R Z5604 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3029 57),(R Z6196 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4294 u90 90),Z7195,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u56 Z1200 56),(R (R Z5168 u84 84) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u76 Z2287 76),(R Z5692 u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3352,Z6452,Z3352,Z3352⟩⟩,⟨⟨(R u77 Z628 77),(R Z4551 u127 127),Z7472,(R u77 Z628 77)⟩,⟨(R u126 Z1546 126),(R Z5283 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),(R Z5789 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z6694 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z800,(R Z4913 u84 84),(R (R Z7693 u28 28) u44 44),Z800⟩,⟨Z1751,(R Z5390 u90 90),Z1751,Z1751⟩,⟨Z2686,(R Z5990 u28 28),Z2686,Z2686⟩,⟨Z3763,Z6811,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4115,(R (R Z7000 u28 28) u55 55),(R u76 Z185 76)⟩,⟨Z1088,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1088,Z1088⟩,⟨Z1977,(R (R Z5624 u107 107) u127 127),Z1977,Z1977⟩,⟨Z3117,Z6308,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z422 65),Z4402,(R Z7247 u55 55),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5196 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2377 126),(R Z5718 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,(R Z6518 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u77 Z679 77),(R Z4598 u107 107),Z7520,(R u77 Z679 77)⟩,⟨(R Z1603 u127 127),Z5305,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2607,(R (R Z5810 u107 107) u127 127),Z2607,Z2607⟩,⟨Z3615,Z6724,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R Z4944 u90 90),(R Z7733 u28 28),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5413 u90 90) u117 117),Z1790,Z1790⟩,⟨(R u126 Z2816 126),(R Z6026 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3809,(R Z6845 u28 28),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z6853,(R u1 Z5 1)⟩,⟨Z864,Z4972,(R Z7742 u28 28),Z864⟩,⟨Z1814,Z5513,Z1814,Z1814⟩,⟨(R (R Z2874 u117 117) u120 120),Z6042,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4126 u84 84) u90 90),(R Z7015 u55 55),Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5108 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5630,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6322,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,(R Z4418 u127 127),(R Z7254 u28 28),Z440⟩,⟨Z1296,(R Z5206 u90 90),Z1296,Z1296⟩,⟨(R u126 Z2394 126),(R (R Z5724 u107 107) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,(R Z6529 u55 55),Z3428,Z3428⟩⟩,⟨⟨(R u77 Z684 77),(R Z4614 u107 107),(R Z7528 u28 28),(R u77 Z684 77)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5328 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,Z5818,Z2613,Z2613⟩,⟨Z3620,Z6734,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,Z6887,(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5016 u106 106),(R Z7778 u44 44),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5554 u107 107),Z1848,Z1848⟩,⟨(R u121 Z2949 121),(R Z6098 u55 55),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4186 u84 84) u127 127),Z7088,(R u7 Z302 7)⟩,⟨Z1126,(R Z5130 u84 84),Z1126,Z1126⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5658,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u126 Z3209 126),Z6370,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4455 u117 117),(R Z7401 u28 28),(R Z519 u27 27)⟩,⟨(R u91 Z1387 91),Z5245,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5753 u106 106) u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3495,Z6580,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z739 71),Z4654,(R (R Z7593 u28 28) u44 44),(R u71 Z739 71)⟩,⟨Z1658,(R Z5355 u90 90),Z1658,Z1658⟩,⟨Z2656,Z5845,Z2656,Z2656⟩,⟨Z3690,Z6756,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3923,(R Z6916 u55 55),(R u65 Z62 65)⟩,⟨Z980,(R Z5041 u127 127),(R (R Z7850 u44 44) u55 55),Z980⟩,⟨Z1879,Z5587,Z1879,Z1879⟩,⟨Z2965,(R Z6154 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),(R Z4263 u90 90),(R Z7148 u44 44),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5155 u84 84) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5676 u107 107) u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3323,Z6424,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z588 76),(R Z4499 u117 117),(R (R Z7452 u28 28) u55 55),(R u76 Z588 76)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R Z5268 u106 106) u107 107),(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨(R Z2505 u104 104),(R (R Z5773 u106 106) u127 127),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3530,Z6646,Z3530,Z3530⟩⟩,⟨⟨(R Z783 u12 12),(R Z4714 u117 117),Z7637,(R Z783 u12 12)⟩,⟨Z1718,(R (R Z5376 u90 90) u106 106),Z1718,Z1718⟩,⟨(R u56 Z2673 56),Z5960,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3737,Z6795,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4086 u107 107),Z6980,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z5068 u84 84),Z1054,Z1054⟩,⟨Z1955,(R Z5611 u106 106),Z1955,Z1955⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6212,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4311 u90 90) u127 127),Z7208,(R u71 Z365 71)⟩,⟨Z1222,(R (R Z5174 u84 84) u117 117),Z1222,Z1222⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5701 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,Z6484,Z3372,Z3372⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z4567 u106 106),Z7490,(R u77 (R Z646 u69 69) 77)⟩,⟨Z1557,(R Z5288 u117 117),Z1557,Z1557⟩,⟨(R Z2581 u54 54),(R Z5796 u107 107),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3591,(R Z6708 u55 55),Z3591,Z3591⟩⟩,⟨⟨Z811,(R (R Z4920 u84 84) u127 127),Z7703,Z811⟩,⟨Z1761,(R (R Z5396 u90 90) u127 127),Z1761,Z1761⟩,⟨(R (R Z2714 u84 84) u120 120),Z6001,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3782,(R Z6817 u55 55),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z6861,(R u1 Z13 1)⟩,⟨Z877,(R Z4987 u117 117),(R (R Z7747 u28 28) u55 55),Z877⟩,⟨Z1818,Z5521,Z1818,Z1818⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6050,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨Z269,(R Z4138 u84 84),(R Z7021 u55 55),Z269⟩,⟨Z1106,(R Z5115 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z5636,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),Z6340,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,(R Z4429 u106 106),Z7262,Z459⟩,⟨(R (R Z1314 u28 28) u30 30),Z5228,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2405,(R Z5728 u117 117),Z2405,Z2405⟩,⟨Z3454,(R Z6538 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z691,Z4621,(R Z7548 u44 44),Z691⟩,⟨Z1638,(R Z5338 u90 90),Z1638,Z1638⟩,⟨(R Z2634 u55 55),(R Z5824 u117 117),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3641,Z6739,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R Z6891 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z941 u27 27),(R Z5021 u107 107),Z7797,(R Z941 u27 27)⟩,⟨Z1858,(R Z5562 u117 117),Z1858,Z1858⟩,⟨(R u121 Z2953 121),Z6116,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4206,Z7100,(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z5137 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2052 40),(R (R Z5663 u106 106) u107 107),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6390,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4471,(R Z7413 u28 28),(R u76 Z576 76)⟩,⟨(R u91 Z1391 91),Z5250,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2454,(R (R Z5759 u106 106) u107 107),Z2454,Z2454⟩,⟨Z3503,Z6596,Z3503,Z3503⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z4667,Z7598,(R u77 (R u71 Z746 71) 77)⟩,⟨(R u65 Z1689 65),(R (R Z5359 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z5855,Z2660,Z2660⟩,⟨Z3707,Z6779,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3971 u127 127),Z6952,(R u65 Z66 65)⟩,⟨Z989,Z5049,Z989,Z989⟩,⟨Z1899,(R Z5594 u117 117),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6176,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4275 u90 90) u106 106),Z7155,(R u7 Z336 7)⟩,⟨Z1182,(R (R Z5160 u84 84) u107 107),Z1182,Z1182⟩,⟨Z2207,(R Z5683 u117 117),Z2207,Z2207⟩,⟨Z3327,Z6438,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z592 76),(R Z4519 u107 107),Z7461,(R u76 Z592 76)⟩,⟨(R u77 Z1490 77),(R Z5275 u106 106),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u57 Z2512 57),(R (R Z5778 u106 106) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z6662,Z3545,Z3545⟩⟩,⟨⟨Z788,(R Z4729 u127 127),(R Z7646 u28 28),Z788⟩,⟨Z1729,(R (R Z5382 u90 90) u107 107),Z1729,Z1729⟩,⟨(R u56 Z2678 56),Z5972,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3754,Z6804,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,Z4094,(R Z6988 u44 44),Z141⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5075 u84 84) u90 90),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1969,(R (R Z5616 u106 106) u127 127),Z1969,Z1969⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6226,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z387,Z4379,Z7220,Z387⟩,⟨(R Z1232 u120 120),(R (R Z5182 u84 84) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2321 u13 13) u61 61),(R Z5710 u106 106),(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨Z3382,(R Z6496 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z4583 u106 106),(R Z7500 u55 55),(R u77 (R Z651 u69 69) 77)⟩,⟨(R Z1578 u27 27),(R Z5294 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2589,(R (R Z5801 u107 107) u127 127),Z2589,Z2589⟩,⟨Z3596,Z6714,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z825 1),Z4930,(R Z7714 u44 44),(R u1 Z825 1)⟩,⟨Z1765,(R Z5401 u90 90),Z1765,Z1765⟩,⟨(R (R Z2718 u84 84) u120 120),Z6008,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3787,Z6832,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z6870 u44 44),(R u1 Z17 1)⟩,⟨Z885,(R Z4993 u107 107),(R (R Z7753 u28 28) u55 55),Z885⟩,⟨(R u40 Z1825 40),Z5530,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2936 57),Z6058,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z289,(R (R Z4154 u84 84) u107 107),(R Z7032 u44 44),Z289⟩,⟨Z1115,(R Z5120 u84 84),Z1115,Z1115⟩,⟨(R Z2024 u104 104),Z5645,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3201 126),Z6350,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4434 u107 107),Z7272,(R Z464 u12 12)⟩,⟨(R u91 Z1374 91),Z5236,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2413,Z5736,Z2413,Z2413⟩,⟨Z3469,(R (R Z6554 u28 28) u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),Z4630,(R Z7568 u28 28),(R u7 Z710 7)⟩,⟨Z1649,(R Z5344 u90 90),Z1649,Z1649⟩,⟨Z2645,Z5830,Z2645,Z2645⟩,⟨Z3647,(R Z6744 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z6895,(R u1 Z38 1)⟩,⟨(R u91 Z958 91),(R Z5027 u107 107),(R Z7813 u44 44),(R u91 Z958 91)⟩,⟨(R Z1865 u104 104),(R Z5568 u117 117),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2957 121),Z6124,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4234,(R Z7118 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5142 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5667 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3303 126),Z6404,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4478 u107 107),Z7437,(R u76 Z580 76)⟩,⟨(R u91 Z1427 91),(R Z5254 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2486,(R Z5763 u106 106),Z2486,Z2486⟩,⟨Z3510,Z6618,Z3510,Z3510⟩⟩,⟨⟨Z758,(R Z4679 u117 117),(R Z7614 u44 44),Z758⟩,⟨(R u65 Z1698 65),(R Z5365 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,(R Z5864 u117 117),Z2664,Z2664⟩,⟨Z3713,Z6785,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4059 u90 90),Z6964,(R u65 Z70 65)⟩,⟨Z1023,(R Z5059 u84 84),Z1023,Z1023⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5599 u107 107),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),Z6188,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4283 u90 90),(R Z7168 u44 44),(R u7 Z340 7)⟩,⟨Z1193,(R Z5165 u84 84),Z1193,Z1193⟩,⟨(R Z2212 u44 44),Z5688,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R Z6446 u55 55),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z596 76),Z4531,(R Z7467 u55 55),(R u76 Z596 76)⟩,⟨(R u126 Z1536 126),(R Z5279 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2525 57),(R (R Z5784 u106 106) u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3550,(R Z6672 u55 55),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4905 u84 84) u90 90),(R Z7689 u28 28),(R u76 Z797 76)⟩,⟨Z1741,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1741,Z1741⟩,⟨(R u56 Z2683 56),Z5984,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3759,(R Z6808 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4107 u117 117),(R Z6995 u28 28),(R Z165 u12 12)⟩,⟨Z1077,(R (R Z5080 u84 84) u90 90),Z1077,Z1077⟩,⟨(R Z1974 u104 104),(R Z5620 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3114,Z6296,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z402 1),Z4391,(R Z7238 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u77 Z2336 77),(R Z5715 u106 106),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3388,Z6508,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R Z4591 u107 107),(R Z7512 u28 28),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R u91 Z1585 91),Z5301,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2599,(R (R Z5806 u107 107) u127 127),Z2599,Z2599⟩,⟨Z3611,Z6720,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),Z4935,(R Z7728 u44 44),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5407 u90 90) u127 127),Z1782,Z1782⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6020,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3805,(R Z6841 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,Z6881,(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5001 u127 127),(R (R (R Z7765 u28 28) u44 44) u55 55),(R (R Z911 u84 84) u90 90)⟩,⟨Z1834,(R Z5544 u106 106),Z1834,Z1834⟩,⟨(R u57 Z2945 57),Z6074,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R (R Z4174 u84 84) u117 117),(R Z7078 u44 44),Z293⟩,⟨Z1121,(R (R Z5126 u84 84) u127 127),Z1121,Z1121⟩,⟨(R u40 Z2041 40),(R Z5653 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3205 126),Z6360,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,Z4443,(R Z7287 u44 44),Z493⟩,⟨(R u91 Z1379 91),Z5240,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2423,Z5745,Z2423,Z2423⟩,⟨Z3473,(R (R Z6565 u28 28) u55 55),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z723 7),(R Z4646 u127 127),(R Z7588 u28 28),(R u7 Z723 7)⟩,⟨Z1654,(R Z5350 u90 90),Z1654,Z1654⟩,⟨Z2649,(R Z5837 u127 127),Z2649,Z2649⟩,⟨Z3663,Z6750,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R Z6900 u55 55),(R u1 Z42 1)⟩,⟨Z973,Z5036,(R (R Z7829 u44 44) u55 55),Z973⟩,⟨(R Z1869 u104 104),Z5579,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2961 121),Z6134,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4250 u127 127),(R Z7135 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z5149 u84 84) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5672 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3319,(R Z6412 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z584 76),Z4490,(R Z7447 u28 28),(R u76 Z584 76)⟩,⟨Z1458,Z5262,Z1458,Z1458⟩,⟨(R Z2501 u104 104),(R Z5768 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3521,Z6632,Z3521,Z3521⟩⟩,⟨⟨Z778,(R Z4691 u127 127),(R Z7632 u55 55),Z778⟩,⟨(R u65 Z1704 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z5898,Z2668,Z2668⟩,⟨Z3719,Z6790,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,Z6975,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R (R Z5064 u84 84) u107 107),Z1041,Z1041⟩,⟨(R u40 Z1925 40),Z5606,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3030 57),Z6198,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4299 u90 90) u117 117),(R Z7198 u44 44),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u56 Z1201 56),(R Z5170 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u76 Z2288 76),Z5693,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3353,Z6460,Z3353,Z3353⟩⟩,⟨⟨(R u77 Z631 77),(R (R Z4554 u106 106) u107 107),(R Z7473 u55 55),(R u77 Z631 77)⟩,⟨(R Z1547 u90 90),(R (R Z5284 u107 107) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2547 121),(R Z5790 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z6696 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z801 76),(R Z4914 u84 84),(R Z7694 u28 28),(R u76 Z801 76)⟩,⟨Z1754,(R Z5391 u90 90),Z1754,Z1754⟩,⟨Z2694,(R Z5992 u28 28),Z2694,Z2694⟩,⟨Z3775,Z6812,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4118 u127 127),Z7003,(R Z190 u84 84)⟩,⟨(R Z1097 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5625,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3118,(R Z6310 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4407 u117 117),(R Z7248 u28 28),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5199 u90 90) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2382 126),(R Z5719 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,(R Z6520 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u77 Z680 77),(R Z4602 u107 107),(R Z7523 u28 28),(R u77 Z680 77)⟩,⟨Z1606,(R Z5306 u127 127),Z1606,Z1606⟩,⟨Z2608,(R (R Z5812 u107 107) u117 117),Z2608,Z2608⟩,⟨Z3616,(R Z6727 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z853 65),(R Z4946 u90 90),(R Z7734 u28 28),(R u65 Z853 65)⟩,⟨Z1791,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1791,Z1791⟩,⟨(R u126 Z2818 126),(R Z6028 u55 55),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3823,(R Z6846 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z6856,(R u1 Z6 1)⟩,⟨Z866,Z4977,(R (R Z7744 u28 28) u44 44),Z866⟩,⟨(R Z1815 u107 107),Z5514,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6044,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z265,(R (R Z4127 u84 84) u90 90),Z7016,Z265⟩,⟨Z1103,(R (R Z5111 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5631 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6334 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z446,(R Z4419 u127 127),(R Z7255 u28 28),Z446⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5207 u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,Z5725,Z2401,Z2401⟩,⟨Z3430,(R Z6530 u55 55),Z3430,Z3430⟩⟩,⟨⟨(R u77 Z685 77),(R Z4615 u107 107),(R Z7529 u28 28),(R u77 Z685 77)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5332 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2616,(R Z5819 u117 117),Z2616,Z2616⟩,⟨Z3632,Z6735,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z6888,(R u65 Z31 65)⟩,⟨Z917,(R (R Z5017 u106 106) u117 117),(R Z7791 u44 44),Z917⟩,⟨Z1852,(R Z5557 u107 107),Z1852,Z1852⟩,⟨(R u121 Z2950 121),(R Z6100 u55 55),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4187 u84 84) u127 127),(R Z7091 u44 44),(R u7 Z304 7)⟩,⟨Z1127,(R Z5131 u84 84),Z1127,Z1127⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5659 u117 117),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 Z3210 126),Z6374,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4462,Z7404,(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1388 91),(R Z5246 u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2451 u127 127),(R (R Z5754 u106 106) u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3498,(R Z6586 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),(R Z4658 u117 117),(R Z7594 u28 28),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5356 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,(R Z5848 u117 117),Z2657,Z2657⟩,⟨Z3691,Z6757,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,Z6939,(R u65 Z63 65)⟩,⟨Z982,(R Z5043 u117 117),(R (R Z7851 u44 44) u55 55),Z982⟩,⟨Z1885,(R Z5588 u106 106),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6162,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4266 u90 90),(R Z7151 u55 55),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2200,(R Z5678 u107 107),Z2200,Z2200⟩,⟨Z3324,Z6426,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z589 76),Z4506,Z7453,(R u76 Z589 76)⟩,⟨(R u77 Z1476 77),(R Z5270 u106 106),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2506 u104 104),(R Z5774 u106 106),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3531,(R Z6650 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R Z784 u12 12),(R Z4715 u117 117),(R Z7639 u44 44),(R Z784 u12 12)⟩,⟨Z1723,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1723,Z1723⟩,⟨Z2675,Z5961,Z2675,Z2675⟩,⟨Z3738,(R Z6796 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4087 u107 107),(R Z6981 u55 55),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R (R Z5069 u84 84) u117 117),Z1060,Z1060⟩,⟨Z1956,(R Z5612 u106 106),Z1956,Z1956⟩,⟨Z3071,(R Z6218 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),Z4371,(R Z7211 u44 44),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5176 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R Z5703 u117 117),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨Z3373,Z6486,Z3373,Z3373⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4571 u106 106),(R Z7491 u28 28),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1562,Z5290,Z1562,Z1562⟩,⟨(R Z2582 u54 54),(R Z5797 u107 107),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3593,(R Z6710 u55 55),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z4921 u90 90),Z7705,(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5397 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6002,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3783,Z6821,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R Z6865 u44 44),(R u1 Z14 1)⟩,⟨Z879,Z4989,(R (R Z7750 u28 28) u44 44),Z879⟩,⟨(R u40 Z1819 40),(R Z5523 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z6052,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨Z270,(R Z4142 u84 84),Z7024,Z270⟩,⟨Z1108,(R (R Z5117 u84 84) u106 106),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z5637 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3198 126),Z6342,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z460,(R Z4430 u106 106),(R Z7264 u55 55),Z460⟩,⟨(R u91 Z1369 91),(R Z5231 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2407,Z5730,Z2407,Z2407⟩,⟨Z3455,(R Z6540 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z695,Z4622,Z7555,Z695⟩,⟨Z1640,(R Z5340 u90 90),Z1640,Z1640⟩,⟨(R Z2635 u55 55),Z5826,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3642,Z6740,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z6892,Z35⟩,⟨(R Z942 u27 27),(R Z5022 u107 107),(R Z7799 u44 44),(R Z942 u27 27)⟩,⟨Z1859,Z5564,Z1859,Z1859⟩,⟨(R u121 Z2954 121),Z6118,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4219 u107 107),Z7104,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5138 u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5664 u106 106),Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),Z6394,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4474 u106 106),Z7416,(R u76 Z577 76)⟩,⟨(R u91 Z1392 91),Z5251,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u40 Z2463 40),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3505,(R Z6600 u55 55),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4670 u127 127),Z7602,(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5361 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z5858 u117 117),Z2661,Z2661⟩,⟨Z3708,Z6780,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4051 u84 84),(R Z6955 u44 44),(R u65 Z67 65)⟩,⟨(R Z992 u28 28),(R Z5052 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1902,Z5596,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6178,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4278 u90 90) u107 107),Z7156,(R u7 Z337 7)⟩,⟨Z1187,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1187,Z1187⟩,⟨Z2208,Z5685,Z2208,Z2208⟩,⟨Z3328,Z6440,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z593 76),Z4523,(R Z7464 u44 44),(R u76 Z593 76)⟩,⟨Z1495,(R (R Z5276 u106 106) u127 127),Z1495,Z1495⟩,⟨(R u57 Z2515 57),(R (R Z5779 u106 106) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z6664,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z790 76),(R Z4730 u127 127),(R Z7649 u28 28),(R u76 Z790 76)⟩,⟨Z1734,(R (R Z5383 u90 90) u107 107),Z1734,Z1734⟩,⟨(R u56 Z2679 56),Z5974,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3756,(R Z6805 u55 55),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4095,Z6990,(R Z162 u12 12)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5076 u84 84) u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1971 u104 104),(R Z5617 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6228,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4383 u106 106),Z7224,(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5185 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u77 Z2325 77),(R Z5711 u106 106),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3384,Z6500,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z4586 u106 106) u127 127),(R Z7502 u28 28),Z652⟩,⟨(R Z1579 u27 27),Z5296,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2590,(R Z5802 u107 107),Z2590,Z2590⟩,⟨Z3606,Z6716,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z827 1),Z4931,Z7716,(R u1 Z827 1)⟩,⟨Z1770,(R (R Z5402 u90 90) u127 127),Z1770,Z1770⟩,⟨Z2738,(R Z6014 u44 44),Z2738,Z2738⟩,⟨Z3789,(R Z6835 u44 44),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z6871,(R u1 Z18 1)⟩,⟨Z887,Z4994,(R Z7757 u28 28),Z887⟩,⟨Z1828,(R Z5531 u127 127),Z1828,Z1828⟩,⟨(R u57 Z2939 57),Z6060,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,(R Z4162 u84 84),Z7046,Z290⟩,⟨Z1116,(R Z5121 u84 84),Z1116,Z1116⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5648 u117 117),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u126 Z3202 126),Z6352,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4435 u107 107),(R Z7274 u44 44),(R u76 Z467 76)⟩,⟨(R u91 Z1375 91),(R Z5237 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2415,(R Z5737 u127 127),Z2415,Z2415⟩,⟨Z3470,(R Z6558 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z4635 u117 117),(R Z7578 u28 28),(R u7 Z713 7)⟩,⟨Z1650,(R Z5345 u90 90),Z1650,Z1650⟩,⟨Z2646,(R Z5831 u127 127),Z2646,Z2646⟩,⟨Z3649,Z6746,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z6897 u44 44),(R u1 Z39 1)⟩,⟨(R u91 Z961 91),Z5029,(R (R Z7814 u44 44) u55 55),(R u91 Z961 91)⟩,⟨(R Z1866 u104 104),Z5570,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2958 121),Z6126,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u117 117),Z7121,(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5146 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),(R (R Z5668 u106 106) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3306 126),Z6406,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4479 u107 107),(R Z7440 u44 44),(R u76 Z581 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5256,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2487,(R (R Z5764 u106 106) u117 117),Z2487,Z2487⟩,⟨Z3512,Z6622,Z3512,Z3512⟩⟩,⟨⟨Z761,Z4686,Z7616,Z761⟩,⟨(R u65 Z1700 65),(R Z5366 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z5868 u127 127),Z2665,Z2665⟩,⟨Z3715,Z6786,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,Z6965,(R u65 Z71 65)⟩,⟨Z1027,(R Z5060 u84 84),Z1027,Z1027⟩,⟨(R (R Z1922 u69 69) u117 117),Z5602,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),Z6190,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4286 u90 90),(R (R Z7169 u44 44) u55 55),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u56 Z1195 56),(R Z5166 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2285,(R Z5689 u117 117),Z2285,Z2285⟩,⟨Z3341,(R Z6448 u55 55),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z597 76),(R Z4539 u117 117),(R Z7470 u44 44),(R u76 Z597 76)⟩,⟨(R u126 Z1541 126),(R Z5280 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z6689 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z798,(R Z4909 u84 84),(R Z7690 u28 28),Z798⟩,⟨Z1744,(R (R Z5388 u90 90) u107 107),Z1744,Z1744⟩,⟨(R u56 Z2684 56),Z5986,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3760,Z6809,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4113,(R (R Z6997 u28 28) u44 44),(R Z166 u12 12)⟩,⟨Z1079,(R (R Z5081 u84 84) u90 90),Z1079,Z1079⟩,⟨Z1975,(R (R Z5621 u107 107) u117 117),Z1975,Z1975⟩,⟨Z3115,Z6304,Z3115,Z3115⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4394,Z7241,(R u77 (R u65 Z418 65) 77)⟩,⟨(R u57 Z1244 57),(R (R Z5192 u84 84) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u77 Z2339 77),(R (R Z5716 u106 106) u127 127),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3390,Z6510,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z4594 u107 107),Z7515,(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R u91 Z1590 91),(R Z5302 u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2602,(R (R Z5807 u107 107) u117 117),Z2602,Z2602⟩,⟨Z3613,(R Z6721 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R Z4936 u127 127),(R (R Z7729 u44 44) u55 55),(R u65 Z847 65)⟩,⟨Z1787,(R (R Z5408 u90 90) u117 117),Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),Z6022,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3806,(R Z6842 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R Z6883 u55 55),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5003 u107 107),(R Z7766 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1837 40),(R (R Z5547 u106 106) u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z2946 57),(R Z6086 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4175 u84 84) u117 117),Z7079,(R Z294 u69 69)⟩,⟨Z1123,(R Z5127 u84 84),Z1123,Z1123⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5654 u107 107),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3206 126),(R Z6362 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4446,(R Z7288 u44 44),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1381 91),Z5241,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R Z5748 u117 117),Z2429,Z2429⟩,⟨Z3475,(R (R Z6566 u28 28) u55 55),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z725 7),(R Z4647 u127 127),(R Z7589 u28 28),(R u7 Z725 7)⟩,⟨Z1655,(R Z5352 u90 90),Z1655,Z1655⟩,⟨Z2651,(R Z5839 u117 117),Z2651,Z2651⟩,⟨Z3675,Z6751,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,Z6905,(R u1 Z43 1)⟩,⟨Z974,Z5037,Z7830,Z974⟩,⟨(R Z1870 u104 104),(R Z5582 u117 117),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2962 121),Z6136,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4251 u127 127),(R (R Z7136 u28 28) u55 55),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5150 u84 84) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5673 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3320,Z6416,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z585 76),Z4491,(R (R Z7449 u28 28) u44 44),(R u76 Z585 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5263,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2502 u104 104),(R Z5769 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3524,(R Z6638 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),(R Z4695 u117 117),(R Z7633 u28 28),(R Z779 u12 12)⟩,⟨Z1712,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1712,Z1712⟩,⟨Z2670,(R Z5950 u55 55),Z2670,Z2670⟩,⟨Z3722,Z6791,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,Z6976,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5065 u84 84),Z1044,Z1044⟩,⟨(R u40 Z1928 40),(R (R Z5608 u106 106) u107 107),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3032 57),Z6200,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4306 u90 90),Z7199,(R u71 Z361 71)⟩,⟨(R u56 Z1202 56),(R (R Z5171 u84 84) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5696,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3355,Z6468,Z3355,Z3355⟩⟩,⟨⟨(R u77 Z632 77),(R (R Z4555 u106 106) u107 107),(R Z7483 u44 44),(R u77 Z632 77)⟩,⟨Z1553,Z5285,Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z5791 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R (R Z6698 u44 44) u55 55),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z802 76),(R Z4915 u84 84),(R Z7695 u28 28),(R u76 Z802 76)⟩,⟨Z1757,(R Z5392 u90 90),Z1757,Z1757⟩,⟨Z2695,Z5994,Z2695,Z2695⟩,⟨Z3776,(R Z6814 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4119 u127 127),Z7009,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5626,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3119,Z6314,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z428 65),Z4413,(R Z7249 u28 28),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5200 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2384 126),(R Z5720 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,Z6524,Z3424,Z3424⟩⟩,⟨⟨(R u77 Z681 77),(R (R Z4606 u107 107) u117 117),(R Z7524 u28 28),(R u77 Z681 77)⟩,⟨Z1614,(R Z5308 u117 117),Z1614,Z1614⟩,⟨Z2610,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2610,Z2610⟩,⟨Z3617,Z6728,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z854 65),(R Z4950 u90 90),(R Z7735 u28 28),(R u65 Z854 65)⟩,⟨Z1794,(R (R Z5417 u90 90) u127 127),Z1794,Z1794⟩,⟨(R (R Z2821 u117 117) u120 120),Z6029,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3826,(R (R Z6847 u28 28) u55 55),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3832,Z6857,(R u1 Z7 1)⟩,⟨Z873,(R Z4982 u107 107),(R Z7745 u28 28),Z873⟩,⟨(R Z1816 u107 107),(R Z5517 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6046,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z267,(R Z4134 u84 84),(R Z7018 u44 44),Z267⟩,⟨Z1104,(R Z5113 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2016 71),Z5632,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6336 u44 44),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z450,Z4422,(R (R Z7256 u28 28) u55 55),Z450⟩,⟨(R (R Z1311 u28 28) u30 30),Z5222,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,Z5726,Z2402,Z2402⟩,⟨Z3451,(R Z6532 u55 55),Z3451,Z3451⟩⟩,⟨⟨(R u77 Z686 77),(R (R Z4618 u107 107) u127 127),(R (R Z7530 u28 28) u55 55),(R u77 Z686 77)⟩,⟨Z1633,(R Z5333 u90 90),Z1633,Z1633⟩,⟨Z2623,Z5821,Z2623,Z2623⟩,⟨Z3633,Z6737,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z6889,(R u65 Z32 65)⟩,⟨(R Z938 u27 27),(R Z5019 u106 106),(R Z7792 u44 44),(R Z938 u27 27)⟩,⟨Z1853,Z5559,Z1853,Z1853⟩,⟨(R u121 Z2951 121),Z6112,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4191 u90 90),Z7093,(R u7 Z308 7)⟩,⟨Z1128,(R Z5132 u84 84),Z1128,Z1128⟩,⟨(R u40 Z2048 40),Z5661,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3230,Z6378,Z3230,Z3230⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4466 u127 127),(R Z7407 u44 44),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1389 91),(R Z5248 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5756 u106 106) u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3500,(R Z6588 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z4659 u117 117),(R Z7595 u28 28),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u1 Z1666 1),(R Z5357 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R (R Z5849 u117 117) u127 127),Z2658,Z2658⟩,⟨Z3692,(R Z6760 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3939 u107 107),(R Z6945 u55 55),(R u65 Z64 65)⟩,⟨Z983,Z5045,Z983,Z983⟩,⟨Z1893,(R Z5589 u107 107),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6164,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z4267 u90 90),Z7152,Z334⟩,⟨(R u71 Z1174 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,(R (R Z5679 u107 107) u127 127),Z2204,Z2204⟩,⟨Z3325,Z6428,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z590 76),(R Z4510 u127 127),Z7454,(R u76 Z590 76)⟩,⟨(R u77 Z1481 77),(R Z5271 u106 106),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2507,(R (R Z5775 u106 106) u117 117),Z2507,Z2507⟩,⟨Z3533,(R Z6652 u55 55),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4718 u117 117) u127 127),Z7641,(R u76 Z785 76)⟩,⟨Z1724,(R (R Z5380 u90 90) u106 106),Z1724,Z1724⟩,⟨Z2676,Z5964,Z2676,Z2676⟩,⟨Z3739,Z6798,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4091,(R Z6982 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u69 69),(R Z5071 u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1957,(R (R Z5613 u106 106) u117 117),Z1957,Z1957⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6220 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4374,Z7213,(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5178 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R Z5704 u117 117) u127 127),(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨Z3375,(R Z6492 u55 55),Z3375,Z3375⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z4575 u106 106) u117 117),Z7494,(R u77 (R Z649 u69 69) 77)⟩,⟨Z1563,(R Z5291 u127 127),Z1563,Z1563⟩,⟨(R Z2585 u54 54),(R (R Z5798 u107 107) u117 117),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3594,(R Z6712 u55 55),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),(R Z4927 u106 106),Z7710,(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R Z5398 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2716 u84 84),Z6004,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3784,(R Z6829 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,Z6866,(R u1 Z15 1)⟩,⟨Z882,(R Z4990 u127 127),(R Z7751 u28 28),Z882⟩,⟨Z1822,Z5525,Z1822,Z1822⟩,⟨(R u57 Z2933 57),Z6054,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z286,(R Z4146 u84 84),(R Z7026 u55 55),Z286⟩,⟨Z1113,(R (R Z5118 u84 84) u107 107),Z1113,Z1113⟩,⟨(R u71 Z2022 71),(R Z5639 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3199 126),Z6344,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4431 u106 106),Z7265,(R Z461 u12 12)⟩,⟨(R u91 Z1372 91),Z5233,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2409,(R Z5731 u127 127),Z2409,Z2409⟩,⟨Z3456,(R Z6542 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z704,Z4623,(R Z7561 u44 44),Z704⟩,⟨Z1643,(R (R Z5342 u90 90) u106 106),Z1643,Z1643⟩,⟨Z2642,(R Z5827 u127 127),Z2642,Z2642⟩,⟨Z3644,Z6741,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z6893,(R u1 Z36 1)⟩,⟨(R Z943 u27 27),(R Z5024 u107 107),Z7801,(R Z943 u27 27)⟩,⟨Z1860,Z5566,Z1860,Z1860⟩,⟨(R u121 Z2955 121),Z6120,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4226,Z7111,(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5140 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5665 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z6398 u55 55),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4475 u106 106),Z7420,(R u76 Z578 76)⟩,⟨(R u91 Z1393 91),Z5252,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5761 u106 106),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3506,Z6602,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z4671 u127 127),Z7605,(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R (R Z5362 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R (R Z5859 u117 117) u127 127),Z2662,Z2662⟩,⟨Z3710,Z6782,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,Z6957,(R u65 Z68 65)⟩,⟨(R Z994 u28 28),(R (R Z5053 u117 117) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1919 u69 69),(R Z5597 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6180,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4279 u90 90) u107 107),(R Z7157 u55 55),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u56 Z1189 56),(R (R Z5163 u84 84) u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2209,(R Z5686 u127 127),Z2209,Z2209⟩,⟨Z3331,Z6442,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z594 76),Z4526,Z7465,(R u76 Z594 76)⟩,⟨(R u126 Z1530 126),(R Z5277 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),(R Z5781 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6666,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z795 76),(R Z4731 u127 127),(R Z7683 u44 44),(R u76 Z795 76)⟩,⟨Z1735,(R (R Z5384 u90 90) u107 107),Z1735,Z1735⟩,⟨Z2680,Z5978,Z2680,Z2680⟩,⟨Z3757,Z6806,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4099,(R Z6993 u28 28),(R Z163 u12 12)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5078 u84 84) u90 90) u106 106),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1972 u104 104),(R Z5618 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3102,(R Z6232 u55 55),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z396 1),(R Z4386 u107 107),Z7231,(R u1 Z396 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5186 u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2332,(R Z5712 u106 106),Z2332,Z2332⟩,⟨Z3385,Z6502,Z3385,Z3385⟩⟩,⟨⟨Z663,(R (R Z4587 u106 106) u127 127),(R Z7508 u44 44),Z663⟩,⟨(R u91 Z1580 91),(R Z5297 u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2596,(R (R Z5803 u107 107) u117 117),Z2596,Z2596⟩,⟨Z3609,Z6717,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),Z4932,(R Z7717 u55 55),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5404 u90 90) u117 117),Z1773,Z1773⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6016 u44 44),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3801,Z6837,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z6878 u44 44),(R u65 Z19 65)⟩,⟨Z897,Z4995,(R (R Z7763 u28 28) u44 44),Z897⟩,⟨(R u40 Z1830 40),Z5535,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z2940 57),(R Z6062 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,(R Z4166 u84 84),Z7074,Z291⟩,⟨Z1118,(R (R Z5123 u84 84) u117 117),Z1118,Z1118⟩,⟨(R u40 Z2035 40),(R (R Z5649 u117 117) u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z3203 126),Z6356,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4439,Z7276,(R u76 Z477 76)⟩,⟨(R u91 Z1376 91),(R Z5238 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2418,Z5741,Z2418,Z2418⟩,⟨Z3471,(R Z6562 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4641,Z7581,(R u7 Z714 7)⟩,⟨Z1652,(R Z5346 u90 90),Z1652,Z1652⟩,⟨Z2647,(R Z5833 u117 117),Z2647,Z2647⟩,⟨Z3651,(R Z6747 u55 55),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z6898,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5032 u117 117),(R Z7827 u44 44),(R Z966 u84 84)⟩,⟨(R Z1867 u104 104),(R Z5571 u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2959 121),Z6128,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4245,(R Z7129 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5147 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z5670 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6408,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z582 76),Z4483,(R Z7445 u28 28),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),(R Z5257 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2490,(R Z5766 u106 106),Z2490,Z2490⟩,⟨Z3515,Z6624,Z3515,Z3515⟩⟩,⟨⟨Z772,Z4687,(R Z7627 u44 44),Z772⟩,⟨(R u65 Z1701 65),(R Z5367 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,(R (R Z5871 u117 117) u127 127),Z2666,Z2666⟩,⟨Z3716,Z6787,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z87,Z4071,(R Z6972 u28 28),Z87⟩,⟨Z1032,(R Z5061 u84 84),Z1032,Z1032⟩,⟨(R (R Z1923 u69 69) u117 117),Z5603,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3021 57),(R Z6194 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4291 u90 90),(R Z7192 u28 28),(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),(R Z5167 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u76 Z2286 76),Z5691,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3351,Z6450,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z598 76),Z4545,Z7471,(R u76 Z598 76)⟩,⟨(R u126 Z1542 126),(R (R Z5281 u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),(R (R Z5788 u106 106) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z6690 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z799,(R (R Z4911 u84 84) u106 106),(R Z7691 u28 28),Z799⟩,⟨Z1750,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1750,Z1750⟩,⟨(R u56 Z2685 56),Z5988,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3762,Z6810,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4114,(R Z6999 u28 28),(R u76 Z178 76)⟩,⟨Z1082,(R (R Z5082 u84 84) u90 90),Z1082,Z1082⟩,⟨(R Z1976 u104 104),(R Z5623 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3116,Z6306,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z421 65),Z4399,(R Z7244 u44 44),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5195 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2342,(R Z5717 u107 107),Z2342,Z2342⟩,⟨Z3415,Z6512,Z3415,Z3415⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4595 u107 107),(R Z7518 u44 44),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1591 91),(R Z5303 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2605,(R Z5809 u107 107),Z2605,Z2605⟩,⟨Z3614,Z6723,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),(R Z4940 u90 90),(R Z7732 u55 55),(R u65 Z849 65)⟩,⟨Z1788,(R Z5410 u90 90),Z1788,Z1788⟩,⟨(R u126 Z2815 126),Z6024,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3808,(R (R Z6844 u28 28) u44 44),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,Z6884,(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5008 u117 117),(R (R Z7767 u28 28) u55 55),(R Z913 u84 84)⟩,⟨Z1846,(R Z5549 u106 106),Z1846,Z1846⟩,⟨(R u57 Z2947 57),Z6090,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4182 u84 84),(R Z7081 u55 55),(R Z295 u69 69)⟩,⟨Z1124,(R (R Z5128 u84 84) u106 106),Z1124,Z1124⟩,⟨(R u40 Z2043 40),Z5655,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u126 Z3207 126),(R Z6364 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4447,(R (R Z7289 u44 44) u55 55),(R Z515 u12 12)⟩,⟨(R u91 Z1384 91),Z5242,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5749 u117 117) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3488,(R (R Z6568 u28 28) u55 55),Z3488,Z3488⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z4649,(R Z7590 u28 28),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1656,(R (R Z5353 u90 90) u106 106),Z1656,Z1656⟩,⟨Z2652,Z5841,Z2652,Z2652⟩,⟨Z3677,Z6753,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,Z6910,(R u1 Z44 1)⟩,⟨Z976,(R Z5038 u117 117),(R Z7832 u55 55),Z976⟩,⟨Z1871,(R (R Z5583 u117 117) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6142,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4258 u90 90),Z7138,(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5151 u84 84) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5674 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3321,Z6418,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),Z4494,(R Z7450 u28 28),(R u76 Z586 76)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),Z5266,(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨Z2503,(R (R Z5770 u106 106) u117 117),Z2503,Z2503⟩,⟨Z3527,Z6642,Z3527,Z3527⟩⟩,⟨⟨(R Z780 u12 12),Z4702,Z7634,(R Z780 u12 12)⟩,⟨Z1713,(R (R Z5374 u90 90) u106 106),Z1713,Z1713⟩,⟨(R u56 Z2671 56),Z5954,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3733,(R Z6792 u55 55),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4082 u106 106),(R Z6978 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5066 u84 84),Z1046,Z1046⟩,⟨(R u40 Z1937 40),(R Z5609 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z3046 121),Z6206,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4307 u90 90),(R Z7201 u55 55),(R u71 Z362 71)⟩,⟨Z1203,(R Z5172 u84 84),Z1203,Z1203⟩,⟨Z2295,(R Z5697 u127 127),Z2295,Z2295⟩,⟨Z3357,Z6472,Z3357,Z3357⟩⟩,⟨⟨(R u77 Z635 77),(R Z4559 u106 106),(R Z7484 u44 44),(R u77 Z635 77)⟩,⟨Z1555,Z5286,Z1555,Z1555⟩,⟨Z2560,(R (R Z5792 u107 107) u117 117),Z2560,Z2560⟩,⟨Z3570,(R (R Z6700 u44 44) u55 55),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4917 u84 84) u117 117),(R (R Z7696 u28 28) u55 55),(R u76 Z803 76)⟩,⟨(R Z1759 u106 106),(R (R Z5393 u90 90) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2700,Z5996,Z2700,Z2700⟩,⟨Z3778,Z6815,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4121 u84 84),(R Z7012 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5103 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5627,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3120,Z6316,Z3120,Z3120⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4414,(R Z7250 u28 28),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1279 121),(R Z5201 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2388 126),(R (R Z5721 u107 107) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z6526,Z3425,Z3425⟩⟩,⟨⟨(R u77 Z682 77),(R (R Z4607 u107 107) u117 117),(R Z7525 u28 28),(R u77 Z682 77)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5309 u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R (R Z5816 u107 107) u127 127),Z2611,Z2611⟩,⟨Z3618,Z6729,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z856 65),Z4967,(R (R Z7737 u28 28) u44 44),(R u65 Z856 65)⟩,⟨Z1797,Z5509,Z1797,Z1797⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6030,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3827,Z6848,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34364 ok34364)
