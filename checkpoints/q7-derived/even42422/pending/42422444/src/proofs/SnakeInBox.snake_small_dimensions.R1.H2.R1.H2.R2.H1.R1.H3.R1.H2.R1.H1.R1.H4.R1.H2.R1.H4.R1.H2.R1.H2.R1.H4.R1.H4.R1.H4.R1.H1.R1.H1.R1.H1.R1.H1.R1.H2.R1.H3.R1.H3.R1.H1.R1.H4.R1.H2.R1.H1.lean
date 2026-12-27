import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 1071957877524906022) (lf 57349)) (node (lf 1008911880453079184) (lf 1026906483658752028) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638012103) (lf 8043681238323460374586) (lf 15638012103) (lf 15638012103)) (node (lf 131407411962027) (lf 7231871349203642138632) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 106507) (lf 126450682626059) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 105557411659816) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 109959216545864) (lf 7449747535) (lf 7449747535)) (node (lf 2023607) (lf 6125012663782550487052) (lf 2023607) (lf 2023607))) (node (node (lf 3422740499) (lf 981886982408585274) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 1035951066443415592) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 666607519896076296) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 7674593213570546450452) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 125351037157387) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1026943867054456884) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 8190984947447971807240) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 8191237156723686408214) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 3506557) (lf 909828291610361904) (lf 1204363)) (node (lf 12013887651) (lf 8264979100320919928860) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 981886981401952314) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 8191147077034557440008) (lf 7449927759) (lf 7449927759))) (node (node (lf 702640716170477700) (lf 9060401204) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 164929965686796) (lf 1035927976698888232) (lf 164929965686796) (lf 164929965686796)) (node (lf 1712209) (lf 1035940071327055948) (lf 1712209) (lf 1712209)) (node (lf 2015454) (lf 1044931879968833548) (lf 2015454) (lf 2015454))) (node (node (lf 10537312403) (lf 918839886428602432) (lf 10537312403) (lf 10537312403)) (node (lf 12886417590) (lf 1035927976698888244) (lf 12886417590) (lf 12886417590)) (node (lf 6510321755) (lf 936830094205911060) (lf 6510321755) (lf 6510321755)) (node (lf 3195179) (lf 7453376399873705295892) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 119855828107354) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530236715075) (lf 8633913996089433210934) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132901) (lf 1044916486537379848) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424599) (lf 828752502127362080) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 900805692213133319) (lf 127556637884486) (lf 4630814725)) (node (lf 15302172834) (lf 8486403079600620503068) (lf 15302172834) (lf 15302172834)) (node (lf 1679437) (lf 900825486644019264) (lf 1679437) (lf 1679437)) (node (lf 24696717360) (lf 7674728314962298044424) (lf 24696717360) (lf 24696717360))) (node (node (lf 1695879) (lf 128649974415371) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 981890277923356712) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 1035947767908483158) (lf 114912724066449) (lf 114912724066449)) (node (lf 3547567) (lf 7305586274501646270484) (lf 3547567) (lf 3547567))) (node (node (lf 1543675913) (lf 109960223178824) (lf 1543675913) (lf 1543675913)) (node (lf 102816283967642) (lf 981890277923356724) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321435) (lf 936836691678330912) (lf 15101321435) (lf 15101321435)) (node (lf 3359035) (lf 7231844335302459260950) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 125353386246244) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 8265060179407863906358) (lf 15369609413) (lf 15369609413)) (node (lf 13208400242012120989734) (lf 5903651732698609958920) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440993) (lf 7674737335355692335136) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 9060122664) (lf 8191291228506517274698) (lf 1122439)) (node (lf 1035927981061849222) (lf 8412697168098940895260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 1008911877701107776) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 5903624713299868942348) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1026932871938015272) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 6125039689778361270292) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 981896878013235276) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 1008918473160097844) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321377) (lf 122058139721822) (lf 15101321377) (lf 15101321377)) (node (lf 3522881) (lf 1044926383081701398) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 918820090991149084) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 8486511180285328752694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 7231844327605877866504) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 1071957877390688292) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 1071984265803972646) (lf 286739)) (node (lf 3422855203) (lf 7084369465202851627036) (lf 3422855203) (lf 3422855203)) (node (lf 15638012101) (lf 8043699252721969889338) (lf 15638012101) (lf 15638012101)) (node (lf 1071986469458690218) (lf 6494019600652427411464) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155211) (lf 8053391371) (lf 1155211) (lf 1155211)) (node (lf 1053937981793255562) (lf 119852807651368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6375989319) (lf 8634058121173113978952) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 6051252709085342334988) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013707411) (lf 1008908580441292858) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 125352379449384) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961290) (lf 127552476635144) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244321) (lf 828759098391920660) (lf 3244321) (lf 3244321))) (node (node (lf 51129237020685) (lf 128651921014870) (lf 51129237020685) (lf 51129237020685)) (node (lf 6644392003) (lf 1053967664244621364) (lf 6644392003) (lf 6644392003)) (node (lf 1876069) (lf 5903624711100845686792) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 1044943975268007958) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 100064618266635) (lf 891809487940730928) (lf 1597587)) (node (lf 2751766563) (lf 7527136358968959959068) (lf 2751766563) (lf 2751766563)) (node (lf 129206509478091) (lf 1008908579166224442) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 882806691161735176) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 918820095354028164) (lf 119856096297012) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4228259887) (lf 900822184887795752) (lf 4228259887) (lf 4228259887)) (node (lf 6510223439) (lf 8412697194487219961932) (lf 6510223439) (lf 6510223439)) (node (lf 3187075) (lf 936849886958714892) (lf 3187075) (lf 3187075))) (node (node (lf 3691175955) (lf 981890277923356683) (lf 3691175955) (lf 3691175955)) (node (lf 1573049) (lf 900822184887795764) (lf 1573049) (lf 1573049)) (node (lf 6510321693) (lf 101165137092630) (lf 6510321693) (lf 6510321693)) (node (lf 3457325) (lf 7674755343157132083220) (lf 3457325) (lf 3457325))) (node (node (lf 720662262378037388) (lf 1026943867054456843) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953832472922519257092) (lf 8043645207327418089526) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062977070778040484) (lf 6124994647185017716744) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440987) (lf 7305676353091263610912) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 85770967367708) (lf 127558248497246) (lf 13221568645)) (node (lf 15302172804) (lf 8043699236229295472668) (lf 15302172804) (lf 15302172804)) (node (lf 42336231399437) (lf 918839885153534016) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 7674737322161552801800) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 8053489675) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719401) (lf 1053947873035026472) (lf 3288719401) (lf 3288719401)) (node (lf 8265082710607389065360) (lf 1035951066443415638) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 6051225691885624573972) (lf 3227913) (lf 3227913))) (node (node (lf 153933104447496) (lf 981894679258415176) (lf 153933104447496) (lf 153933104447496)) (node (lf 105565801365660) (lf 1053947873035026484) (lf 105565801365660) (lf 105565801365660)) (node (lf 14967070927) (lf 127554355683364) (lf 14967070927) (lf 14967070927)) (node (lf 3506491) (lf 6125057705276382412822) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 126451891093511) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 981884780365398070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 828747002958528520) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539297) (lf 828753601907441700) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 102258474024971) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 8412724189696705167388) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1035933475465379904) (lf 114912724033677) (lf 114912724033677)) (node (lf 135255098540210) (lf 666609714825691148) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805715081) (lf 1035927976698888203) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 119852807929896) (lf 3959873587) (lf 3959873587)) (node (lf 1613973) (lf 1035947769116541018) (lf 1613973) (lf 1613973)) (node (lf 3408153) (lf 720657308400746516) (lf 3408153) (lf 3408153))) (node (node (lf 120409073885339) (lf 1026932871938015243) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 112158239719476) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 5534653800828964536328) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 7231916392896497319958) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972919820304) (lf 1026906483658653724) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 8634103147273783115830) (lf 1646665) (lf 1646665)) (node (lf 15638249672) (lf 8191075019440519381000) (lf 15638249672) (lf 15638249672)) (node (lf 3285391) (lf 828755801064947750) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1044931881982099498) (lf 1106053)) (node (lf 6644097059) (lf 8264961085922410414108) (lf 6644097059) (lf 6644097059)) (node (lf 14027399305) (lf 981886979388653626) (lf 14027399305) (lf 14027399305)) (node (lf 15906726117) (lf 7453250292487068925960) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155085) (lf 100064886702132) (lf 1155085) (lf 1155085)) (node (lf 3288686629) (lf 128649974415400) (lf 3288686629) (lf 3288686629)) (node (lf 14966989007) (lf 1008916275747618888) (lf 14966989007) (lf 14966989007)) (node (lf 1007675) (lf 7305631306099873546252) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 1035930175722176523) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 837769590141796404) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 792710508083281932) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162407) (lf 936849887495585812) (lf 3162407) (lf 3162407))) (node (node (lf 10478164980977407000588) (lf 1008926169741606923) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 128650914381876) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 6493920521460625080328) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539277) (lf 6272613645666841002010) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409359877) (lf 85764591550475) (lf 1071984266475061296) (lf 1409359877)) (node (lf 3557105701) (lf 8486367050803601473564) (lf 3557105701) (lf 3557105701)) (node (lf 120410416439491) (lf 1053944575440011322) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911055) (lf 999900281473581064) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 123154631229492) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1008908577555300392) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 8412724216084984234060) (lf 6510223433) (lf 6510223433)) (node (lf 3260675) (lf 7674737324360576057356) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 1035933474257109003) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 1008908577555300404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 765696607303057434) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 1044949472692011028) (lf 3391797) (lf 3391797))) (node (node (lf 846764701413179532) (lf 1053965467167572064) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13490495683) (lf 900819986804178998) (lf 13490495683) (lf 13490495683)) (node (lf 1892455) (lf 675614715057192968) (lf 1892455) (lf 1892455)) (node (lf 3178845) (lf 891813892027105312) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11074183301) (lf 1035913685262712860) (lf 8191246189211708604484) (lf 11074183301)) (node (lf 56628540203047) (lf 8633995046589074866204) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140365) (lf 105561170034752) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007699) (lf 7674755336560062316552) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 864791193073483830) (lf 3288473613) (lf 3288473613)) (node (lf 4362477609) (lf 981894675969933352) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229187940496) (lf 1053967664244621398) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244301) (lf 828747003763834900) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1035937872303685643) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211743) (lf 981894675969933364) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 101166479269930) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 7305649325995941199894) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 128651921129578) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1053942375477067830) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 7453178234893030866952) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 1044928583044513828) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4899282953) (lf 112155286634507) (lf 4899282953) (lf 4899282953)) (node (lf 1333088032240467976) (lf 8486529180390187106332) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 936861435992506508) (lf 8265060189303468556360) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 5903633720499123699724) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 100064618807350) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 128649974693928) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1026943868396666976) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 8191075026037589147668) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 112158239719431) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 126450683002932) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 6124949611188743929864) (lf 7181459523) (lf 7181459523)) (node (lf 3211591) (lf 882806692101259286) (lf 3211591) (lf 3211591))) (node (node (lf 106113677893777) (lf 819740897712701468) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120437257) (lf 1053942376416755766) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992209000575549514) (lf 828752500516749320) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3441009) (lf 8781442903887011250214) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1044943976610185258) (lf 1597573)) (node (lf 15235063971) (lf 819740902141902876) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 102262635151418) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 7231916385199915925512) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 105562444922932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 164929965735972) (lf 100061329932328) (lf 164929965735972) (lf 164929965735972)) (node (lf 16040714443) (lf 1035937873511891016) (lf 16040714443) (lf 16040714443)) (node (lf 1933500) (lf 828753600296828940) (lf 1933500) (lf 1933500))) (node (node (lf 1220629) (lf 102263642062906) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277846) (lf 100061329932340) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122060489244874) (lf 936825696562053132) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408169) (lf 999880487445446676) (lf 3408169) (lf 3408169))) (node (node (lf 103914654638235) (lf 1026940571136852058) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161633475) (lf 837769592020877366) (lf 14161633475) (lf 14161633475)) (node (lf 130307497681093) (lf 7305577260705321746440) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260753) (lf 828753601236353050) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483134469) (lf 819740903148535836) (lf 909834889216999492) (lf 2483134469)) (node (lf 6778429477) (lf 900805693153017884) (lf 6778429477) (lf 6778429477)) (node (lf 8634004080183119200394) (lf 8265042170506912530496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 24696963152) (lf 909801896486092808) (lf 24696963152) (lf 24696963152))) (node (node (lf 1433739) (lf 126452897726516) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 102262634922024) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 1026932873280389196) (lf 114912858317001) (lf 114912858317001)) (node (lf 3350935) (lf 6493929535256949604372) (lf 3350935) (lf 3350935))) (node (node (lf 100065692762246) (lf 105561169854475) (lf 100065692762246) (lf 100065692762246)) (node (lf 103366643826858) (lf 102262634922036) (lf 103366643826858) (lf 103366643826858)) (node (lf 105784551419033653416149022) (lf 792721503199559712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 7305604289999667413014) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 123154631426144) (lf 6375612447) (lf 6375612447)) (node (lf 13758963909) (lf 8633977046484216512566) (lf 13758963909) (lf 13758963909)) (node (lf 61029808136231) (lf 7674521149379438624776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 1053928084040663068) (lf 7674755370644922777670) (lf 73735)) (node (lf 127005875298467) (lf 1035913683047989276) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249052440094493409292) (lf 8634058116775067467840) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 679987) (lf 1044949471886704648) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 100064618528822) (lf 5435957257) (lf 5435957257)) (node (lf 11879694480) (lf 109959216431144) (lf 11879694480) (lf 11879694480)) (node (lf 5839151123) (lf 128650914381910) (lf 5839151123) (lf 5839151123)) (node (lf 3211535) (lf 7674539170375017906196) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 109960223457352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893667069982) (lf 1053952271081603124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738600452128) (lf 127555160989744) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408193) (lf 828753600967917590) (lf 3408193) (lf 3408193))) (node (node (lf 6509830175) (lf 819740897712603164) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821735768159698950) (lf 8486484158687564480566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8781695141208057757862) (lf 6051252706886319079432) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424615) (lf 891813892295540772) (lf 3424615) (lf 3424615)))) (node (node (node (lf 900799099506311300) (lf 123154362794024) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959808043) (lf 1035913684256079900) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 981894675970048072) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 900822189384204346) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703204) (lf 1035947767908483112) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104419007622332438) (lf 1035953266674679908) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3375389) (lf 1044925283435839508) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 119855827861590) (lf 1286173) (lf 1286173)) (node (lf 106115221553312) (lf 1026940568519524404) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 7231754255613330292744) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 127555698081814) (lf 3342663) (lf 3342663))) (node (node (lf 864779649745649808) (lf 918820090991247388) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 114912455614661) (lf 8265006138411358617658) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245323) (lf 1044925282630533128) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539313) (lf 909828290939273254) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 127554489401382) (lf 286725)) (node (lf 1008911880453062800) (lf 1035913683047710748) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512009) (lf 8412616119798322495546) (lf 13490512009) (lf 13490512009)) (node (lf 131407411765419) (lf 7305658325498614562824) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 221195) (lf 128649974317067) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 109955995041832) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 8265123239698251857992) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 1008908577555300359) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680279) (lf 123153356161064) (lf 34638307680279) (lf 34638307680279)) (node (lf 52233044189211) (lf 675614719150833672) (lf 52233044189211) (lf 52233044189211)) (node (lf 3522845) (lf 6494019607249497178132) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 126452897726550) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1035951066443415604) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 1044912088490803208) (lf 15772442819) (lf 15772442819)) (node (lf 3260747) (lf 1044942875756363798) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 3539325) (lf 936849889374634032) (lf 1335435)) (node (lf 15235113123) (lf 8412553052910864777244) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 8412724206189379584058) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 1044931879700398088) (lf 7449927727) (lf 7449927727))) (node (node (lf 7526974222789667537028) (lf 119852807651335) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1053942375476805672) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 1053954470104973388) (lf 44535523156041) (lf 44535523156041)) (node (lf 1949918) (lf 882806691430170636) (lf 1949918) (lf 1949918))) (node (node (lf 10537312389) (lf 105562176667712) (lf 10537312389) (lf 10537312389)) (node (lf 12886417590) (lf 1053942375476805684) (lf 12886417590) (lf 12886417590)) (node (lf 6241869901) (lf 936830094608564244) (lf 6241869901) (lf 6241869901)) (node (lf 3375405) (lf 7674737328758622568468) (lf 3375405) (lf 3375405))) (node (node (lf 103914654638229) (lf 119854821228555) (lf 103914654638229) (lf 103914654638229)) (node (lf 55530505150531) (lf 837769594302578742) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474179749) (lf 5682272789415183171592) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490135) (lf 1044925284241145888) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 900805696709787676) (lf 936859785516154954) (lf 9463472261)) (node (lf 125355399856260) (lf 8633977032190565351452) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 8043699256020504772672) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 8191237149027105013768) (lf 958563) (lf 958563))) (node (node (lf 1433759) (lf 128652189450292) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1008911876090232872) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1053962166686400598) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 7674521155976508391444) (lf 3383707) (lf 3383707))) (node (node (lf 2214780937) (lf 109956934729739) (lf 2214780937) (lf 2214780937)) (node (lf 12953559227) (lf 1008911876090232884) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 792723702222815268) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391803) (lf 7305631311597431685142) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 125352379449355) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 8412634131997808754742) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643271) (lf 6051225685288554807304) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473761) (lf 8191246169420499304480) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1237127) (lf 3489988619) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 8486484144393913319452) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 8634103152771341254720) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 1008906381418037302) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 1035940071326973992) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 8634103167064992415834) (lf 14698569875) (lf 14698569875)) (node (lf 3178773) (lf 6272613642368306118676) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 981896878281670732) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028256) (lf 1026932871938015284) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101206689) (lf 15570763899) (lf 15101206689) (lf 15101206689)) (node (lf 3547567) (lf 6494019608349008805910) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 85767678656540) (lf 6509830161) (lf 6509830161)) (node (lf 1035937878814244998) (lf 8634085132875273601078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 7305631303900850290696) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457387) (lf 7305793448880598712356) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 828759099868315690) (lf 548883)) (node (lf 6644080675) (lf 7379517370382741323804) (lf 6644080675) (lf 6644080675)) (node (lf 13490495625) (lf 8265060181606887161914) (lf 13490495625) (lf 13490495625)) (node (lf 1071986469458493610) (lf 828755799051681800) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269899) (lf 9329115176) (lf 1269899) (lf 1269899)) (node (lf 1053944579064422538) (lf 123151745187880) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7449731143) (lf 981894677983346760) (lf 7449731143) (lf 7449731143)) (node (lf 25233924212) (lf 6125039685380314759180) (lf 25233924212) (lf 25233924212))) (node (node (lf 14161191059) (lf 1026922978682372154) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1053968763756265512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 693631316683603980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277089) (lf 7674638249566820237332) (lf 3277089) (lf 3277089))) (node (node (lf 10477894764999764770828) (lf 128649974693899) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 125352379449396) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 6051198663690790535176) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440973) (lf 1044949472826228758) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597603) (lf 112159246352395) (lf 7305793455477668479024) (lf 1597603)) (node (lf 3557072931) (lf 864776896133988380) (lf 3557072931) (lf 3557072931)) (node (lf 120410282221763) (lf 8634103149472806371386) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 891813890416492552) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044590002182) (lf 123151745187847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 918836583665713192) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 8486484170782192386124) (lf 5436448841) (lf 5436448841)) (node (lf 3195139) (lf 999900281742016524) (lf 3195139) (lf 3195139))) (node (node (lf 5838659603) (lf 981890281211904064) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 918836583665713204) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 82471626981398) (lf 6241755165) (lf 6241755165)) (node (lf 3506477) (lf 8191264177221939052564) (lf 3506477) (lf 3506477))) (node (node (lf 846764701413228692) (lf 1026943869671735392) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 97926681079912863791333380) (lf 8412580088802280210486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044961022799544484) (lf 6272568599774962565128) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473755) (lf 7231916398394055458848) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 981870489734168604) (lf 130857454469230) (lf 10000375941)) (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 981890277923536960) (lf 51132458688525) (lf 51132458688525)) (node (lf 974931) (lf 8191246156226359771144) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 9329115188) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 105561169854504) (lf 4362477609) (lf 4362477609)) (node (lf 941365585509941392) (lf 1053965465221333078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217))) (node (node (lf 153933775552520) (lf 1008916276754251848) (lf 153933775552520) (lf 153933775552520)) (node (lf 35738356244535) (lf 105561169854516) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 792724802137096230) (lf 14967070879) (lf 14967070879)) (node (lf 3522875) (lf 6272631657866327261206) (lf 3522875) (lf 3522875))) (node (node (lf 14966595743) (lf 126452897874022) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 1008906378532274230) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 693629113566707720) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195235) (lf 7674593222366639472676) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4899020805) (lf 102263909990440) (lf 4899020805) (lf 4899020805)) (node (lf 26940786663433) (lf 8486511165991677591580) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 1053947873974894656) (lf 130306155323533) (lf 130306155323533)) (node (lf 991349) (lf 7305577262904345001996) (lf 991349) (lf 991349))) (node (node (lf 11879456905) (lf 1053942377423388726) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 123151745466408) (lf 12550856883) (lf 12550856883)) (node (lf 14094467220) (lf 1053962167626055770) (lf 14094467220) (lf 14094467220)) (node (lf 3490073) (lf 7231844334202947633172) (lf 3490073) (lf 3490073))) (node (node (lf 120409073901723) (lf 1035940071326973963) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 119852807929908) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939)) (node (lf 3293509) (lf 7305703369191469744150) (lf 3293509) (lf 3293509))) (node (node (lf 106113677910173) (lf 1035913683047612444) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 1026920778652483638) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638233288) (lf 1044923083607244808) (lf 15638233288) (lf 15638233288)) (node (lf 3342703) (lf 828759099599880230) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 909828291207708714) (lf 1138821)) (node (lf 11208532131) (lf 8412535038512355262492) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 1008908577555529786) (lf 15638012041) (lf 15638012041)) (node (lf 15906726093) (lf 8191120055436793167880) (lf 15906726093) (lf 15906726093))) (node (node (lf 5167521805) (lf 102263641554996) (lf 5167521805) (lf 5167521805)) (node (lf 3288686605) (lf 8053489704) (lf 3288686605) (lf 3288686605)) (node (lf 16040730831) (lf 8486529204579442917448) (lf 16040730831) (lf 16040730831)) (node (lf 1007709) (lf 7674566187574735667212) (lf 1007709) (lf 1007709))) (node (node (lf 12013756563) (lf 1053944576446644282) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 864791188308672564) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 792710508485935116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 127555698065428) (lf 3211559) (lf 3211559))) (node (node (lf 10478164982626875768844) (lf 1008926172627337306) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13624729795) (lf 7084387493895012302902) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245796859940) (lf 828743704423596040) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3178833) (lf 720660606935629850) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 85771235426332) (lf 114361557975102) (lf 2483101701)) (node (lf 6778331173) (lf 8633941003393546321948) (lf 6778331173) (lf 6778331173)) (node (lf 129207314800843) (lf 7527172407557188288576) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 127555697967112) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 125351036878855) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1026922976333217832) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 8634085144969901506636) (lf 5436416017) (lf 5436416017)) (node (lf 3285391) (lf 5682272796012252938260) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 1053947873035026443) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104749883086422042) (lf 1026922976333217844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001999) (lf 909811795379175450) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424565) (lf 1044957169273520148) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 1053965465221333003) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 8043681236124437119030) (lf 13758931139) (lf 13758931139)) (node (lf 61029808365639) (lf 7231799291609604079624) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342685) (lf 999900283084193824) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13221666949) (lf 1035913683047514123) (lf 1044943978355015748) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 918820093944234012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249052440094493458500) (lf 8265123235300205346880) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1007667) (lf 8191264170624869285896) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 4362477585) (lf 1008916274136809512) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 125352379449430) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 693635710636474388) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 1053952273028038728) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 1008916274136809524) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332555735073) (lf 101166881873968) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309887) (lf 7674584207470803320854) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 128650914381835) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 100063611895862) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 7674539163777948139528) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 828759099465662500) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605864921497911300) (lf 9060401192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732491784) (lf 8634103132980131954716) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062963875027697804) (lf 8412634141893413404744) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147495) (lf 6051207673089068548108) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 100063611633675) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 8053768232) (lf 12550824083) (lf 12550824083)) (node (lf 65426780905495) (lf 8634112177562782056544) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277083) (lf 1044923084412551188) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539944263818) (lf 112159246712908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115490054320) (lf 128649974693940) (lf 106115490054320) (lf 106115490054320)) (node (lf 106993846205060452603936802) (lf 6272523563778688778248) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3227975) (lf 891813891356016662) (lf 3227975) (lf 3227975))) (node (node (lf 123705863938193) (lf 837755296490618908) (lf 123705863938193) (lf 123705863938193)) (node (lf 1477224663142154308) (lf 7527136375461634375738) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13355992209000575549482) (lf 7231862342004387381256) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3457393) (lf 101166210334758) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 101166881423408) (lf 1204359)) (node (lf 11476983971) (lf 7379535384781250838556) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 8265123232001670463546) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960551) (lf 7305703361494888349704) (lf 7449960551) (lf 7449960551))) (node (node (lf 112709673787525) (lf 109960223064116) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279309082636) (lf 981884780365135912) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 14966972615) (lf 1053952272021405768) (lf 14966972615) (lf 14966972615)) (node (lf 16577847519) (lf 7453250294686092181516) (lf 16577847519) (lf 16577847519))) (node (node (lf 3556941843) (lf 102262634921995) (lf 3556941843) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 981884780365135924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244826) (lf 675621316220600340) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424553) (lf 127553281441812) (lf 3424553) (lf 3424553))) (node (node (lf 86322065875085) (lf 1035947770123173978) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8043618185729653817398) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681061) (lf 7453151213295266594824) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342673) (lf 828755800259641370) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 819740903416971292) (lf 936856486981271620) (lf 4630618117)) (node (lf 6778298373) (lf 8043681221830785957916) (lf 6778298373) (lf 6778298373)) (node (lf 8634058124478226456714) (lf 8412616123096857378880) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 24696963120) (lf 936823494652968968) (lf 24696963120) (lf 24696963120))) (node (node (lf 1695883) (lf 126450682724363) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 900825483422728232) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 8634112166567665778764) (lf 123709085573325) (lf 123709085573325)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251))) (node (node (lf 100066162565254) (lf 105562445381696) (lf 100066162565254) (lf 100066162565254)) (node (lf 103366643826842) (lf 900825483422728244) (lf 103366643826842) (lf 103366643826842)) (node (lf 12913153249393756454942) (lf 792721503602212896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 6051252714582900473878) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 1035953265466703883) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 900819989085880374) (lf 125907840344261) (lf 125907840344261)) (node (lf 65427854647335) (lf 8191029983444245594120) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342687) (lf 7674728328156437577760) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 85770967646236) (lf 8191264204709729747014) (lf 188423)) (node (lf 127005875364007) (lf 1053928081825906716) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 981890279936835648) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 1044957168468213768) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 100064886964278) (lf 3288604689) (lf 3288604689)) (node (lf 105564995960976) (lf 112155958018088) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794259) (lf 8412724223781565628506) (lf 1794259) (lf 1794259)) (node (lf 3244303) (lf 8191048004439824875540) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 109959216431115) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732412989545260630046) (lf 109959216431156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457250336) (lf 12349038654) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440961) (lf 7231871356900223533078) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 837755296490520604) (lf 4362346525) (lf 4362346525)) (node (lf 127007083520195) (lf 8634058111277509328950) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076843046387410583718) (lf 6125039683181291503624) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 909828290805055524) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109960357789828) (lf 125353386082344) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959775267) (lf 1053928082765594652) (lf 3959775267) (lf 3959775267)) (node (lf 5436465227) (lf 1026930672914841672) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 918836587625283642) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460461703188) (lf 1053962166686400552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12618104422856248573974) (lf 1053967665184194660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3391773) (lf 6494001592850987663380) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236565) (lf 119856096297046) (lf 18143888236565) (lf 18143888236565)) (node (lf 869298094524989600) (lf 1035947767908483124) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789603) (lf 7305541231908302716936) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 891795194289569814) (lf 3457353) (lf 3457353))) (node (node (lf 1008894837821505680) (lf 85767678754844) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490512069) (lf 864793391090106426) (lf 13490512069) (lf 13490512069)) (node (lf 131407546245291) (lf 6272640657369000624136) (lf 131407546245291) (lf 131407546245291)) (node (lf 3359091) (lf 936849888703545382) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 7305793449980110340134) (lf 548869)) (node (lf 1335331) (lf 1053928081825628188) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 8633977048683239768122) (lf 128106595147913) (lf 128106595147913)) (node (lf 129207851638955) (lf 7674593206973476683784) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 352267) (lf 128652189450280) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 112155286732840) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 8412697192288196706376) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161204) (lf 828747003226963980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1035953265466703912) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 101164197568520) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178785) (lf 7453250299084138692628) (lf 3178785) (lf 3178785))) (node (node (lf 51129505521685) (lf 126450683002891) (lf 51129505521685) (lf 51129505521685)) (node (lf 5570617411) (lf 1053965465221333044) (lf 5570617411) (lf 5570617411)) (node (lf 15772442787) (lf 5534689829625983565832) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 7674737329858134196246) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 3383707) (lf 127555698294832) (lf 1597579)) (node (lf 8338730055520019054755) (lf 837755300651417628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 8486511182484352008250) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503516619794991923246) (lf 8781442887394336833544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918813498284261508) (lf 119855827861556) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719403) (lf 100063611633704) (lf 3288719403) (lf 3288719403)) (node (lf 5436465229) (lf 112158239801420) (lf 5436465229) (lf 5436465229)) (node (lf 16510730462) (lf 891813890684928012) (lf 16510730462) (lf 16510730462))) (node (node (lf 85771907383428) (lf 105558888153099) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515702) (lf 100063611633716) (lf 1515702) (lf 1515702)) (node (lf 6241869853) (lf 747680009770287126) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 8191246162823429537812) (lf 3391789) (lf 3391789))) (node (node (lf 103914654638221) (lf 119856096542810) (lf 103914654638221) (lf 103914654638221)) (node (lf 55530505183301) (lf 7379562420672666271798) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 5903633718300100444168) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 828753601639006240) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 918820094950866972) (lf 127556906319946) (lf 10000343173)) (node (lf 125355399856260) (lf 900805695434719260) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 8265060184905422045248) (lf 51132727140427) (lf 51132727140427)) (node (lf 958547) (lf 1044942874816839688) (lf 958547) (lf 958547))) (node (node (lf 1695903) (lf 8053489671) (lf 1695903) (lf 1695903)) (node (lf 3288719401) (lf 1026926274868150312) (lf 3288719401) (lf 3288719401)) (node (lf 123709085524113) (lf 119854821228630) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178761) (lf 8191029990041315360788) (lf 3178761) (lf 3178761))) (node (node (lf 2214764553) (lf 981894675969933319) (lf 2214764553) (lf 2214764553)) (node (lf 12685107357) (lf 1026926274868150324) (lf 12685107357) (lf 12685107357)) (node (lf 15101321423) (lf 792723702625468452) (lf 15101321423) (lf 15101321423)) (node (lf 3440955) (lf 7674566193072293806102) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 125353654681700) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 8633995060882726027318) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 6125012661583527231496) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490145) (lf 1044943975939096608) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 100064618266664) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 8634058096983858167836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 1026926276210622528) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 6124985642184786214924) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1026920779659116598) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1053954470104891432) (lf 3959857203) (lf 3959857203)) (node (lf 1728709) (lf 1026940569861783642) (lf 1728709) (lf 1728709)) (node (lf 3227925) (lf 6493974571253223391252) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 1008918475777507404) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187619047604256) (lf 1035940071326974004) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709957996704) (lf 127556637384774) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178821) (lf 7305676347593705472022) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 981870486713860124) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177416278150) (lf 1008906380142968886) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638249700) (lf 7453205256490795139080) (lf 15638249700) (lf 15638249700)) (node (lf 3506539) (lf 7674737337554715590692) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 7453277332776530870314) (lf 548899)) (node (lf 2886000675) (lf 7527091322972686172188) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 8412634134196832010298) (lf 128106595131529) (lf 128106595131529)) (node (lf 1062978719843958954) (lf 7231889363602151653384) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1400971) (lf 100064618266676) (lf 1400971) (lf 1400971)) (node (lf 1053944578863022218) (lf 125351036878888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027448523) (lf 8412724213885960978504) (lf 14027448523) (lf 14027448523)) (node (lf 1007723) (lf 6272613637970259607564) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 1026922976333217803) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 126451891093544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 720652914045222924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293473) (lf 1044931880505704468) (lf 3293473) (lf 3293473))) (node (node (lf 10478164982626875818004) (lf 9060679766) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13624713411) (lf 1053968763756265524) (lf 13624713411) (lf 13624713411)) (node (lf 1603345245797105732) (lf 6124985639985762959368) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3457357) (lf 6051252716781923729434) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 9060401163) (lf 7674737344151785357360) (lf 7158066364012550996100)) (node (lf 6778298403) (lf 8043645193033766928412) (lf 6778298403) (lf 6778298403)) (node (lf 129206375243971) (lf 1026922977675739194) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943823) (lf 909828288926007304) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187979) (lf 123154362794036) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 102260353220648) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 8634058123372137234508) (lf 6510223437) (lf 6510223437)) (node (lf 3219847) (lf 127555697999884) (lf 3219847) (lf 3219847))) (node (node (lf 3691241495) (lf 1008911878707740736) (lf 3691241495) (lf 3691241495)) (node (lf 34638576050203) (lf 102260353220660) (lf 34638576050203) (lf 34638576050203)) (node (lf 12839366271999406604316) (lf 882787998591647766) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3522861) (lf 1044946174157078548) (lf 3522861) (lf 3522861))) (node (node (lf 846764701413228684) (lf 1035951068658057312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940559313576148996) (lf 8633941017687197483062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062975421309026468) (lf 6493929528659879837704) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490139) (lf 7305703374689027883040) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 981870490002604060) (lf 127556636950590) (lf 11074117765)) (node (lf 56628540153895) (lf 8412634117704157593628) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140421) (lf 1008911876090413120) (lf 51132727140421) (lf 51132727140421)) (node (lf 974899) (lf 1044943974328483848) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 837769595309211702) (lf 1140957193) (lf 1140957193)) (node (lf 401449) (lf 918844280247222312) (lf 401449) (lf 401449)) (node (lf 1008921229322190992) (lf 123153356161110) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 6272586620770541846548) (lf 3178765) (lf 3178765))) (node (node (lf 153933775536136) (lf 1026930672914726919) (lf 153933775536136) (lf 153933775536136)) (node (lf 35738356244527) (lf 918844280247222324) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 127554489901094) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211583) (lf 6493992586751244533782) (lf 3211583) (lf 3211583))) (node (node (lf 10671579287) (lf 126451891093515) (lf 10671579287) (lf 10671579287)) (node (lf 47833655337027) (lf 1026920777310191670) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608413863) (lf 7231817306008113594376) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375461) (lf 1044926384021225508) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2751602697) (lf 105557411561483) (lf 2751602697) (lf 2751602697)) (node (lf 26940786647049) (lf 8634085118581622439964) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 918844280918343752) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 7674512144379207122956) (lf 958565) (lf 958565))) (node (node (lf 14026940553) (lf 1053942375476805643) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 125351037157416) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 8486529217773582450784) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162395) (lf 7305631310497920057364) (lf 3162395) (lf 3162395))) (node (node (lf 120409073868947) (lf 1053954472051294284) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 123151745466420) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778806339) (lf 5903588682303826657288) (lf 6778806339) (lf 6778806339)) (node (lf 3342661) (lf 7674638250666331865110) (lf 3342661) (lf 3342661))) (node (node (lf 123705863954589) (lf 1053928081825529884) (lf 123705863954589) (lf 123705863954589)) (node (lf 40136939708425) (lf 8634112154473037873206) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 6272631650169745866760) (lf 1925227) (lf 1925227)) (node (lf 3375473) (lf 7305703377987562766374) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 127555698245674) (lf 1204357)) (node (lf 11476967587) (lf 8486322014807327686684) (lf 11476967587) (lf 11476967587)) (node (lf 8560226109437932765320) (lf 1026922976333447226) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 1044928581165465608) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167489029) (lf 105562176487476) (lf 5167489029) (lf 5167489029)) (node (lf 2885984269) (lf 864791188308672552) (lf 2885984269) (lf 2885984269)) (node (lf 13893198023) (lf 8634103157169387765832) (lf 13893198023) (lf 13893198023)) (node (lf 208915397509212) (lf 828752500785184780) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 14161240211) (lf 1053944574500093963) (lf 14161240211) (lf 14161240211)) (node (lf 828762948696850582) (lf 900819985864507444) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245066907) (lf 101164465954828) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 891794094777942036) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 1026940570868416602) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 7379535399074901999670) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132963) (lf 666607515802435592) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211601) (lf 828752501724708890) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 85770967089180) (lf 15570763838) (lf 4630585349)) (node (lf 55528894308389) (lf 864776898415689756) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314768067) (lf 900825484362317888) (lf 129207314768067) (lf 129207314768067)) (node (lf 1076488969238724782) (lf 1071957875511640072) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695889) (lf 125353386082356) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1035930175722176552) (lf 7449600047) (lf 7449600047)) (node (lf 6510223377) (lf 1008918474770874444) (lf 6510223377) (lf 6510223377)) (node (lf 3318163) (lf 5903633724897170210836) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 1053947875249963072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916399583387) (lf 1035930175722176564) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001951) (lf 936833393143447578) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473717) (lf 828747003898052630) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 123154362990688) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 8265042165009354391606) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808365607) (lf 7305586267904576503816) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162463) (lf 127555698163744) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221798021) (lf 1053928083772227612) (lf 8191291225207982391364) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 981870486714236956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249052440094493458444) (lf 8412697187890150195264) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 811091) (lf 1044946173351772168) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 918834388602028086) (lf 2214731785) (lf 2214731785)) (node (lf 105564995960976) (lf 1026930672914726952) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107619411) (lf 1053968763756265558) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 7305604288900155785236) (lf 3326221) (lf 3326221))) (node (node (lf 50031738707987) (lf 1053952271081603083) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732417495893935570974) (lf 1026930672914726964) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457348688) (lf 101166881923120) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 1044925283570057238) (lf 3350935) (lf 3350935))) (node (node (lf 2214846493) (lf 128652189565034) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 8265123229802647207990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 8191047997842755108872) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539301) (lf 1044931881579446308) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79174032212100) (lf 119855827861544) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 1026906485001322524) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 8633995070778330677320) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147479) (lf 6272568601973985820684) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 864793392365174842) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 1008926169741606952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104422856248672326) (lf 1035951067651424352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293467) (lf 7305649324896429572116) (lf 3293467) (lf 3293467))) (node (node (lf 8043618171440365453450) (lf 112158239719435) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115490054304) (lf 8053768244) (lf 106115490054304) (lf 106115490054304)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 936849887629803542) (lf 3260743) (lf 3260743))) (node (node (lf 123708011454621) (lf 864776894657495068) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477224663142154248) (lf 864793388808405050) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13355992209000575352874) (lf 7674584199774221926408) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 882806693846089776) (lf 1335431)) (node (lf 12013854883) (lf 7527109337371195686940) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 8412697184591615311930) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 7453277314084833198088) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479126669) (lf 112159246352436) (lf 112710479126669) (lf 112710479126669)) (node (lf 164929965735948) (lf 1008906378532012072) (lf 164929965735948) (lf 164929965735948)) (node (lf 16040714439) (lf 981896874993303628) (lf 16040714439) (lf 16040714439)) (node (lf 16510730462) (lf 1044928581433901068) (lf 16510730462) (lf 16510730462))) (node (node (lf 3557007381) (lf 102263910498362) (lf 3557007381) (lf 3557007381)) (node (lf 1107986675685179542) (lf 1008906378532012084) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122060489179290) (lf 693635714730115092) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457321) (lf 7305793440084505690132) (lf 3457321) (lf 3457321))) (node (node (lf 103914386186389) (lf 1035947767908483083) (lf 103914386186389) (lf 103914386186389)) (node (lf 8338874188302428700867) (lf 8264979114614571089974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 7674512142180183867400) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 828759098794573850) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 837755301658050588) (lf 127556503666756) (lf 2483200005)) (node (lf 55528894275589) (lf 8265042150715703230492) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058123378647646346) (lf 8486403099391829803072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 202317522141232) (lf 127552476135432) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1302663) (lf 128649974415367) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 918839882200645672) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573321) (lf 1035940072535146572) (lf 123709085573321) (lf 123709085573321)) (node (lf 3482023) (lf 675621312126959636) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 918844284475113544) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103366643761306) (lf 918839882200645684) (lf 103366643761306) (lf 103366643761306)) (node (lf 12913153249393488019486) (lf 101165808132128) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408183) (lf 6493974572352735019030) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 1053967666190827620) (lf 4228112411) (lf 4228112411)) (node (lf 15369576645) (lf 918834385313693750) (lf 15369576645) (lf 15369576645)) (node (lf 13208400242012121219142) (lf 1044917586049024008) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375457) (lf 8191237162221244547104) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 85769960259595) (lf 8191291226307494019142) (lf 319495)) (node (lf 819750800901554310) (lf 85769960734748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323595) (lf 8412724209487914467392) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 1071984263790706696) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 981884783385329718) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 981896874993221672) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728707) (lf 8634085152666482901082) (lf 1728707) (lf 1728707)) (node (lf 3260687) (lf 1044919785877618708) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 109960491892808) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 112155958018100) (lf 1581121) (lf 1581121)) (node (lf 1585320401323032608) (lf 108864000188486) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3473729) (lf 7305658333195195957270) (lf 3473729) (lf 3473729))) (node (node (lf 6509830173) (lf 864776894657396764) (lf 6509830173) (lf 6509830173)) (node (lf 127007486189767) (lf 981884782378696758) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 6493974564656153624584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 999900283352629284) (lf 3359083) (lf 3359083)))) (node (node (node (lf 109960827576454) (lf 125351036780555) (lf 109960827576454) (lf 109960827576454)) (node (lf 7181131819) (lf 100059182432296) (lf 7181131819) (lf 7181131819)) (node (lf 5436465223) (lf 1035937872303800392) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 7674521151578461880332) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 918836587893719098) (lf 5570207763) (lf 5570207763)) (node (lf 11363716796102272647188) (lf 119854821228584) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843401) (lf 1053968764695822438) (lf 1843401) (lf 1843401)) (node (lf 3440925) (lf 828753600833699860) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 123154362794070) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1053962166686400564) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 7453115184498247565320) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 7305793441184017317910) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453079196) (lf 981870486713958428) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595147973) (lf 7527172404258653405242) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900137643) (lf 6494001586253917896712) (lf 130307900137643) (lf 130307900137643)) (node (lf 3391859) (lf 999900283486847014) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548871) (lf 3408249) (lf 7674737338654227218470) (lf 548871)) (node (lf 2617548835) (lf 85769960456220) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 900822188109135930) (lf 14027399365) (lf 14027399365)) (node (lf 1071986469458690250) (lf 1044926382142177288) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 614411) (lf 9060679720) (lf 614411) (lf 614411)) (node (lf 837765199679471754) (lf 5771788328) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731147) (lf 8486484168583169130568) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 693631312589963276) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 1008908577555300363) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1053967664244621352) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 127552476585992) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7674611227969055965204) (lf 3211553) (lf 3211553))) (node (node (lf 51129505521677) (lf 126453166162006) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644359235) (lf 123153356161076) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 5682263782215928414216) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375437) (lf 8191246163922941165590) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 9060024331) (lf 1071957878195994672) (lf 1335443)) (node (lf 1351717) (lf 7379562406379015110684) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 8634085135074296856634) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943847) (lf 101164197068808) (lf 16040943847) (lf 16040943847))) (node (node (lf 918820095555379338) (lf 119852807651339) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288719399) (lf 864793387331960872) (lf 3288719399) (lf 3288719399)) (node (lf 5436465225) (lf 8265123241897275113548) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 909828289194442764) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 105562445103168) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 864793387331960884) (lf 12886417590) (lf 12886417590)) (node (lf 6510321741) (lf 101165137043478) (lf 6510321741) (lf 6510321741)) (node (lf 3440941) (lf 1044943975133790228) (lf 3440941) (lf 3440941))) (node (node (lf 103914386137229) (lf 1026943869403299936) (lf 103914386137229) (lf 103914386137229)) (node (lf 55530236715013) (lf 864791189785149494) (lf 55530236715013) (lf 55530236715013)) (node (lf 1062977070778040516) (lf 6051207670890045292552) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391835) (lf 7305658338692754096160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 918820095219302428) (lf 127557308973136) (lf 11074084997)) (node (lf 125355399856260) (lf 918820091662532636) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 8412634137495366893632) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 7453376393276635529224) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 9060679732) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 1035933474257109032) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322191048) (lf 1026943867054456918) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211529) (lf 1044917586854330388) (lf 3211529) (lf 3211529))) (node (node (lf 153933775552532) (lf 981894675969933323) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953559197) (lf 1035933474257109044) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 936838890701586468) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 1044923084546768918) (lf 3473723) (lf 3473723))) (node (node (lf 10805829787) (lf 1053968763756265483) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 918834387595395126) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777095) (lf 6272586614173472079880) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 1044949473497317408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 102263641554984) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 981870488727535644) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 8634112159970596012096) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 6272559594774731063308) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 1035927978913873974) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 112158239719464) (lf 3557187603) (lf 3557187603)) (node (lf 1728661) (lf 8634112174264247173210) (lf 1728661) (lf 1728661)) (node (lf 3227927) (lf 828750302298767380) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 1008918476045942860) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 1053954470104891444) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 828759098526138390) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293649) (lf 1008892084880736284) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035941177349128326) (lf 8486529194683838267446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108541542600) (lf 7674566185375712411656) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539307) (lf 1044943976207532068) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 7674638261661448142890) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 8043600157037493141532) (lf 3422871587) (lf 3422871587)) (node (lf 15638077641) (lf 918836586618650682) (lf 15638077641) (lf 15638077641)) (node (lf 1071985919098699946) (lf 7305676339897124077576) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1663115) (lf 100059182432267) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 126450682724392) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 8634085142770878251080) (lf 14027448519) (lf 14027448519)) (node (lf 1007707) (lf 720652910354235404) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 1035930177937129530) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 128650914381864) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 738667312957390860) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326241) (lf 891813891221798932) (lf 3326241) (lf 3326241))) (node (node (lf 10478164982626875817996) (lf 8053768203) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161584323) (lf 126451891093556) (lf 14161584323) (lf 14161584323)) (node (lf 1603345245797105700) (lf 6272559592575707807752) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3490125) (lf 6125039693076896153626) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 9329115143) (lf 1044943977012838448) (lf 872488965)) (node (lf 55528894275619) (lf 8412580074508629049372) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314784459) (lf 1035930176930496570) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 936849886690279432) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187975) (lf 123151745187851) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 981886979388424232) (lf 4228243499) (lf 4228243499)) (node (lf 5436448785) (lf 981896877006602316) (lf 5436448785) (lf 5436448785)) (node (lf 3227907) (lf 7305793435686459179020) (lf 3227907) (lf 3227907))) (node (node (lf 5838725143) (lf 1026926274868150283) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751532957909034) (lf 981886979388424244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 765696606900404250) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 8191291198819703324692) (lf 3375413) (lf 3375413))) (node (node (lf 846763051944411276) (lf 1035951066443415563) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 112713432342723) (lf 864791192066850870) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062977070777794724) (lf 828744803935240200) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3539291) (lf 882806692772347936) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 1026906486276390940) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 56628540137507) (lf 8486421093999130017820) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 1026926274868330560) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 8781541966586139164680) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 837769595577647158) (lf 2214731789) (lf 2214731789)) (node (lf 532529) (lf 109956934729768) (lf 532529) (lf 532529)) (node (lf 1008921229322158224) (lf 1035953265466703958) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195149) (lf 6493947549655459119124) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1026930672914726923) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 109956934729780) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 101166479220778) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 828752501456273430) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 126453166309478) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 1035927976699150390) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 7305604282303086018568) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 828755800930730020) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4899086345) (lf 109960223064104) (lf 4899086345) (lf 4899086345)) (node (lf 1333091880732508196) (lf 1008892086491807772) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062963875027697860) (lf 8043699260418551283784) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958517) (lf 5682272791614206427148) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 1053942377691824182) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 126450683002920) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 8634103170363527299168) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 7674566191972782178324) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 1053954470104891403) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557105825) (lf 125351037157428) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181492323) (lf 6051162634893771505672) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 8781442895090918227990) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454623) (lf 85769960357916) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453641) (lf 1035927977907241014) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408241) (lf 1044931881713664038) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 7674737340853250474026) (lf 1335429)) (node (lf 12013838499) (lf 8633895967397272535068) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1035930175722405946) (lf 1663051) (lf 1663051)) (node (lf 130307833233612) (lf 828759097586614280) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5167620109) (lf 105557411659787) (lf 5167620109) (lf 5167620109)) (node (lf 3288637453) (lf 918834384642424872) (lf 3288637453) (lf 3288637453)) (node (lf 14966972619) (lf 1026930674257133640) (lf 14966972619) (lf 14966972619)) (node (lf 1941693) (lf 1044925282898968588) (lf 1941693) (lf 1941693))) (node (node (lf 7748434236364146507923) (lf 1053944576715079738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685277862) (lf 918834384642424884) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245001371) (lf 909804098797781004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 909808493555859476) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 1026940568519524363) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 7527109351664846848054) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 7231790284410349322248) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 1044925283838492698) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 85771235524636) (lf 891820490707484740) (lf 1409392645)) (node (lf 3557072901) (lf 7527172387765978988572) (lf 3557072901) (lf 3557072901)) (node (lf 8043708269824413548682) (lf 8043681241621995257920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449747505) (lf 891787497708175368) (lf 7449747505) (lf 7449747505))) (node (node (lf 1302667) (lf 125351036878859) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1053944574500093992) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 8634103159368411021388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326211) (lf 6051207677487115059220) (lf 3326211) (lf 3326211))) (node (node (lf 86871553228934) (lf 105562176946240) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816351084699) (lf 1053944574500094004) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909938767) (lf 999883787524096026) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506485) (lf 7231817313704694988822) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 123153356161035) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 8412616117599299239990) (lf 15369543875) (lf 15369543875)) (node (lf 56631493189671) (lf 7453160220494521352200) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277151) (lf 127554086748192) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1105927) (lf 1053928081825431563) (lf 1044949475913236548) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1026906483659030556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249052438445024641036) (lf 8486484164185122619456) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 811059) (lf 8191291192222633558024) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 3288473609) (lf 3288473609)) (node (lf 12886352046) (lf 1053952271081603112) (lf 12886352046) (lf 12886352046)) (node (lf 5839151171) (lf 126451891093590) (lf 5839151171) (lf 5839151171)) (node (lf 3162383) (lf 7453178241490100633620) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 1053952273296474184) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 1035937872303685684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457348640) (lf 936845487771353136) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375425) (lf 6494001593950499291158) (lf 3375425) (lf 3375425))) (node (node (lf 4362346527) (lf 85765396955164) (lf 4362346527) (lf 4362346527)) (node (lf 98531217785703672605851654) (lf 8412697182392592056374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1044919785072312328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 882806693040783396) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 119852807553035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468899) (lf 8634112140179386712092) (lf 3154468899) (lf 3154468899)) (node (lf 1062963875027648652) (lf 918844283200045128) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147447) (lf 6493929530858903093260) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 900822189115768890) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 1026940568519524392) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248672278) (lf 1053965466160939104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326235) (lf 7674584206371291693076) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539877081226) (lf 112159515148364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115489988768) (lf 1008926169741606964) (lf 106115489988768) (lf 106115489988768)) (node (lf 15772459235) (lf 828739306377019400) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 999900282413105174) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454609) (lf 900805692213329948) (lf 123708011454609) (lf 123708011454609)) (node (lf 1477224663142137864) (lf 8043645209526441345082) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13355992207350703931434) (lf 8191093033839028895752) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3506545) (lf 891813892429758502) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 891813893100847152) (lf 1597575)) (node (lf 15235080355) (lf 8043618171436002656284) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 8634058113476532584506) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 7674638242969750470664) (lf 7449960495) (lf 7449960495))) (node (node (lf 112710479093893) (lf 5771788295) (lf 112710479093893) (lf 112710479093893)) (node (lf 164929563033612) (lf 1026920777309929512) (lf 164929563033612) (lf 164929563033612)) (node (lf 16040845519) (lf 1026932871938097228) (lf 16040845519) (lf 16040845519)) (node (lf 2015470) (lf 828759097855049740) (lf 2015470) (lf 2015470))) (node (node (lf 10182836931262867980292) (lf 918839882200645639) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986125593821334) (lf 1026920777309929524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410617757850) (lf 101165002874900) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522857) (lf 7674728321559367811092) (lf 3522857) (lf 3522857))) (node (node (lf 103914386186381) (lf 1053962166686400523) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 8412553067204515938358) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 8191020976244990836744) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408215) (lf 127555698114586) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 864776899690758172) (lf 936857586492899398) (lf 4630683653)) (node (lf 11074289796) (lf 8412616103305648078876) (lf 11074289796) (lf 11074289796)) (node (lf 8634058124478159274122) (lf 8633977051981774651456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317522141232) (lf 7453367386077380771848) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1433735) (lf 128651921014836) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 105558888153128) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 1053954471044661324) (lf 123709085556937) (lf 123709085556937)) (node (lf 3514795) (lf 7231799298206673846292) (lf 3514795) (lf 3514795))) (node (node (lf 2214780949) (lf 109956934729735) (lf 2214780949) (lf 2214780949)) (node (lf 846779546229620890) (lf 105558888153140) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 101165808181280) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522871) (lf 828750302432985110) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 1053967664244621323) (lf 6375596059) (lf 6375596059)) (node (lf 13490495621) (lf 8043699250522946633782) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219110) (lf 8781325793804024987656) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 1044942876427452448) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 85771236081692) (lf 1044949476047454278) (lf 581639)) (node (lf 1035923583015338118) (lf 8265123215508996046876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8634085138372831739968) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 5436219409) (lf 5436219409)) (node (lf 12886352016) (lf 1008918473160097832) (lf 12886352016) (lf 12886352016)) (node (lf 1728659) (lf 1008926171352268890) (lf 1728659) (lf 1728659)) (node (lf 3293455) (lf 6051252713483388846100) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 112159246434380) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356162593) (lf 981896874993221684) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321425) (lf 114361558327376) (lf 15101321425) (lf 15101321425)) (node (lf 3506497) (lf 7674593214670058078230) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 900805692213231644) (lf 53330676293661) (lf 53330676293661)) (node (lf 927851487757353094) (lf 8412724203990356328502) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 828750301493461000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 127555698196516) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138699) (lf 125353654517800) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 102258474123304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1053952271081717832) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 6051225687487578062860) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 102263641784378) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1026943867054456872) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1835208) (lf 666607519493423112) (lf 1835208) (lf 1835208)) (node (lf 3473693) (lf 7305658332095684329492) (lf 3473693) (lf 3473693))) (node (node (lf 51129505521691) (lf 125353386082390) (lf 51129505521691) (lf 51129505521691)) (node (lf 4765294659) (lf 119854821228596) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7674476113383164837896) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7674728322658879438870) (lf 3195211) (lf 3195211))) (node (node (lf 8265006124671624773776) (lf 1008892084880834588) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14027399367) (lf 900822185827434554) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962059) (lf 828753600028393480) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424627) (lf 127555698212902) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p35262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194130425f80ca097a131c06504c50a3e046828e850f02341434289811a0a22145c08d051542160469084851b02341465089811a42221f0c06707c104f6031813c80fb018403e40a38112028a053c089014d04de031813680f3018403c5077811641da0b8c08b02e105be045816e82eb022c0ba43e380ce0f8a1f2c06707c942b61c990aca1430124850506b80ca41aa8c4c6150d31461e2bc839c826b018c09a5185810603e40bd8156a307160c016518188d2132a8bfc7350e531fd4394517d8d3245ee30a8242a2f3072409dc063027545de07180a1811202828bac04301c2428a8b9c75306b545c629b9147a28e0d6a3dcc1cb0ac207ea1f3c06707cd1d4e3dc87528e2b1c54401874e8f0b1d543c250c7808e431a376c8130dd945be11a90808e430724064427f8e4209fa843c08d210d1b76030804700f102ae36e80aaa14b011c852516d892203228a7c00f229e1b428b5c2bb05b945a607381b0a2cf1dbc362515580b2021c35a9154a2cb1fe43b1876106d11dfe40a877e8877023c21d516381de07ea21fc08f087d458603282b90191457e1f884b6a2b306f40419158a2bb02d406382d8a2b70d7c513515981fe0c1c88645b58b6a422a8a9d153087d455623d8059070645528abc05922ab0fbc1eb46db8db602aa8a9c01f01911b6e36d86c900e545462b184ce8dc31b84055514f90061aba8a6c0b12297030c16c46d78dae02aa124c24904a9451e8a380aa8ffb206c3fe865aa293014409251478dba1d463f487508d67003c05586b30d55451608291428273018c09c514380c6074409b514180c604148a0476990061da28a0c1c9026d1de63aa8778a27f013489ec215047d1b6636c80aa8f070cb4055878302ad44ee29084d50a62142a16ac0c305a944e638e880ca26f041c0d8513585960da23a1c81b0e8544ce3cd87550da90f7e033848f07160f7a885c08901ca442a898c8090eb51a1e343912f8d2a201c40d8818a25b0f042d6512b8e6a1c763fa871ca207440c0f4512980c6041409c512789a2155a3d3c81b0f4d202640588088dbf1b7c05551258cde04fc17d47418cde0b9417d46c386c21b0c3a0512383ea0dda890c2e505f144060719100a23f124c06446b981c21ae288ec213047d1c8605586b30e41431602390c4a237200c38a46c990061b22886c05b015644340995119904a1d0288bc0f10ac6080288ac66f05f243cc34346cf902a1b3a845c65b0d2a422c3fd51078cb6441c3e6510b809a028238bc1f506f51c460d9817d0156026436b88130d991ae6044804301411ad63bc80ab0d721b82354c7110e2e1aa435a86c50eee442a889c6db0155442e8858072a22302ac1eb86db0ee7200c3b9510f8e2e1ee43bb4075808a01d2373c8030dcd443637388030db5442e00283d6a20302240d091008de71fa437946ef902a1bba3b7c8130edd1e0e37786b3902a1b62356c1590dde1bcc35686b30db21e0c05580070841442637987e90f05440e05591030e0905ce045817285ab02c416a4135820a04d2883c8250ff542ae04790aaa20b1ad438b47df90361f7a124c71701561ad436f42418482005c124510390261b5a880c04b014101ee030807a8fe718ec35ec6bd0fe543fe033838b07c543f600c90e7805608fa40bc8170d291cfe250846e82ef022c0bb46c18d821cfa10fd0e70e81087610e821f0cd1434e1a390d285ef046411382f6a1f714a40ee8556a1f3027423b50f78ce61a1287ac1510319437e86f8740a1e7201c398c81b0e611aee40486bb0eb60d82878c67907a213d2874c6950ab243a440c4757a15e00b2361c6c30ead43be10a804d048543b60f283628e77209439d50eb85a2424a874c81b0f7d439e412872ea1630bec399c69521621cca872c13106191ffe3ff865a8f4b1e9441286f88dd703c41bd46bf8d7e1baa871c7ad0f8e1d22870c8250f49437e41288048f3b20943ce50dd86760cf41788288a1b71bf486cc80b0e65435e01380290b0d435611182bf0511434e0f8809d0359434633e813109ed0b4e16981e106d1433e15e8288a19b18541e0846ea197184c217846e8f831a142aa84d19012202c3e044c7898e02d426850c9842a0a1a863c06101d601d2862c061082601ea861c1090249425e1c99096a183023c24a8393087d42fe0828124a17b02c405a854ca17702d406281faa173019c1ef407780c203a403b45c38b86172c33450b78176030401650b58cda164c859c6950fa242c6405881ca15f085c10c8668a15b019c24a83dea157125c21f50a980c203c42088076a14f072c2a650a581d2428e0308074a14303a43dac061081601da101c8130f6907f610180b103f9427e07782daa13b03bc84dc37105b9426633f85e2a12f023c24a8436a12b023c1c6845b091a10da849c69506c2206440d8758a1230d1c34c508f8a461a3c20e908d8a121a543d2908b904a205a844c5fb210f0afc145508584360a1a841c68f083a17d2840c66b0d0e163c83fc8070f9f206c3e7507d853241ee34a87290fea207a83cc68f0a46107428744bd897a131406446898cd619d43445077822a05c283ac66b20e719dc344507189ba137c016506f859e1902836c69105d20d2c197506b84360af413250698a421a3c29884d50a11419e2938452a0cb0b3c14c46858cd61a12831c4ab096232d21f9c3d107e5) (ReplayFast.packedGroup 6 0x214c3d587290102021414e82cd110123a604380850be922ee898836283e707cc0f680c890a726ec4d78985010602144a889c71176267490a896b0a56214c26d851b02d224444748951137626bc4c289c71176267490a896b09b6146429588530e8a1d1c4048729126247dc34c85f90d3947de33891f69263020404283471262485e167829ca42b10bc906d2090a3122ee0418081010a1494291885312d6184c45d49cd853a1ca43a349858106021c2978541133a261426a851086cb0b3c1b249c7938e1a844e686710d0a201c3ef920c91d30ccc17486a10d0223a28fbc685139925468fb89511339484e3c8872d053d482632f86a092a326ec4d7854109b614649048671139a1a14403877d12a225ac33589bb135e150421789c70d1a4834908c7dd0f95483604380850bea18643514951810e020422a84ab09fa2542904c9bb135e480e2a086a0a3ef020c043850f09aa26124ddc9bb0106020404291f70a52214c45dc699068a22ec48882e5066648343a351f7937648244989203122247dc34c520f8dfa1c0c40486950c8e1a128fbc081010a47dc37f88bb241b1ca414f82311101480e90186910106021490652098106021490489110d2222ec337920aa41b22ec905c81705ca446419952099376481e1a18698a40719bc45d520185ca0cca8fec215051126ee90191fd240247ec4b586130c2a271c90289baa3f7021c04091faa403021c042878d240226ec30889c70d1a17dc32187caa4031e443968081010a4802902c087010a47ba8fed203010e02043f287dd0f1e47f43098615138e26ec346866d0f95480e0438081010a149c4b586130c2a271c4dd856b0bee1f9c3969201853e08cc44051ff90121f828fec96b23f712b422a51f9810602048fa51f7868a47dc2948852a3ef020c040834510a647d60ef818ea3e744ec3d491f190121a128f7c56b0bed47b63c686fea3d7022407180c8a3d30bd48f3c015047d47968698347019202240d651e387160fec85c51e1865a0d6a8efc43b087e0e3423b516787ae459c039516d839603c48b651dd8afa181a8edc2bb092618d28ecc1cd021a05ba8ebc51520ed47562d184090791474e08381c7032a05ba8cfc611233d47460b78173022a14628e7c2d9018e132a8e6c6c500e5460e208807ca0c303cc16c505b8b0a460a82cd05b08fe122482c505ba0c211f482d51cb89b6147a8e4c6810d390e5e1cb83950cd11e0e04282af0f0509fe04282af065a09fa1b7c36f0d31471e0e48136a38b45fc14c51c381e60b728e0c47f0dad46fe02891bd8fd646ee0138124a3730dac34c51b78c2618328dac613212146ce316869ca36303ac40d51af802a428a8d6c5770b4d46ae29087b28e43018c39051a981e6132a8d3c32d037a055a8d2c57d0c19468e1bf83d4a343126c1f2519f8aee18328cec38b2337126c85c5199889e02628cbc40b00f5465624790b8a3270be4398875906c146462d185eaa31f446440b47678b6217a210cc61304310eb63b383aca31b157c267518b8e0a07a28b9c01d047d457e02580a0a2b31b2403951578f621cba8aac0472145443e1bf83d6843308fc10c860ca0cf1e4c25b4825809a038c0d280a09047184c34c439181ce11a4052438f87220e3c3344821809a11b4052481f837e1b5a40ec0e910370114851481990021f142aa48158f1e2002409c105026d0c761f484fe862b0c54330831c9017443c1eb46f5a2e61bd2356c0870d59092602e82488e23033c388480389064552354c05f0d511ffe06c915e8ff70ac48ac47f588fa455a3f5c051047d01ce02c80728beb1a342fa45f78d1a17da2f9c68d0be517c634685f08a231a3c288450d8d1e1432284c68f0a111646336859082af020c0ab425380ba094a0acc08302b10576041815c87af017c1eb4423810e108a1eac05f07a90f6602f83d882b7020c0ad425780ba095a12ac05d04a904ce02d81328843021c2104099810202623f1c4ad20cd0bf633782fc85f719bc17d42ff8cde0bfa17cc66f05f10cbe348832e8a1f1a3c287450b8d1e142a199c69106650cc634883308d1719ac34545938cda164a2c6c66d0b19163e336858e80eb018c03a47d990161ffa3e8c80b0fb11e8640587a08e37202c38d47c790161f423c4c81b0ff51df640d87888e4b206c39246fb90361bea357c8030d5d1b9640186e48daf204c36b46a790261a9a3b1c8130ef91d863b187608e971d8c3a547398ec61ce2396c7630e591c7e3b1871e8e071d8c38147c58f8e1f123d6c7c70f591e8e3e387a28f1f1f1c3c747018f8e1c023eec7f50fc51f6e3fa87da8f1b1fd43c6477b8fea1dea3e9c7f50fa51ec641287b08faf20943ee4755904a1f5a35bc7550d6d1fa63aa87ea8f771d543dd479b8eaa1e6a3b6c7550ed91ede3f487b68e171fa43854573902a15ca355c8150d551d9e40a87668d2b208c34a480190421a523fdc8190d291f2e40f86948f67207434a465b9002196a3d8c7fb0cb515ce3e585728a5b1ec429646b78f6614b2007c6b7001d1ac6358800e8d5f1abc00746ab8d56003a353c6a7001d0d4e19681bd055e0d4a8c2c1b3230944863379120a2771a3c89d50d5811a4352867c08d219d430e02890c2a19302348644437811e10da054c0890151029604480a484bb019412e4439811e10e221ec08f08790996032826484c3)) (q (ReplayFast.packedGroup 6 0x236e3e5878d08b1235e09081b0919f149c40a87e2906f186c2b785f0905f013c054441b811e02348d2427b8cde4b0210ccdff1fea0fb47fb41559fd23fe42f7900082a71f1c3f840bb82320bf203fc07f064a233c95380b9015a008c43582cd04ba0b647b38feb060e406a04ad0151d5a0a4c81240938f3a13da03fc07f2576086441b832510be024c95892bb10be0ba40a88525012a4af44ea4095811e0224009808d0046022c8cf8613138a11cc30684bf0afa178c465824704723e5a049c089011625dc04b92af11ae269203fc21905d220dc192808f011a4abc4d280bb12ee01fc95689d480ff20dc192821905d202ec4bb92af134a20bc047808900fe004c04680230116467c4e288cb048e08e47ca8e951fb63f3c0a98155012a024c13c827b0835235e0a88e84817726e405d80ad011e022446b89d50c264b5a46bd2af134a1484951827d255e269434887cb1a5e1ca40a8885f068e1a641b986150586232c4e28239053122c62f085a6915308cc2c94891895618e242cc08f01161472426c2ad0dad20ee17a86688433086496988e30d2202240458521109a20ec1a381ad11b6074c29888910cde213e92d8556909b054447185210a021a4405d80b70116153446d913b0a621eb469b880084330c9496992bb043220ea41bc32520e622c441b883b255e237c10cc151011e0224009808d01163e6c742827d012e0a5447788d704323e5241bd2a7064a41cc4588677106e213442792af1152023c0448859259e11d41cf83c125c6266242cc66b0d221a5439c92c30e81213e33580b90046022c292815105d21a4479a86950e960cc4183825d1f31213683992a7064a22c441b82e90cd61a4404480130116213429281510d2a34bc7428f350e960a541988f95060e44747cc484da54e0c9483992af017600940098993109a13f42b1897b129242e403b81311ee636bc1f78f74909b1a5c19280b9015a0b641bd4837a55e213441b86770cd61a44192884f108e148c343484f8cd61a44047808d0116184c42c827d0d0a3e6c80988070a0a1e2241bd2af109a19dc0478089106e4b74291884708ea0e7c1e0884f25c708e493652df8cd61a4434348b1a57622c447152ad84fa107480948b18cee4aec1a38089011606bc08c88b1251b4a343a05073a5be4ab4957866b0d2241cc971884ca0e74abc33586910112022c1a381af023241cc971c52124d141ce33588a925b641ca956c54f10760d1c95652df8cd61a4429492df102e4abc87088df02a244ec46d52e18a9a1a8a96fc52925bb19ac3489268a5b7201c96cc7310e814b5e23a84730772133a96ad28d05f54b4e95788dea5a3186434f52cf8a5614944b152cd8b1e4b2e3e98734a5930b8c08e82faa58f0b8c17d52c58112022c0d752bb868e022404592baa56b08c488ac2e322294ab6348866b1122238c95a87410e724ab2961d2af023a22a2743d0d92241398e76f817d1cc5106e20c841b0d6539be7378e81060e3a1a960c73322414afe403873122414af613e8d2e9f2319dc771c66b0d0d399e13e8e669d1b023c04585410a39399e0468f911cce05f40c08ee29ccf3e44044808d1cce05ec74652bb83ea06b295cc56b0b1d4ade20e8508a55b4abc95688dea56b022404592b3823206ba872c67d21c94ac64d292af811e022c8e552ad8a421a52955c089011606b2954c013004608fa953c0b7004204f2952c52f0a154a8e33788caa5431f2c8c7c6bd0c7134be348808d01160ccc697918ea53f09f419985f30fba1d1a3f9c7f30f954a763e587d30b193e46044808d01163a0c7c881831d994a6e3ee85f2a517008c1224f93a42217ca774c7cb0d7a18f2747c6910f11088e34882229cd339a47c9430d8cee0c32734ce691dd20604747473d8e861cf27c9d28b1f254a3639c928c861b0c34360c6850d82204294cc2e521614a5e161863ca52b02e405682d8a5271af43e552918cd61a14403928f8f9e1e24327858ea51b2044342528b9da6060c7434e6982f605f473446b58d6a0f52944c2bd0436097a943c04f01494a16324865509e9088e13e881722320cba110c221044619a2941c7a70f7e155a940c21304bd49fe07984cca4fb017410386a6a4f7021c24286d6a4f3118434c52778a36425293ac0ef24e7072c0645271893a0f92937c2b705b140a61b8902887a703fc0dd805b0db2444c88686ab22360f4c12b526d8b2649ae83f8684a4d344bc83a5267859e424a932d1ff0be5498e31d92618d7a203292fc60f0c2610da007c785001d49762838420a4b71f144005259a182425c92bc6130c11495608981768d8f1aac36352538b460912928c57f249f1a0c334524d839a043409e523d892a48f216fc0e501490b5e16f80b305ad492e86c875aa4930bac19c52478ad2163a922c7550f99490e083816ea4831bec3df523f857e432291ec39307c148ee33787caa4731f2c35e8640a46f039c052523585c61ce417c52338a42155a918c4db09d548be26d922d878213aa915c8170fae17d2914c7cb244f1f742fb52258fae1c8a911c5770c0d48860fa8374a43f10bc28c521d8e02200290dc7bf0aa948660b4851aa3f307942ae51f792a20bea4e3c39f0b1926ee09184ea935f15ec2bc802c933b1c944c2c081010a485a4b5c52923f125463268684926305a4488c4db0a35220632f851890a7) (q (ReplayFast.packedGroup 6 0x16840528df3007235e21e9c06107a613a4706ce4500c2386470685eb015e018400886150b4202946f982951af1386605f801d051218442f543d38d320f4c05f80610036004400e812509d20d141438e0c87a70f4c9848e1887a711f406f820d055a021403180610036004409284e90d3236cc0ce93671b9a0c041e94e1980c213a470c49cb80161b7c030801b002238bc9bf86df00c239641f48cff063a15044e54f1f82d23bc6175833a93971b7c030800b09d239040318db91de2257c4e581310d022352778c0610182007c21b8e51015e004422480a51afd272e4b9895f113a04c433a88d50d0a4c5440392d911f5229636f806700c2392478f8ef10dbe018403380631b6a02f400d88a51342231c09884d511e21a0498a81771232373c3a087350e5e1f743ce928521e2272c968806700c2393c3138e3713a20cb42f948a58cea1a1440388050e621e7427a84d5114a04c43a088dd12023cbe34093149e3f3bc436f806100ce0c7472580651c06018c6da8f1f060e38da78fc06100ce38dc03080670ac2378c06e80651c06018c6da80bf017a006c00e88d925de1a0498a88ff02ee373c3fd832d08f6383c7238603051d3bc636f806100ce0c742a08e4a8dbf0c7403380630dbe0fc41f68ef120ba3e142b081431f813bc603380630abe158c7c381431f851b7e00586df063936562658cff8c2a17aa36fc4e900ce018c36f83ef20a23df42b0936e8dbf1b7c82a8f7f0ac2050c7dd46df8abe158c7c081431f7916ee11a88ac89e7186431c438587d217aa184c64d05f508464038731258d002e184800b00ce01846cc938904210c26005806700c2366479280631d821584107c1431dd9040e1f4930c80170fa406080af00160fbc0818f31231a3cca081c00b27120fa4081930d07da0fbc1078f1e842301c443c420f841e4dc477b420f80ca3c0413488788207002c1f780630206157c2b0931b1ddd040e0318f2f1d8a158c778400b80c2367c1f484ff00c201946c680631b0a030402b85611b1206d42af8d9d2682459c23e83eb01ba002c1e884ef09e6083c10881030102021c0418d671b36361c28b92f4842301840328d8d05623652081c1b50dbe4414081420f80c234040328d8d19fe081c10881011b161f3440285a30b221a144e041038262095a080c211041e1ec2005c0611a0201946c680631b0a33fc02b882d131a0c241588307222644343b9800b0202040c1ec85bb0b6e4e3a184c0611b290c162dc82b322261dcc1ec800b070e0e148868309060a4e3e342938d8f6220129c5c4cf1b394e262a7831ca70f1a641a38124a6ff4dfc34c53858aea16a2990d3211c0d4e0e2f585e90aea16b2094c2a700ae1b7c882812904a54e060418710a6ff04949bec34706514dee2b4858ca6f3133c79845dd8e620bfa2ecc5dd0cba17629bbc0bd015e08029bac3ed20754dce0d380a0a6e3168c987536f82863ee29b6c59f0d314dae03380631e8605047765369885e181a9b3c34706454d96463823913814d8e40393618e620be29afc23522414b6e96d868aa6bb4d746c48d6702fa361a9aed35d1ada06046e0535d830605ec6b5535b8472164a9acc0bd015e0804998535780c20204043882b1aee118c7165355a06e38aa9a9c0611c65459e0308da0801b00340019166a6a3176c9a7c665063d4d3603180611b794d2e0a18fc4a69301846f5534780ce01841e88e4ca63f0d1498f534587e23df29a1c0611c514d06033934107de0fc478e534180ce01846cc83eb1b2d4cc60318061266104b611c8f4e825304b409486b2a06f0fbc1f890369cb70fbc72d4865860e21928c9c2e323254cfe11a933da48e4cee96582f887530dfc1d4533991c226b41268878a66f184c31a5335930623641268872a6634cbc9988d9300c60184999c13f1b5d4cc6031932f00c2377a997d32f0286051475d532f9dce050479f532d9b7204fc6ce532b8c2210e2994c1411ee94c9e05e80af264b08041a381fa9de305040a18ef0a647018c0308dbb1bd204fc6cf532184ce388a8bdc011003a45ea98fc16903554c7639882fa8f7b1ef4868531b828605147615319817e02bc16e531786860dda98ac06500c60bac18f4fb180ce018c0308f731c56050c7d8531384d609a47e9531180ce01942ba85daa61f004400e82448f7b1e743de530d818202bc267530b80ca018c18a5309817e02bc16c5307882601f2982c2a704911aa63548254a607073409b53018566095297fc4b722b21e5a961c0432585465e0249196a5fb11ec22192fb88420ea497cc7690f010f8624e83e0a5ef0af416c52f588c64bce1c68436a5e303e40c08158a5df1a0434f52ed8a2a05da975c21d04b94ba605092e7868a1a621adc1c5056a0d6a972c1bb01fe04ca971c39b0cd14b5e00b8124a5a7066c92152c381c201e295ec3c700a216b2958c1ad0362041c0bb52ad893217fc1cd8438a54707cc2b251a58f961f742f8512382f60da288ed08320e71f743d550138686492243dd01310f608c445a5013847208cc4304fdb900e1f3c2c64fcf8a161e963d2818e9f3719fc34e4f97808a01ea7cac56b0b193cd634086a09d2b0e942c64e859d0a1f4c2c786490cae1a1487982fc9d0b1cd4406895105f934de34b91229a5f1a5c0d681ab009602924bdd23f0c0d238e2178474916315d445848df812e) (ReplayFast.packedGroup 6 0x35ec70c8f8126120d1470d82870526383a70cc06700c239e46bd81d30a5e159470c86989cf3074c2978fbd0aca39b673c86989c33030405f80af00ce018400e84cb0c260a24707829305b2386a6b3c3e900d6002c6b3852f03a6159473c81b900c601847368dbd1b06033c70c4e79818202bc23584ca9cdb002c29781d31ace0fa46904d95854e3652735c06300c236cc1f58db89acf0024035800b1ace1a6272fc06126823672690cd210ac93866040800900d6002c278848907b2018402b8d071a1239141f5898d060a38163458e01a4c218e26cac2ad1c11348e1f4806300c236cc1f58db91a4636f26b3c06300c2359c6c2937d1f01359e6b38d8d802245ca6b3c4f10d2e0fa49c1869700c237e42d788a1047225fa3b3c0611b020d147c08d8b052e359a1ecc06b00120fa4033806500c2006c0088e031b1a38041f58e051c0e348c6f981251f7a4c241a28d811bf901ae1f4806700ca018c03583d907e21d9c7ae900709fe158c0a18fa69a47348434c476780d61d9c6918d950ac6397c70c806300ce050c7b94e1980ce018c70c8e6182863b0272fc0bf00ce006c008801d1dda1a640928fbd26120d147488fad050e0a4c7d44d958206348e3b383d907e201ac00483e900ce3c8c82f8df327051d9e1ec83f100d60fa4033801d1a461d9c10682071b2a34843f58fe49b2b02fc0338011003a40647f382890c22091a691c0671e463484793476787b20fc403583e900ce018c3b38f8920be22949a5476787b20fc4035800b0a5e0fa4060806700c6007c9848d211f0a40b40e180d704d61d9c41385eb0b624c1430a8611090a10e482c4d21818202bc6ca48a58ac64c323b3c0c1017e02bc0338011003a178c30a861109960a24052901705263ac21ecc06b0012002c1f4806700c63c747be81c307b2413c06c847f20a60c744528fb91a46019c0329005261240ac13582a71a421d9c12a4d2380ce0194802801d040e1fac7f14d2180ce019480282a700ae446c889808122023aba452c52f03a615921ecc3e9018202bc267800900d6019c0318f7d0ac64dba107c80d0d1501ae03883ef07da002c004806300d641447bf406b863a0fb400480630ac601ac75f81431dd501ae18e8563041e01ac1f680090016006c00883d909e2050c6908699024a4c241a388a51f5534861f68009063a158c0a18fbf041e0fa467f43d9888212241f480631f063d0467f806300ca3d6c02b801b00221a640928fbd2612067473c8f691e6e02041538710841f0fa400483ed07de03040578063041e132c7bf420f80e24144005400987d20024274800b041e122406080af00ca018c02b83d907de132c7618f011a4634840e184f1105a2634345806f101a0c148c743d980120184274820f0016018c6c284f112be0fa406080af00c2132c2558d9c801313a4004424f80c601840dc81c31b49002675d8e6b049e0f6400491671e62158c0a18ef28013002c1078ebb1cd60f64278839f00120fdc3bd880d08d31a2c4c640099d76002c1078e6b049e0f6427881c3091201949848e5f1cc211a42318f011e163ca404383830011398673685630286398272fc3d92612397c2b183e90bd6168c75b8143052e3b7a75bc1431dc9397e77b8f0a87b30fa405f80631d860f4c2348e5f0d320f647c38eb887b3018c7638011003a0a5c9298eb6849f39ac10783e90016018c12784f1261a3b0a127ce6b0016083c2448ebb07d201940318ef51dfe4c347618f0103864634736846308da3ca41c18f151e16021c004c2a704d6035c02b911300d61dcc09483d90012093c886518d87d24c3477b93091e153c568dc93189def004400e829724a63bda77fc0c1015e4de277ac061018202bc9c54e6b8782083c1f78061070a3682107cebb0016019c8c684e91e4612c403380611b323c9c97a80631d82070c23f80d900ca3bfc1f48057041e4b64889911b0bd6168c77a8269040e094c1838f14841f019c0308d9900c63b04107850100ce01846cc92f500c63b040e1847f01b214bc05e80af00ae39ac88986e122361eec29c84e50a32146c8ea927926cf0db498ac19903f1475603380611b323c9c0318ec100ca3bfc00f801123aa01c40988ef5040e094a735c0af00ce00440408087010639ac7908ed5032e118c05152f580ca019c77f82b11e294b6606080670102021c73592f51e41470e13e906ca31b040c274806700c2158c0318d99041e3b028a8c0bd003605dc787c34502e13b9e39c82fe9d773c3c1f480c1015e13a475d91511dcd3aee0318ebb00c2050c6c94f0f80ce01842748d931e1e0fbc78850f38f7614f282ed0f305f5068e00d801103461a6282ac36b2631414627888729f8702fc057909a9f834b2c2c943d3818202bc1e941a3834604927dec0af00224dca7ddd11b04a93e1e1b591c29f03006c00881249be700743f54d81817e018400e8287139635bc1488d7293970a4c14b8dec914b0b3c49146df8c4e1a7a1e9c4670995002e18e800b07d2018436f83d30abe38c403088a526123882452c0c1015e006c008832909964e1c03080bf003a184c23582891b020a4c70943d38dbe002c03088a507a6395c1f584e91c850f4e00586df114a0fa44e583eb00c237cc1e984e91c5137ce032806109d238021e9c3d31be6386600d801126fd37ce0578061002213a472285eb0c2a)))) (q (q (ReplayFast.packedGroup 6 0x1bc23e83ef00ca01849b8859f1d221a6428c86e706da45446908d6b1afa35c46b78d75010606ec1c1820704ce037c094413387de02bc03080111ada029403083ef1ada118c1f493490942272a07bc06f07de12841f4800901ee00fc01b8133060a08349a48965139743342f5496580c20fa400f80110792167c2d18dd9052e3c546ee420d87d2007c0088561041a0f244b2859f1b2d25961f780611caa396c22384f112bd08362b080d30122020423e83ef094202fc032806100ae00742398613051225947038e551c2a396c1c182ad041a070c36c4965810202fc032806100ae4dc484e89651bfa388470e8e091b2a070c1c18d8892cb01844e5430587d2007c008801d060a4ddc99383710d32341c1e4917d0bd60fbc03089649a0f0fbc030859f0b4a259671182971bf10c161f78d0709424334684413380de0fa4099830512ca0f0434c93271a130fbc1c2934892cb04cc4b24d0780220fa400f83c900c24d242d193091bb20a5c6ee43058182007c008846126560f22099c00900de00fc0698037010211f41f780f7018201940308057003e153c6fb93491c0e341c68485611cb6070c278898d060a397409984370872140430185391c2a1edc15680aa9bef0024037803f09ca034c01b83ef07d203dc0308e4f26e21584748846102661b9c2788e21052e37da748c01f018202f40578011079210dc2cf851b26ce1a62727c06f007e007c0608e4f086e39e62508e5f8a821592727c3ef00c211841e086e71bba392698782971bb11b9e8dc83288267110405e80af00c2158493c836d03f205e40cc809906461b4418086e725ca04cc0e18dd49c6f496c2ae4965895612c44b24e198a2e05c2706c335050d362610686d8909b1f143af48218cbe199c18f403f80120464998806100de0fa4031803f1b5e0fbc4529328807f002408c933100de0fa40308141104200fc2788e310ac213fa410c06100120464998806f07d24d0c1f588a51c5d00fe01f80610012050408c933100de0fa405e80af114a38bc23e93531b1237c4410935903f2158471881c31c1a11049ab884d0d32383e2cf85ea909b05e403280611bfe02fc02b801d034a0d146bb828701a602644268e0a9c1b158403080c1017e007c008801d079213942cf895f0d3206940cc83451aee146c1438447086e0a54708482180ca018400481411bfe0fa408c9331114a38bc6c48df1040e4d4c01f801f0022383c70683c90b3e2082707c00902324cc40fa8849023a2282706c009028211049ab80f702324cc403780bd015e018402b81fb02f2208423684611aee38b406980990706453a6c4c00902824dc49a948218012046499893270d3100fe03080090282046499880af006e00fc01e8d771c5237c441288210d3135ee06080af23010d6e05780110149095e22d84ca80df095c004806300ce01bc0a08f7280df35ec004825706b63f0c03380631b124dc40a0806f1ed63d447bd82971cf620b4706819701f23ce2706c06300ce01947ae82a707d222947c28057105a065c7068f390de6020c0de84a7015538360318067017e00740bc81971e7206f48d381571eca0cac1434e0388da0f226c4c14100ce018c7c44d7b84ae00241ad8d7b028236226f9c2cf06d136260338063268a3e126bdc3e91149359e82983f120bd348605e80af03f2069434c435b8012095c1ad811926d50d6e004814504ad067e0578011033e028212bc06700c200240318e2b1b6a095c1ad8d208ff7060c3fd482d815e0044050420d810a083435547fb819e02621adc06700c2018c6da80f707d220b41ad930d1c910d6e9bb806100ce018c6da8e370382019470183711c360a9c183835b01be129c88687fb0102373c0cb8d7a905b019c03080631b6a03dc1ad81f506510d6e032806700c2380c0318db5017a02bc3dc81f903f6392c1b885630386386c71b8e49054e037c183847f105a443212bc06100ce359c724831d0012018c6da8e2b026204fc0978de30ac2392c6c4869908fe019403380611c0602fc0578df304ae0a9c1588e1b20520b6a12bce0d00ca019c0308e03017e015c00e80ab22261d4488d82571c1e0a1c144832b0bf6393c1ad8e369c1b02fc0338061003a02140438e0f1c8e17f41444df3817e02bc033806101be426c70d4257841a0ab41f482570b6217a49a3484d909a1b326cbc6991b130db41944d79873e48c26b3c00900c2019c0318db5063a158c690c13f1bc51d9e2d383d98cc613aa0d1c06700c237846f383eb1bc501ae03380611c9a39141f58e588013002418e400b9afe0fac6bc400980d6002400580bf00ce018400e83d91ace38643b38de31b32158c0d18e49220235ec84e8e1b0c6e0a4c7278e0f0bf60a223b3c3e900c21d9c6cb8de11c1a068a3b3c52f07d2018472f85631bd61d9c6ee93191a4246e23b3c0611cbe158c6c48deb07d239b434c8df31f7a1d9a736c52f1a41397e1f584890a9e02fc03080571cbe39ac6f381c309e244046bf909d1c3e389e8798081054e03443704e199ace01ac004806700c238ac7148ddf07d6158c7174d6787b2153c035800900160fa403380610372359c6c98e2b1c5212241f58e2f1c32389c6bb8fbd1cd9389e03080570102033c37082b11c4d386603080671c56018c6d784f1091243ca6b3c06b00160fa405f806700c200746b38d991cf2) (ReplayFast.packedGroup 6 0x26448fd87910e5a262a4b5c96f12d2215c499878b132247ec8f6896a8f0f24c44b7878712b71e2c4c8478792de25a48fd87870f224384396895a936719bc4cf868f0f95256e040808512b618444c5c29d053e0b3c11c892e92b7021c4c59069133d1fde14d896f12b626444b491fb0f1a1e3c3fb87c3095a26ca48ac66f0d221f2a486c66f0f961a4448a8611121926ce4d981d30ab935ae3308338921b02040428955121926ce34b89a98d460ddc30c929693030b0c1bb495b8f160a6a4aac239053d1e2e4b78969010e020427e89550c2226044ad84ab074a11543c587c726b5256e4ad89430cea08e49484981810e02044a789c3130212ac33a845513521a124aac087010225544e984ab08aa1a2c4d4c8090f1526464b48087010202144d98611135208e414f87270e461cac86c90e10f1e115c1cf899109d6359e08c82fe9323020c04384d309b6143c4c84d2383ea15924b7c9690d1a19bc04380852456021c040808520f60a7431b87cb0f1a11524b4c66f010e02144b486110c2a25bc34692111a45348683d829c92d3348433789690c2626fc3469211010e0214691c5f5106e342630c8d089a4302140408239053e1c9c86c872d0cde0be4329869499ff0bac18b488f846a163a14dc88f0535272e346922a911f0b34431429b9192218c4e58cff0c324bbc44786770d0a201c392829b1182186c684c8531a0f19fc34f429b8102021414d4cff810e0204042863b0bea1fbc46087250537184445b82330535272e3f0880913961a1433b888e93971f7c3f789658c76229630c92ee90e708cc923482d8572098a413c027002a0912388d0d506811bb610982608dcf10dc8cf46b3a3fe1a12354c5770c2216a2264d25f0c1111a632083e1a4c21a2a1e9c0e7014d0f3624c82bf0c0618d2006c00d0d510e3e822904b0bde40521adc3ef1acd0d5634185750ba90c1608a92ec855b081c1588252848708541214265839e490a127c52521e90836334838f03f3160401641a38702110c210419f8b8e0f82099c21b219d04a602a82428207184c2c1842d0c0d03f607e82310466280207ec9e90472275a07bc21304c901be348835480d719cc2b48fdb0d09015e171908a807f16e4980400b818202fc99b400980c60184005803f00de0fa400f801101ee015c00480fd1b4a22949bb806b06e24d346d693711b4e1a6414b859f1c0635a207ec06307d20304057801f00220fbc07e84c900d63e2c9b683c881fb0fa406080af099e03f4035846d0d3103f61f480c1015e133c1f7806300d63e2c73e937126123d4c14b8f6c801300240a280610016018c07b81031b724c246d684b1059a21e202bc0f7001601bc1f480c1015e015c1cf83ed099e39aa02bc0f7264e018c030800b00de00241f480c1017e02bc0328057003a04a46d48da501fa36cc0998db9099235ec220845b1ad236dc01b818309060e0c3fd86cd0dda1d8c21084230a0217b48a88da301f206cc3888157055a0cac1478daa82670184005806300ca36a401f806f001211f49a680dd26e2369c01e820720aa36b41538297026635a2094d32700c604641f78103025103de005806f001203dc0cf83ed0ac6018c1f481451e823d1c6bd93091ce23cf49b882971e75067e07b855f0ac6018c030800b00de00241f48da51b76093c0d18699033e07e46b4419f8912018c03080111af648dc0cf8db30882117c6d1837f1b6e03e40bd8507084244240ac41f98016018403193091b5a0a5c6c68da683470fa434b83d31a4504ce07e80af00c6018402b8011033e02940508da308c6069407c8db71b4a0e0c0d986b281fb02fc0318061003a02140418dab1c1a368a07bc00b01ee018c030934d00de01ac07e93711b4d03f6031800b00c203dc6dc806f00124c246d680df08fa01946d48057007a081c1338887104e21cc15383d1079a19d498282550d0a1c4c402880f0d561e7435f80fd029606e427b40f787d201bc005806b00c600fc004811907de3e2c07b8129a6363d1207bc063003e00449b88f531f863db4094859f079211b407b412980c61a641b68d2101ef0a5c73e406b80c639ac1f683ef1efd002e004814101ee002401f806f023204fc18e806109d6136c09481a30ac204cc1f58e4309e201ac4bc83eb018202bc030801f0022257c21b8e3f088e141c0058dcd032e028a099c561018202f4030801f0036395c72084f112f201ac4af84371ca2141c2248dd30016065c0b8406b80d60fa467f869908ee0db4690412987d20304030801f0942158c2af8de9261213c46ee8979026639b434c91511b82141c6f2843708be07e46b640f7801204fc004806f01ee0834004814107d204a445280f7073e01bc03083f70ef6203418285611cae13c42344305914a4dc40308df5003e004499386992612167c70f8297079211b46bf420d87d2046406080af00c205046f38d7b261235b46ee81f909920f0472441f980c201946ed80570a9e157c99181c3091213c4713412981ee0fa40048129028204ca0ddc51b087d04ce0308e59114a37aa094c13f001103de004813f07d213fc07b806f07de0fa401f8061026604a40dd8d83105a11b40fa8d2083774dc470780bd015e018434c86e706da07e469083451b0235d2094c56100de0fbc004806106b6360c9b88129007a35ba094c3e9003e004427283c9007e)) (q (ReplayFast.packedGroup 6 0x194c17d52fd99f633f45f892f584723f3c976d2cb248d35fe2948d7e9afb14a46be52e589aa1422971c5270a4232a296cc0970a194a6694c85230a4232d294cccdf0a4e32ba94bc19b067949ae1928374a4bf1a0c2c08668a4b733942908cf0a4a7135466b5241a482337c2928a6ea48314842948a66a46b2d842918b76a45704cc19c520b8cc6197c9055229813e0f0c23b5223811e3c04016838d08ee486e0cd84eaa4272de42908b80a42348444ff852516ed4846290852913f938863358e2098a72f7c2908bd6825b04c40964c45a42231142918c52a42314842938c42a41f1cc46b3520b84b2177a8ffc68509d6201c8fdc119263947d61a284eb0232066c342833f100e0b8498e43098cd61ecc86c84eb02320c247bf51ed83be37da8f0d0d90f8e0bf44b585908a1b0b8c08e850d03211f463f087d10b79475602983c8a34f025c8fa4a6b8a4e29aa8d2c56f20a946661188afea31f08cc545496b873e25aa8c6d2cd05fd46065c38529140d45f68be8a530a4e29ba8bec52b0a5232d28b3d1670a4e14a452651738a56279a8b3ccb10a5629a28a8d15116c214ac4ff51518a4e14a44fc514f96c614ac500513189b6446e02a910d80a213aa884d0d91f9d37666ec8288a1eb04dc18f46bb8d761a12879c2eb0681438e9358f94a1ab33dc66c906919d53d6e7ad86849bb315ec6ec509b8e72426a867c14f04ea0cfa859c2e3271d42761199080a137193417c508ba1b2359a842c097032541760138288a0ab0f4482a505982d6244282ad0550d091d563aa8804a0ab20343ed85bca0a715a43399080a0a30b8c33d87b0a09f19cc590502b83ca38da814c6650675406604882a0a02f3f6c5f2500784723db67b69074a00b08e488a4fe5a4960bfa7f1c04d01513f6e11c8fcf85c60be23c7c3450f1d3f0e1cc92e29dcf3b9c34a4fbd84720bfa22bc09708ad3ee691a86949f570d0c7784fa985c6089c17c4fa789c605b428d4f87846a491a7c2c66112d13e0624684389eff19bc3434f7d8726125421c4d6b9ad61a827bdc68d0ad63dce859858e9edb0b8c9b14f698d1a15ac8d24f5b900e1e9c8344f538e820bec1718b9e9e7b103c27f4f3b8a621a3c4274f399c1a1a1279bc531109d3ca621f848d08ed3c760ee8e369e2b07745174f0b8d1e33aa780c3c313753bfe3f087c71f293bde08381249deb19ac3368b8a9ddb077c258855c9dcb0d2c45d4ebf801225624a9c00912a53ac61dc8eb09d774e0c2d74eb78cd619bc4634eb1824a13aa757d0e306653a4633a8686909b21341b44e7d8f4e486a738c1190e8139b608c82fa9cd712c431c4e5d8982032272dc4a108d1395e00f8e568fdb1f5c3f64e57818210fa72ac39b087d394625086389c9f19fc2ba85de9b131a4433792988f571eac32186450bee41cc28747ab902e362487087aa9c9319fc2ef46b38ce61acc41b4e43877622c2720c1cd021a05c271fc2270b59389e9b1868a9c431e243d9880721b247da70fc569253938762b5888e9c33436417f4e0d8bba201a701d2c71bfb492c1b44df786d244c43424df5838e0dda6f4c2351d09379600e80bf051d1346268868a9bbb480410f91209bb70f442de4dd9842a16b26e6c3bb0b59370602a84768423084483a4daba0ba41d245dc8bb20e936a60e380c89b4f1ecc86c92c69b2f0f1423b4d95844e0bfa6c4c68d2451226e004889a9b03191c3c44d358cda34d26bfc1df031935f60ef855d248206326bdc21b057a0a3a6b8c6a30d4219fc1e64d358d1a34d26b6c691241534d62b592289a6744bc3454b378d221a3459b4d318a4a3f3a68bc0d925fd237e29588de9a1719ac9074783837a1e0a13fc1bd04fd26ce074807c933f0e0497e4997855e4782401c0d910051c46332871086b712841ad499181a646620d1c47b0345262e0e78e188ff700dc3fd496f821a4c0a4b4c3430675256e3089222860b073c1824933839e475a300c60121a9205615e90848f0f17f42328787102a0292486c68f0d29215e21d843909b60e342754815802e006414480c7087100362dc800c8f571954287479182d214723c7c1690a36199c19f478b810602149004787816602d4144802b0871156624d91e28a1b436c17d429b85361e1c3c788150f1a1e44381896f0106021c29787ab0a1a267c49988570f161f0c2978969088219bc0418081095a15643e581d3121a342c69780e71a6924ce0418081023a0642494c4ad0aa920564b78083010e14bc3d5850d133e24cc4b447ab92de25a43d5878d12b51e3e14d88150d1e262c14d8787102a24a43c7896908821a5c04380810a2e243468b80a701c603941bb498b8c22020404289970472484c4c5490d92de25a40b48541121a47ec4c84815853619bc40a829b131725a44b7895a8fef1fdc34a496b823213aa497c171020e13aa3fbc72d13091e3e3fb896f12d224bc4c2872b0e521e3c4d98933a3f61e2a497c7f7130a18444b7852f12d219bc04180870e4e1c8c395872d0f8e43843c786950a1a47ec32789910a82265c11c858e9253020c04380851a6617f469847f792de14bc4b48083010e24cc308892f0e461cac870878f0a1a47ec494878b8a8226423c3c29b0fee1e2c3c3896f12d2256c486c7910f1a1cb4486495ba3f6256a3c5c78b12d524be040808512aa24ba4b5c96b0c2225bc4b48081010a) (q (ReplayFast.packedGroup 6 0xd147788165068a3bc49748161026d4d1e1678c8e9c870bc4179802c841b0d146d3820c9253149c49443098a4e42c2106c3091a320832486c33d0676023448643099c860c22858c66f21610c2668c9209041b10f4184820c9f0b3e14350430989d60464184866f05f64d3439c90d90c8e20443d9929920ea3cf2184c66f0ca619641718f3d06124d1a9a6c66f05f64b5486c929926921eca9a5c4b120dd47b625691eca6931a3c3468ceaa68f2f745e98bc717e214c484751ed883a47b29a2c68f0d1a2f6a9a0c68b1012389c32987b29e7b149c2908bbe9e533ca423a443d868a0bac3408ef10672058479e8289044210f479a4f3d85d60ce406382bf0a9a4722106c345041a369e9578169067624363309340841b08341a28da71e7a13ac08c812122864ba468c890ca6870adc144490d8a5e19bc9a182e305f61ce466f929912194d0e5f18bd51782423c26a8bca9e7b390c6d3c20d068a482468c84eb02323cf43378cdf17ca4a643478da6841b0d1410684db02d213ac778811906760b8487392d4a683437419e9323857e1a7a873c6750cee2f2a6d5c39d005908361a2820d21ce13ac090914325d234646d552e985d61a04915831ea1cf0834721c3450cce197c19d81cf0a9a127c34f4dd9818e153221ec4df0cce197c1a28ef10672073c21e420d868a08349048f3d1b57390c34684eb02324c8c6ec8dab196d3cf617591c90d02180619c86010cd1395e40b90e120f1390e3378cb319ba2f8c347852324d13766337864d05c632dc343420d868a185410684eb1e0213fc6ec90cd08ea103c0cd8e429bb318546ec92e9225a439c21f420d8c2a198c2d3820d1e7a4332106c667068a1854331912d0676022c11384df09ba105c8608e571e6a083421f848d093248a401682131c9e1a2c40387df1c4e195c17185f10c362f8299bc4ad0a4e206298cc3c125670e3421c51ed8a6239f483450f5859a2bf2816c1f106ed40a6269865919753e9e17082f89e17053c19d4e6d85d643d272dc23105f1390e81485a69b030a048384d7f893a42e26bec6151c85346630a92e69a1f046496a4cbb9cda13aa65bcbd50a462f02651d0af047d323e1a287270eb60da40e98339036209d4048829c98cf19bc3d987cb21b21ca417e829f01224aca631c275249129de1188fce94b719dc7bf496ba5fe064a46fc6190c751bf6256809708a910f609990f4841b10f426d851b029e35c446f896b14ee083408e86fc92a74d6c0a9906e841b29dc26d89310a36296c1c6839f1ae23e9c0478417041a4c6432786470d0a201c3e7877d0b1a1f8c65b420d87860ee44a9802d05e208346478c6318ce08e48294c8f859e323a106c67f0419323e0ef85290cde0da48f68d810eb131d604b8d0e94ef136c498851b14b60e7c539926d14f5296e0a784eb0232296c29492ff0a5235fa37ec5290cde33ec63582390df9296e53982391d0a29ea4b5c43d11be35c426d851b02d63e9c498841712d60e7c1e0838d077a0f1c7be8439098e42dc06380b505e215ec16d81ff0cd219c433f8a5b14ee31ac64d8cd919fa0b3c0ef83d11f5929de3428807101a1df43bd87e318ea328c65d84b107e5296e5288a331486296c53b84ad059e0f44816496b9ae224c426d851b029e13ac08c896b21aa34646478c6b197e12b46be4d19a64629ea4b5c4db09d604646b889310a36053c7d3808f085618544b58c8f18d635f425084b108ee326c0258eb0991f14a4991496b8c2a046442a8a7b14660b3c72d48df89b6237c67b8cef047249b44b58e8491bf24c4536866f1e160e7c1e083bd196620bc2638c8f012e12ac68c88de9e1735c462f82cf126229b426d851b029e13ac08c8f0b196614ac04b92ff03213c2e26d84eb023226c47d3808f0856185467b8e5b9e1600b40258e5b08ed4cae11c90b4a6530a5c17f5319a1aa19bc3d987c7119e4d6c65b50d58a52149c5284f0b878218542bd9318887b10f420b8cf719d61484785866f21a933ce3d087a8887b33cc21e93289ae30d0c6b88d6aa6534cac1cf932924da338a995d32b09d6046499b85211c414cde67182391d094ba627580b5091a4ba423b532b8cbe137421f84990d494ca634785210cde34ca980c6751efd488e1678239232537661e084eb0c2a395c332857b07360cec21f8107018a12349118170887b33cc6ec843d26020e641c6932389d64c7608c8e219c42191c32992d4a6334c3c2d64dd98c2a0f046ec843f07320e6c27585ad02324c3e1138e0c9bb30f0430a848d08ee02d46ec84eb25d3012c9744dd9878218542468477016a198c2d6804d25d133ce6798dd8a61b420440393058cae4d826ecccef04723762936c23924da4d6c8fac64d267537666658e270cea195c8404cf399ba1a3c3378cf31bb210ec21e8cb3018e00ac2918289202649a45f14dd98c2a481a679ccdd0d1e33cc21e8cb307320e34291830899e7317c16786150782396c23b8cf30122126421f839b0b5a089c34582a10e4a201a679c3c10c2a337423b8cf3087e0e6c98285ac99e70f0430a868f018e3764982912d0cc615d41848cf30a4a19cc8fa8a6ca60b024462f82cf044e0a8439390d923923f3c5f1530382323836706868aa603149c2908caca1ab205c87090d49aff07740c646fd9afe1bf438190d90d2a194c17e52ff8cde1bf438190d90d2a) (ReplayFast.packedGroup 6 0x19bc40b90e11342334a184c20d0f462e2c4e089c5068a136c0b494432432147c170854908c6509c08c83091971445617582e10cce0d140b492190a3e125c231811925aa19d433b8bd08f471e8c80bc6611b4e2f8a665c3450cce05a490c82f305d6152c09e92af284e02fc4468895114250ac09882cf1ecd323e3468ee297c70d1448686a127ae1a7a231c4eb035e118c42b47a3991e1e8c80b823919ee4ba46658675222a2f8a72bc68d0a46395a873d1f50b1d405e6478239202e15ac3d192e921ce42020fcc57f03f1405e3d1944319be323c2b5868d199a13549749016a21305a419d4c8f8f462e1464787a316da19d48c74f0b876613aa647c7a3170d2686785913a8f47323c4d087a30a4219b4a1b50cfa83644ea7bdc6751ef625a284ec56b213940160e9926a9ef7053c8f94c8fa5d2268464787a29e9320143ce90d0991f4de4290868f219d083e107858e93431e8c4d094431e924e7c6474f4996fa0d149cf8339163609d483a88070f9e1f7ca0586190d3e19fca0b8b7a93434ba44d04093812620124d0c9a10f46510c647d43d047250b4633d43d200a2f6a4d0c7a328862d0458d943520ea203440886bd0ec21f66167906f0aa60da22c8c66d04721ecc3e390d905fe0be408c86570b2213aa3d1d2e90fb21e8c633814f1341319e11c85210d1e140433687b322124fc24d0c7d90f4614843478345067e09d463382391341319e6338bf0934314847bd47a38a4219b45c88b2516ea4f9429884d50f4643423eccc8f288633ac2b58cc513424d241a2938b288a08e44b4939f02c2493419c8bdd04ea04cc9ed82e30fb20a248e287e1042a07c42f980c90c3204c4351869f1e92126c33f8f510b7233a267fc68119fd50fe0f281311e7d323ea1f8c8ea88b510c5bf4c8fa88a511c0b48b7f19d6316c57e856b0596323c3e3888ea88f0d147785445a6de05a45bf934919d6316c57e8bdd198a51042b582cb0fb2323aa1fd43f2882510e0b4936ea88308e45bf543f86520834120936f032a05a47d081e518b550f633a86771791471613a83770586471417c543b94b62dba934c66b0d1a49a458f9301179950e61a281aaa26744cc25b54358cda50d4a1bc239268150d69be9269163550ce3b186cc841f1f4c10754318522502a77fceff281550be4048c8ea0ff41fc34553b38a5e4eca8c7d18f285942ce33b90b2a2af09d430c85f2a02f19b45f29157202d50b6342907fa0fe4ae2867c66d0d0d41e68679078a7e32fc45e993f117b950ae16d80e501de06b2a14d3c50e5d509e0b484db26de147c78094089b4f0d146d35425859a01c4139453981561edc29c518f8472463a67fc2eb245633faa11c3eb09f1508611c82e30f621f3495c541f95be148c57a471b8e3609ca8abc67d05c6455aa0ec09f0361454e04791528fb30b8c33687d909a64782633c23905c6319a3ecc2e30cfa1f62a0dc14f03555066926813905e60ceaa0bc873151150562b487fca507148494190689c6f12b471b5413859e4e8aa08c789281f1d646f94591873e16424cfc041133d50363b08df2a81715ac2f95403846a500aa04c42b1c85501e78083b31c85501681487fca8073f3c96592b89bfb07946fe540184724cee99d92b8a7ff19bc11c93fd8f6643643e393fb85f24fe632b858ea7ef12c40f282cf22cb4594320415382a619029fac68f0d1a338a94dc7cb0ad64a6a374c7310dd14fce2b7867b0c3609342df53f1a2761eb49f253ef887e11c279bc5211e6d4fb624b854c9cbb12647e1843e897312e472e5073a0e617c28e5c16923954fae30b8698a7d308cc5604f7b8cda3dea9f3c2bf051118fe166863ea72719d49c953e58d1a20029f1c4b108d14f8635e875ca7bf49fc07980c705b54f7633587890fde1d641678ee3226a48e431d90930cee06dc24080dd0c3e451a9edc0c7057e4b829ecc2d108d14f5e0b0849f0a994f5608881388f7b1ef42aa4cf399e641a239fc4170e7d4f4e9308640a7a30b3c1668ac0a79f0b3432053cd859a18ea9e5c4ad27930b3423453c7859e1fca774c2cf1dd14f16870850aa7871a3c3468caca7834e849dfc04f035d4ef626a853121a14eee167863aa7730b3c1668ac2a76f125c21c53b5894214bc2aa53b38c321a729d8c23115f94ebe160825ca75b0b8c85853ab84622c3a9d4c21526854e9e2ba85aaa73f0d149cf53a58a5e1a829d1c1e506d11ac607c81570de61ac29cfcef102c205949cf53a1835606bc07180a4a73f404c09986811cd9493e2ba924ea73b194c17c539b859e1aea932d2650d094e3633586730ade4e3487b4d978c2a027c6cb53998c2a006404f83c51e514e5e1669238a72b0b3414c53938ade186c82a53919c860ce29b8d37126a54e2e045833a9cfb148473e537f826e0c528f6c4ad09622d3273ed13b0a6239f2815c12109d508361a28da7041910f6256902a841b346421e820d26fe4dac8f6843d041a4de49c5538f89aa43429c5d36b27134df4771537fa6fa4dfa8f6cb9116fe2da48f68b74a70f15bc30d85f2a6ff48d45c390e71dc54df6347868d16f94de633b86751631406680c8476a6e70b345455371817e0a229b7c34506754db63358d32a6d7149c2908b5ea6cf0cec19e808d1c854d8e045808d06794d8624f90a6841b08349abc3bd09fd4d4e1a2934d9c8600b40b2833aa5d3))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8aa31d20717422c8ca30c2e528bf047496a545d97e219ac330865f0d2e0ce45d086910f1214942958bdb178a146428d927923a613aaa2dc4270a31516615d9274a8af1a7c15d8d36a8ab0d0c1ba5453809201eaa28c609102a177aa0cd41905b1513e044808f08e95136045808f0a3d512e32f8661022d4dae07080a4a46b4dac91a54498af20edc2d34dad828a04fc6d654478cca197418c45d18ba219a2a22c34703ea06c2a20c6830bb550f629388b6a877136c26f8176a873071c0bb543784d22a4aa1ac2ef02ed4cce2938a849adb09f46b6532f84fa0a626c9d32f1bbe4ccc6c9542f878211daa16c29106c150ae1db84dd09d5509ea138c1b0a46302aa13c5210a4e3022a11d3b116fd501e0479406a84315bc13e85f6a8370adc1455419856e0aec304432f84fa0cba9b8c5770b524dc4a0bc0550b4d264601d8990a813085414651e7804e479aa03c38d00590e661cc8436a7e313ac32f866720e2084c18b45118cce1994288415f82be06ac0e48116a16f138c0b390b727df4edc28f50b78a32146c21c8167216d4f960b1851a90df0024133886ea7bb1a0c9368668a627079489a443d8a4e10f2133c2671be24c4c7e4422385ca088a9ebc23104dd4f161189120a7170444334537f967209f45c853718aee183489e85a8a4db0bb49b84391809e0e42133c26724d94dc6177802ca6df00244374fb38582097a7bbce311eee050c7d953478a5e1462133c26d04ce37fa991ce33204a4bf61358ffea5c719bc6b643f389560fca94bc1451c2d49b67f593131c2d49a6084810b0cd147ee1778316a3eb0b941718b9ca3e72c0c1268cf4a3bf17743f7519386524dfa8a9c34b2325441e25884ad18dd42ae15d869e9f8308e48c6442588e6477c21290aa9dff3f0417c412d825a319e9cf820d17c707d41a2926a934330d40988ba49333199c780816917c504b610684fd13320bac170812d068a1a6430b8c6722a626848fd88070d15319e10686671d220d14175941909fa198444d937913421a14350869f09d2201c2af86190fbe3bfc8f98c669dff0d1477f49ab8ad63a524ccc34527d64ba48fa8999025a332c10684fd22a6510c1a2938b06760ce488389ab09d60e7c93649ab841a197c26e84e50d424dc414089aaa3eb4ba4096899926f21a1440491f5268e2d228fac999025a4de434288070f9e3e541cf84eb0cbe1f7c1a283390d3e09d430c940a93334ba44cc51f386462c8c5b98b5916924de434284d502620b3c4028f7108d21e74a114999868a0834a0c832309ce048c27e899921323de49b781951f6a050c03d8e32a2a7002480388d293330d144cc511582d2147a883c01700320f0c04f82890362031c88b93eea02f08e45c74be38cce4abca04851e8a230e74721412d841a4ba419184fd1d7e0d14a0c86990c2e144433382e10cc20bc478082471342046427486a10d3e157c30c812d17c63bfe6c0940b082e09d494b8470825b2e445f8812d19b136062b585f097c71f843ef90d90fde0bec9dd8b4a9343199c1a292c5134122ce24c91528a23332c1a2938b041a1a6430b84fd25d23afc288833b067209d45f181b1013e11b423284eb1b0222ca5f1c5610d421a8c32f867f0c3213ac80b839f1dfd144610684fd1f2e13a4273824128860d149c586990c2e4ba41918ebf28320cec19c8999029e06540cd82750cfe405c7d0944117c614bc2af8471082e47bc3f087e521b21eb428884d520522dd25f1cccb068a2f8c3d185649f4337c47a781431f41405e97e8b9098cf319c5be4f7b8d06175a748c5412431376e30d8dda99c74f1440b4ce18efe1e5266dc56b0cda5082668d107248d332e1a28161067522a61d288a897c70ce415f86a2935722cc2a2843e9333180434f4995a6460ce2459c7a308e2065c04e85650a8a03223d1c4c309760322106c7a30612083445989ab134e26543338cf105d62f7c33b82e117024b5408c84eb133232c42918da719b526663339406932b0c2410687a3132a1e8c184820d2886336c66384d519e22e04677868d05c64e34676867f17c526569748bde91671e8c106830919de1a346788b812602331a184c7a3041a0c244ca85211166338a4cac20d0f460c24668820d0f460c2467d8675171222cc9fa8f7e916708343d1830919f62e2488a94428613405c45987a3288608344ca852106124e7c5eb430986122654a2186770a421a1440387df0f4608341a28be3067219fc13a938719c12656459939f041a22cca2183090f461a344ca8f7b28762f324cac68d17ae296c5bc48b386121e8c1068ccb11660bac170866724d2484c9718c530a423c0433b8999132a390c1d991fe91674ba44598309041a1e8c6658e9118a6148433b82e318aa0b3c96a9075023250ba748c309041a1e8c93448b78cd63a42459cccb06121a343d1820d065622cc45b8b4524264f7454651c583a602440d84ccb86121a343d1820d068a136c0b4944324324abc778851f05c21524231811919960bec39c88112162149c8e2942720ea2f0a8e2d07511c9332e1a281691de20c8ca2183090f46083466592690a4e2d8a4d0d40709d50c2610687a319a6268410687a317161a34184925b05c242c408c866f102e438467285312276213c0a781d3287126863d1820d0d1a0c2492d8ce517160d144d0518f97d604649d649a18d1a) (ReplayFast.packedGroup 6 0x4043ef813112f214841c388ff1f0a35ac45686a304ea17ec30c800b1312420c4af43878ce24b7a128c8ff0a622402080c67f0cbe146434c806f8b821a8a033c2e50661007e27788e10ce219fc340801f11b20b8c99a86c1061d007e340867f0a5e13bc10788e10cd619c429a85310a66019c473899b05c61a241868807100a1cc439d86a3061e01bc276801e80df0d7403782b10f3a002406080bf09f204043d8838707ae1dc43ba87770ea244141ab8255224208d42b985ed0c6901be158806300c21a4468182f906ae09a41038fbb0e9d019e10785310a6a238429784ef0cd60d74338806300c2019c3428805101e1cec3ce87c509f20f4403782e3061e0c342db824d04a242cc34886931a064b541ab80310e9e1b24039814501b21572037c6710d021a14402879d09f20f4440387310cd60d7446e88d310c21c54338806e8e2b01940318d250f6215bc7b088eb081e10248658f5f055b12b446a406f80c601842db87b11a56340c17c806f04d21c5415648618d02197c32982e5119a486441c8529116d170606080bf0bf218d2033c20f0a6214bc276801f00ce018c0328f5d0d0223741268874803f019c031865f0182007c28c851b115a35c443084391bca11948bd85c11ec921860338063015e004400e842f0bfa18447b280a5048e170673d82951ea113be45084ef11c214bc3388685101a20143ed873b0b82252c340888d0cfe22e4338830f0cae1a8c30c85be8b8319c433f88b90d02223429784f110c21a1440687db0d4618642e044ef8d022234450806700ca018c4a584ef02623d72277c8e112961a0444688a10ce21a14402873b12b21964277830e92b3228433888e10d0222347a4868492971a04446867f1172218612688608127024c344492d87da415a470c8e1120b1a04192485b841e02f405780630036004442d812503f6077408e8eb491c300244ac898d0cbe018c00d80110d0223c44708eb1068e1a64098917b0c2a4d947a748e18d0223c410780c1015e01940318973099a12b47fd8f75060e40ca456c0bd0036481c34c834702dd21e619293308d8f050409f8dea8bb71cc434882e520521ec22d9cdff0b7238aa185c03324fa4732181c40909d50b763638072841f083c43c426f80ce0194031868326a1083e16e88ad0012252c4da8303041e17844d3823504de26c42b592b922de1f5433b873911c24484797890484df0b74313826e860719fc16e420f936a22b416e806700ca176c9888567134e08d410742dd936a26b413786190ce61a1440686bd05ba24b4168863a85bb09bc06080bf0c6a26b43398685101a1f6c30c88070e620b7499c85bf0ad2269c30888ad278a481c48242dd9e5e24149e288ac84df26d413780c1017a019433582dd135a19cc3428807101a20143ed873b25de238499c8bdb0c3626c4181830b05c20ba4482896925c2400c351851712b61792181d2ef11c225f405f80af00ce019403182d9059a3fb47ab8d4b0b6613bc18187fc97b74bbc99c89ad018202fc05e8065003a40242df85e50ace15bc4d8895b0c221a7c97086a30c12198428b8969050d16ee1ec85ac85bb00244a5806500ce17642f089a71c924bbc2b388e10cee2f6a137c06500ce09bc72789a7136a2fb42dd88e084df24b405780bf05ba26b413789b50ce61a1440887611c3509be4da89ad015e02fc16e8065125a0b447f8861b136224b44d686730d0a20443b0880d0e3a00244a580af017e0b7416890311dea269c2bb86111c3609bc2048e3e9c370b44033806300c2389470d8f6b26ee050c7d64e2580c601842dc8f6f1c4a050c1b4503180ce0194818902f0b723fba77ac06700c2162403585e527b20e7c250841497db24b416880af017e0b742c4806506022fb44d88ef5267217947f74ef580ce01942be8e4897db19dc2b58bdba2de22b22ddc06700ca018c34185bb269e177a2ddc627136215ac2dd820e91630ef44584997837a265a5e8c6152259238e30988e2901719bc77a40578cde015a01fc5b9101600fa5e2c7890f661d6486c932906d12ee63368788942f19b494748efa8ba518c72f8bdb11de285c2928bd117e24d1445b48ef91de5174a318e5f17b62f449a28bf10cd651fc5dc8bc517d3148c3d94bb99a3204b45f448efa8ba518c72f8bdb17e223bc4758ba10aca2f4429785470a8a13f433a84d517724c042918525178a285ca3883470d321a14402879d21e22fb433f945711af47940648177013a235aa38d46328ba13f45dc85650a8e04ec72f8bdb17a213545f886750a5e1a2440388050f9e1e7427a94810d321854a388be907d64d6c59154818d2e109419181a72586364a980c69126022c8aa3fc67523e151f6250906ea8c72f44250945d17e219d4344880d0d7a1904161947128c60ddaa38d47117e151ee0228078a8f318e49308688a8ef1b843f48624a8e351c45d654638d2e0d1ca318a16a8eb19fc319869ea7a74f4c342547382a2142aa38d3d9154551be8ed86a2a8db151c2b2546b81e2447aa2ed45d0ac21a82a34c5231dc5436e12790db0e81519e34f82bf132a0cf40898170a8bb2fc4a2e8bad0ce2074c342940da81a2042a32c5410d4551765f881f5142e19fc5f6945d0a822f6c9a285250cd644bc87b545d97e207d450b867f17da19c432f86a321ee201ca31945d079a14645ed93450a4a)) (q (ReplayFast.packedGroup 6 0x36b46c848399d66050c6c3483583a6364a415c04909fa01ea414cf07088e3c123dac02907911dde01c80988eeb01243da474f81da460a15ec047047d097610d82bd04b91c5609d81390162005403c46db892a0e4c1f3401f8c22007a360c05b00ba0c3a2b9c42f0a3d14ce2a0851a88c70b04131439b8a4a51ca1abc3570c92439a1abd30d0d090c362989232861719bc85943098a52213a156c66d252219243238f7284df198c28d851f07364eda128c497086d08de11b9120848b14943c441e78cda4a6a0ecc6911e3904ae2dc904081830a0c10640bf838e05ba05ec0590db502be1c990c124b215f41f340a381f206cc0ac4067821a262a031c14502863ae200fc5770c11006e25690e88023019c3ac400b803e028c450898d00161a2c40387310012250406080bd0022046420484eb09b6153435040118e8223fc797821111b1002e051820f017a02bc008800b124608040f28fb480170044051898d1142007c06080bd015e002c985933111b24c9c0fd8699003623fc350854d0d3e136c0b491150bf2118a00dc677041e00244a0869114b61484293897912be0ee429940118146263400f83290016018c192400b81462634450801f0036004409283470d320464107869f017e002c4af85271c4102fe137931111b2401c4bf406380ca018c18f826f0cce260c12884ea814713fc05f8301003e030405e8131014604ac350854d09b6079c20481d883cf231c10781310d12007c40787c503ce1a5c35f830109d60464802814683cf1a641a38835274a43ea0f1c0d700e504ae05f80a302620c0409581e300ca018c0308325110e36bc1348f5883c704c442d83470d320c040ec8063002200741928f4f0b4209120ecc063064a3de2095c0bf05c604c427f867d0602002400f820f0d12201c402880f0e621cec3ce86bf0f8a1a84187852f21a2136426b902909d20ee40ec814b0aae156c06c85271eda20ac09541d983a621e2095c2690615028e09883010012083c05e80af00ca018c030820106464cc40518f3f1b5e3d6408c84e905c607940ec81e31ee224dc01a8689061a14d440382b10e620d5c17e874f04d2456205fc009041e02f4057806500c60184156852f061208042b9888d10520c8c46888f126623ec40f286890cea04642748f3f1bbe3e9405f8df71e723ebc09581e68ae70c2405e80650036464a184c2ad0a5e083c184888d118e3cbc3448893100e203c3e290fb106a0d1c34c87cf0d223adc3c48527113a184c30a88bf116a21ec95c4309817a0304156854d0a5e136c27f801f041e15cc36088cd11e2481c344869f101e1f1487d8839061217e488a46c180ca018c7978919063e219c34482e1100e1f3c3988cbb073e0ef448582350b2515ce05e80c1055a153426d84ff041e15cc44382e50d223adc00d80110d8213ac08c81250e820d1c86c86990f66149c4b986130c2a27449b2933b13811b0634883b9077a25cc4e08527046a4b022b9c6890cea14cc40383bd0e6221ec89045358cea4a32299d28d09df046491842ad803e1a820f3c26d06fe0c2a080c3010649007e00f8101126e0ab434081e689db1984a2141e791e2083c05e80af00c6079a156c1011319079e1008323287d040600f8101112a19c434088d106460b8c687935882031a04338820f0d0a20443b0801f017a02bc032806300c20794876820106d20c8c6ef8fa51e7e09ac43240df8a4e1e2205fc8110ec2203c3e281e70ab6037c1b4403f8916081c01f40a380c62254a1f888c80df180c21c40678e86019a00fc01f09de238410780c1017a01bc2a68101017e22b433089690ce219fc3408685100e1f7c335865f0146147c20b842f055a14a43c486910d1a244a156c83d10a2508442a40a38d0a203c3e280af0022028c29985550aae0ab417192d50ae612b442240bf8d2e01bc107867111c213bc33f86810d0a203c3e2801f017a03042a68101017e13b4299c5290a4e2112232c289067102fe34b86710cc2197c05f80bd003600743098289067205bc28f841708c2119417191fe88cb239c35988ea820319c433f86810d0a203c3e288070f9e0d1c34c810111ce24a446a861511ca08e49234101868e1a6434d86710cfe1a1440387310cba198432f81010a3e44540a784650cd602fc00e82870c1e401c489890b0d1a18543c4852711f511963a1866b0cba1a44900878904ea149c307846504fa25b2232c615200e09f44de4101868e02bc00884170a2e25a40808741023206bc23280a4820314d4487406f91c2083c277867f003e197c08085330a32146c03788ac8a6b1acc4898611200e242a299c6710d021a1440387a7015e00442998347014214d446c88dd119a20e42e0c151227514d63388685101e1f1429a8557017a006c0bb88050f3a0b8c96a857310964e3c424457380ca018c0bd81831cdd14d62908529109514ce33f86a30a661484293869900162582299c6710d0a203c3e284ed8aae074c9848376820319fc1a18d6b0d46030405f92070bf618d200fc4ef041e2384080801e84a300244a0839f077a01ac4bf41018d0214bc338810104a213b4098883910c2517a276c8d910920e1e171945e84a31a043388661017a006c0b8896904a20b941c3945f10910e1e298813111b90406340852f068e04041c388d90a6223721c3c52f0ce219fc3428807068e) (q (ReplayFast.packedGroup 6 0x128e02890c3024a05b419d44678c2a16ba085c1070216146a20cc18302f63a021efc42b07390036245800c879f03340394385836e037437043598c6a127c350428f857e0a3a1a9c48f07c90b26836834b0d8509e67328ecb02fa3b8213bcb0904722a4a102c23104662e2a0eac23304622c7a031c4e900c506d605984ca82af49a409240ff81fe0562093c3470359028e110828680c7049c067882b03aa00dc2a7835d027e055c04080630abe15640da896f107a450c7d58027040a06cc0f487070e1a1bbc3678753014602642808441090609dc71784471c5909de180831104f209dc71d4279888e38e413bc35306b20a8c15882871bf508166e78dc91ba6017c23e83111b9637140db82b1220506d61ae854f1b7206d40db8db0836b00dc06781e90e0e1bbc36780990882111c6db849725e6140428b92f11b45018e27e8127019e20ac0ea854f06ba04fc0ab81d3010215941ef81b51b7636d46c981b900be12240f487050dae36c415a82a91b7e018c2498466836b13f40e9856507be139409380cf1056075401b854f06ba055c040896f24ee06d40d981e90e0e1c1437786cf0146461404c827704f2017c36b82051c5a141c71842799c96141c72342778832394c2448e46840b0cac1518279040a384c2838e10840b0a1c0138221062604e20dac0cf105625bc0938157006e0754040835d0a9e37546e78dd10372017c1c181e90e121c14372927b054621d4357811f040a09dc1158dc71b860a1c09485a5240d055e0a2812783a6033c41581d506ba153c1c2856509fa15641648127005e06d40f487070d9e02640e985650ab20244a2281b500e2055c2518f23079e278a0dac1b3036a21444b787511d85055e220805903a615942ac80cf01020d742a781e90e0e1c1437786d7054620e44b7883d228621447d5802701ea055c143815904f220a4280848288cb3cc41f78f26824f20ac0ea81d3070a13f416485650a9e11940938d8488cb36742ac8d9908fa017c067808106ba25bc41e914310a23eac01380f5036607a438387050dde1b5c0ab82a304f22122093c82b09fa049c6d088350bd6167c2d191b91b160a5c6c842c983a615942ac852f01225114067808106ba153c4208a39148a11946ce8d9908fa14d46c28835036a07a438286d713be0b2403188871b4114d62ac8d9908fa033c4b791431b0e03d40d981e90e0e1c3c377879b02b212dc2808441088e366c241c49725e511960a1867503a6397c51d84d501250e162af8465036606e41c2896f1db51196067882b03aa0244a228465090600bc27e8a4506ba12842a781e90e121b249e480728907157c6cf84fd09ca0f7c51c8d9909e236144b78d87122249dc4308a3a88cb033c41581d506ba153c241896f0abe14d41c281e908ca1c146c28d9f04061224278853c88cb14d402f896f07d2033c040835d03d21c140a18ec509121b5c75e84651d8d14d64b783e907be39846cc448387d20f7c067882b03aa0d742a78535036607a438282030906157c4888f25212a3c84242884a89070d7406781d50a9e20ac29a81b303d21c1c37783e9111a21542af848290ab3b1c07f81590a0242542af8854911b0d7406781d50a9e20ac29a81b303d21c1c37783e90abe2444241909510aa056443ac0f51e6a04e2430c5071b35215679985071e59120e02f835d019e07542a781b303d21c140408911212a215478c8f2b0906119436b485580be0d7406781b303d21c1404084890dae42541ae80cf036607a4382820308ca3c5c425c5070a75119615181d305520ac4157884b110e0ddc77d84651e05212e0e9906106f114d61f483df019e02041ae854f1b0e3b5402c855f1db606e424481e90e0a1b5c43a8ed288cb0d0c40a4385837206d476241d589d207540c1817d1056212a0eac1790a6a0fa40ea886109ca13a4446838506d646e423380c7018a123428c91d102e2009c42a811308c90e160e988611056075429a84e9111a25bc0bc818306ee0d0c1c28da11127050c763438589ca0e141e0859707d221e48e8816f091a219c0138113099619a40598287003e17142f4488d82fa0fa40c18edd110e3b3c14b91911d91221e70791b890eb0aa415882af1d9e3b2c76680f325ed21862af81d488cf0dac34c8467235114d6274853490b70ac436b45358306061c0be882b09ca13f443a92070a6a0f0442d8b5b192e21842c8485b9c42216c33a8b4e90b7218477145358306221c42d809717fa14d45a6487583aa157c27e882b10ea060c0c3817d10c23cd443d8ee2910f025c636487b8cee19d45d8487981620314265487583aa119c42d4867891a4aca432c4170a31216e04b8c769073050c98d875187de3b020eac1d309d215942ac81d5240e1a643a8817903a6073c72f81728ea3060c0be80cf012202040e9835d1daa3b64768805f08fa0dac7678e69055206dc055875102020d620eac1d309d2139427e8565030605f40bc882b0122397c2a2885b109607542ac81d31daa3b646c38839228620f40138029021e215434083110cd239547348ecb0b32161c76b82b10b62200a430cd011a3a050c4b78d1a90b7151c72f869702e605c401382f3067221549a1837690ab00a400a86130c220f22428ced51db20fbc6c3433185d20cc2425c83512de3b42424c2871b1d21160e7816e907b074409d406380c6) (ReplayFast.packedGroup 6 0x19d40e98b5909561a145b38807100a203c3e7879d0d7e3cd45918131028e052c08c83ef07e213e4269865509d616341e08b889c03380459186810d3a1864a3c8b729c031a8c30c8e0120e921ce5c6887315213b7e11c933c9dbb163c9658ed09db7152c28c865f0d493b6604b852b20f60a8276bc627102a183a745c681062d39d61a28169274126c674589b11ce93b5609886e89da70a141124ed185ca0bf2767cfa51eb2050c6ff4ecd85a24092765c11d2759237e35e88de9d93184c9734e9b9d361a826c2c6111b093b1e11a8ebc9d8b0d0c1b94ec38d220ba43fe4ec18d7a1cd275ec66f27f93ae611c87cf0e624fea75bcdb10cc615ca6d5c12309d236aa2c3ce110b0e435c96b465b8ad219e432d4eb585ca3bfa759c4db085e21242754daf8aee36c430a8d8511c608540268dae88c717242314ea18cfe1514318869c9d3b0eec2334e9b86ea0dcc3e0869e9d1702444d88f4b052e3d8a1cbc39721713a2607180a69d0719fc3504e81890a497273dc1ad009606aa73bc051009a06ba739c27d270d39be3d9864f0b1939a62d391ad0af23ca2127d21d049d399e08381708dd304740a386e9258d399611a918c91a7234c5b64e63895645922a1c54327c9398630993689ca700ac143828d057e040a2c2c5851b61392e70b902307e24072023c04700f5391e4d785aa9c8b12b431c4e3b9f56404c0869289063d09c6342913904e138e632790809897312c338869e9c571a2c0a386bf101d384e81a9015065a3e7a625ce131896386a712c11d2161330e23b8473071a10fa625c675198638ac30c86750cee2f246258e390cea38946084e399f56404c175896f1c6f04cc45a4e2b8c3238ac3454e319e1e0ce2715c80d0d7a4eea712c6490d16201c3ef827d0be5386e33a86731981384e33a86730c4e3302708c02900320492704c08f092e49ca701c5312505368e6d18ea11d2e0a4474e4dfb897e11da6f7cf751e2205047174ded839e4fb26f2c1cf02ed377e17594349bab3ecc3044d6d8cde35b26e9c52b1dc537461a392209b9f0d1c1a1816e9b9715f42bb85e29b9325bc18c4dc7a2fe0be26e2c61b0c710bde32b856707822f4417b84ea9b87186400f4dbf82324a32399c73314ed36ee13683f69b6f00b42c282851b6310bc8db4daf814202cc07390cb051136b6309820c9b17039c05047858cca197418b46f788fe071436b46d381b6362a0acc34706ed001623f80d3088e141c0ac86f70de61e143698421000a02626d1cda320220a547ea4da3852e0a4c7e84d9f81ba47026cdc089068a366a6cec0e524dd366e04f934c9b3310a46c8c61323b9363e1f788669b170aac8894d8788fa0fac8874d858aee16b20cfc38b033d35d615d90609ae706e493d4d1b81e6346a129c603051d078e248855f0a99000e13581e30006094a6b7c69b0cd117462e785d09a9704cc1a04d2b85da482c92f4d258576032424f8f3483c709ac0f14d1d8b8e1b6a68dc2bb223d340e076807c9a031e6c25b4cbb87d6468a636c57d0c06175a2e6c5cd04bd2fb61ca84ea817b036405e4bdb81de1c824e8c47b0702108a4e0c10f271526f603080eb019126d60db82a90dad219e06c807288b7116c43343fd868a06c20cfc3fd033d26b634689ac936326c414a82911ced26c673982931e9926b63478691183d15662218558934f12741f3499b9fbe3ffc1348e3293271d3c386498d822605ba4c5c0ed28f526265408239158921360f2884d0aad260e08e8e0292ff0fbc1f58e4492fb012403c497981d601f24b9c4d525490046008836092d7025c4b5496d8a4e38da48bc6910d1a245a4b1c4ad0ab924d6047808d01160d04333851e92570b3c164487f8112022c0d488331cce21fa490c61512c523d683a90df20d920fe41f89351256248447a888584fa023c044808d0116025c74d8e83083a054448b487f910a239443f4967823a38824b1c3c1289d25864b089670a42258a4b0c5230a4e264a4afc329063125662978f34929710748398508926f19b47b4492384fa0b2248cc09708b1244e7318ec8921f3a247c681811dbd242e26a850a9203060474548fb91f624046b782911ae9240614982951bdd23fe046808b06860cf247dcd731bda0a5c70445d58cfe15f42ea42f5805600a417a48558aea21521ecc3c107b22f42478c68d0a561e22422c51f108a1462475c4270a7e1462473c5270a562882472c08d011e467a470c5290f112376863837a91b3065c28f48d5882e3602469c4b1169d234624c8518919b2a2c1198b80918f08e48cc48b98cae0be23b7c5930faa1ce49ce90b48ecb1dbc3b248b58d060c7a456c2e5114309f4199489d8afa1822183cfff1ef20c1c81a48958ade186c932488da2564f5a0e3c1cb038e3e12443c3371266180243ac6270c1121861a586912125215612e85de90a349a4016484b82324b6a424c51f04ca1462420c23906ad175631385d4907308d41ab48358aea20ae30a83c10b4d20a631392ee8f83127ca2c415382a6164a3a9c1cf06751d4633f86270bad1c3e23692868e1b1c349908df88e1b1c3413582691fa91c367e6826d1fdd1c2659a827d171907a62a881e88e0f016406b82a501551b9634b81ac803b00ac011801d002e0d149c846c38cea14c43e045598702108c97c83aa8087010c9b5453d809a48da29ac4d5256d)))) (q (q (ReplayFast.packedGroup 6 0x260461b8ee105a22b424c0c00908a61a34323868f068623fc60284ff0a82151c2a28c891916437c34f86190c5e032477081f71301437e60284ff0a821a3c22986610d0219fc7f68bb3190e41ac56885e9049a3532846c00911fe415476294550cc249d41418fec9ad709d46e14ad78ca6191c64d8685100e1cc456b8e5b09e5301622986a3068635ac346868f240e17ec6448bfd9ae2483250dc42f0c26487c28e909109c605ba229c691165213fc0048691180e1a3c60085410d1a301447c86930ca6191c26d920d17fe487c20b84330d122ff496a88070232286c3be84eb073e114c25092a30c5e1a8a7bdc6271f353cbea1c81b09d7f14946714ddb836e3b849e982b5090203748a34d8d8c2a11da4e0c54118712506347908c91ef09647bd489b8d0a498444842b3938204da01fc56f1bb50036159800c80170dfc01f40098016002238bc3bd1b090026004936e80c30d1c38b400980163afc004800b064a363498480608013002400589410d12201c3988f2f11364f1447b50dd92524ecc72250d783f64346192945496cf18545b350c18d1e3b8a85bc6110d3142d630d93ba9e3f0d1478f50b3869650b483650938ce6424a84ac61b09e522e63e787311172223a849c61b1dc12fa63478be89fc3158498f486f89aa13da2dcc5b91fb101960988f6680c30194030886e8b7316e47f0507b8a4a3a3a83bc6191f35083e2be86271c91002e00584fd041d41ce7308663243d002e2a7800aa0cf0a1419f505f80a64efa82cc4db20ed39b68ec810d249a073473650578cd20cdc051505586864d8c74d492d8a523b8a1adc35b1cb224b482f497f8ce619dc55047678c0e183415f80a286b70d6c4bf8e4c8c3b18541e08766894f18742538638922715e487e83b70b5923362bd82130b51231e46388cc921f243c489502182a24b8a73fc5ef204136a60458da8921f243c0c1817b1cfd40fe396932e8ecb113c01d83eb06fe361c3b283aaa067145c6ef45138a26125c1cc4ddf9bbe38c40bb4d738aa235ca818c35f2049265e2f78f168e9b41c427546ef86fe122e02f848b2221056e0de8997065a1d34377815aa05b138c270802c857b084c15e5015859e2b2a808c6972492455c34f48958ce62252804c52722e540162af84c69c6338c41a0406f893201ba40fc083103d35ce23d80dd1ae6419a006c0cd0019400e05880c5099d3fc686593b5243d3fbe95f86849fdb0d0c19c4fcda2860c7a428c061008a21427ddcc730a5628fa7d8d04b02563ffa7d7c583086a183a7d6c69f0f821a827cfc085054a444a7c6d12b04e53dce11a92ed26bd3dc653a8ec713dd3ad611a8eb49edf1a049014f6b885e36427b4c3970bbd0eee35483bb0bd13d963478691165d3d8e3368e8e99871a5c6614f61895a19027afc62723b93d762f093848aaf1efc0f293a50aad286e08e8a1a9eaf0eec6c24f51893210da7a6c62b23b93d2e0a894290e810d8e1b187590eb61cc440491f69e93302c2948a1c9e8f30a42948a2486630d2c1984ef39de61b1c7a34f338cca0c62798c2e5046a4cea796cfb3063d3cae96194531e4f1d3c23b4c5f85620abc7f44a339466317c0ed8a6c9e4b4ab428c4f23a6c6437276bc57d1dad3c86764820c9c770bbc71d4707868e40b229ac5230a6912560428706815f12540574efb804e3bea78ec58902593c6606193da9e2f110c4e84cbb88fa32ea788c0f322d53c3e0e491168ea315f43a843cf805e0f3a783c41113153c1630891ac8f571a3c3d54f038cde4d0237ec5290df93bfe33a90549df7005485b4ef58a9641625f6c2ed24bd0e2e1c58bec9bdb19ac3378b7e9723145c6f6475780a21d5a12bc48d04ad2e3615f860323f9080e29d82030e092e169aa903e96fb048c09081f896e7185425f8b67877611ba519c1dd03ca28ca268c4d121f52d663e7866b0a4e3a5432787889647155439f850892c7149c4b148bd869622f2548c6bd20dd13ce2798b90940b105c26d9346917f053c48846558a6217043d387bf21f513ce32a84db09e51456333865f0d4214544b4465596e619d432a8b8526fa2df42908a0516ce1a14361880709421e9c8348417219a22fa502c655170a2df429084ad171913ce5028a9116e619d432a8b850d0a203440786bd0f8a155429784f30d45281632a8b8516e619d42568b670d0a201c2588b59152219ac1dc84eb02322c8c0ee8a05041a2cdc3c44b238caa2e145b986750d0a203c3e285571c5614bc79a8b2295232dcc33a8655170a149c5b38685101a1af477a84b10aa62d641dc84eb023238ac59192ef0c322a4431d4e2b826238aa77ac64115230b345484b8d8caa2e145b986c316f924361a1890c9713449c3444b498e520a8246bc14f0a3d230e12c8224917f2ee45c448bd85d2439232ac655172121ce292815119c5195632a8b730cea15045be85450a8e22fc46188bd16922e34291852516ce28141a386990c2a2e240968685100e1f3c46b947510e5235e1a381f511ad2e3632a8b730cea15049c448bd96e619d416786bb059e2dcc33a88bd0cfe1a7c460c6191dc122f616786550a822df45b984d50cea4df4335852f0a9e22f44608b8d0d0a3b84403880d100a204415a86210f121af43ce87610a4641bc6f9838501ba1e6c87884b69dc3498c3424e018aea2f4232acb9116e613f470084a10aca) (ReplayFast.packedGroup 6 0x48409187b50a8214cc72f8163241a4b4c24685fd099603cc124894d227244b49469006929b449c1138da28f6b07d43da8d230a8e05dc69b812701ca34ba3dac879246e14de0bb8126872307d41a3944509d60e449438d231cbe02cc05880b50f6908ae1a386990c2e08ac0908123129a139c95d84b5068e1a6429b8668929b150415a85f9241914de0fa86a10a8e495409382df1a6d09266018c9716aa21ec946422ba5760d1c34c9457049215142a0822a84931a746a8862d225508ae2a387b480c30c9403041eda49637ca0f0c1e1187631044208b3a83c307b40f0820d045610f400582490cda45b46488c8b03ca1484a08443d885e472a124d159192d08ae005822b0cda45a463b843d192108ae0058c97191a31cc335843c83c30cac005917b1b963584764894d129e325c63d8c85192a0b3c33a86891bee20443b0836116aa376c167868910221d841b088050f3a1cec40387310cea37dc0f081d709aa0b8c7b6813114ee0d3c9c6822b09ee0c3c29b82489b9745ec1a2800b2092460c337884118ee322c2918be90d2a43643968dcaa09345ec82451838016325c63d8c8518e619d4a345029873e0c2e814830a92bf0bac778896f12bd45ee26d8e90a2e722949dd47ed84fa186c9c387ed2775401e5ca900716511b0e29086c2a2df21ec342516d80161a2c9b688071d722d4c2908b50a2d3002c9b6884116a6149c5a65159991a455e34581e52819451e1ab907f09e544e68938357180e3264172933ca25b08e45ad41ed83da13fa893cb5b20a62d5a824c00b16b62d345a8852326d907b62f581ed224e0ca412082d7206a3f7c812904906be15847da504984722cea7b4cf791e26050471949a18cc6199c7b447b58d324b143da81f3287606aa0f6ce830d421a8c2f192710cbe1a041919035209241044d08f79254e04ec894924d018603140f684eb03520e4488749a1934213c45ff834b1761428685092c3036144ae88781f322d203223dac4eb0ac206c40d5846d009e1ed40bb51279806325c61d8b5505ca31ec33a8689100e201440887310f3a1d84893834b176e1a04350852f0a82321426a84f7224a37ca893cad506c138ee5fe86811f563cd471d854702e1447e52289f7200e282a179c93302e20bcc30051179b3a03947f682d90cc243a25fec54117f9444607280a68e9b076c76a400980121d326d4c0091b5140b6004902ca0ab002482a475780121d5a7d6c0091f592df60048b7c9d37002474d4dab801236aa723c0091c8d38260048e08a21f002495141f9801207e26cdc0091b35346e0048d1a9a4b0024692510780124f724d7c009135d440e00493908f8300243e0451180121442876c00926a5437e00493f08f4700243d15071801249b24ccc009133112e600484b89c870024721506b801249d282dc00923d507ce00481f2a07f00248f24fe5801245b2064c009019112f600484bc805b00240164faf801241c2788c2391fca37ca76bc1df1be539e60ed8368855f15041574dcb84723f6c6e590649c6314c45c44dcb98c62eea6dbcdf320de074c73c4d658a82487a6b0cec91e39357685685de9ab7220415a4cd18ad219e46684d59a3a214726a8c009018a21e49514d4d8a82485269dcb5310722b4a696c00b26d934a673c86389a3f15f4a2848758c2621d2643cc872571341633a8c7a95ab0b4456a4c8985a22b62643d03f0fa91d462ea8751212e3b5a641c151012e0642602c65f0732144c8d9460f8afa189c3074ad78cfe1b7a4c0c009068a05a48e5843526cd1e461e392bd09d502a6054882f0f1f012c27546e1815220bc0268d848db30024a358f111a7514e63f793ba89531504331865d0a3217fc15a44538bf61a8a157c79125ce17f43c7400b89fe002c157898109b61b8427580490a8214cc79a896f0646347c69481411a090abe3468ad70012002c26d86e109d64abc4c084530d1e301436c86110aee50ac721866921fe1a0427f854f0a8214cc34c920d1dea25bc19a84330646007c6a88d5d1ab634a46b0862f010a0abc02f81c50952122406480cb0a711b66229800b09b64abc37084eb18f20e3436c4c7980120f242b9816d1b6d3016004867f0afa189c33482f105e6390ca038faf066e147a4a3c4b50cd125160ef89628eef0bcc09246e18232002c26d89810d261b8485684ff0a8214cc79a896f064635746b08d2909e232047108b4e8dc3002c36cd20d0a8213fa25ac00920b512a66b0920d09e242b46ae42b58a821a72005c6e10d1e002c6418981186e1a346448947128a191c6458c050d0a201c40688110e4a1af43b08c791b960b3c8378df306c212b488384a9096a06dc0ef82b50c261b6430486cf04ea41943bb829c98f31a3c4c08c37059e0b5c6ac46e18d1e1b84645400b8d1e322c00586e18c323012005d0df0cba1984347868d1912114c00580c3018e0a0c26480291c61002e004868f0d1a322422990df0cba260461b8c8b0d022ecc33f8c8718f219842a78947128a2524349864722060f9435185470192032c16790ed180a1a149e982b506a2188440386e10e4a1e6c25b8d2d0d2e184419c8c850bc641ac03582ad046635940058d4c9a5b1104303860925e610dc13a8029053a04f422781311a59440e2a286a2a1db191c9cd50e98c5e1a7a873cdf327c24eea86fc68f19164b44602c6470d1e)) (q (ReplayFast.packedGroup 6 0x135e0fa9445020e049a1efc68d11dd081e348868d1741046e08d8206856314a45394255944614a461142078e7604c4872830f040e0ac412a87130d5615c426b87b0875f15fc1ed83af09c20f7a896c67f2405449e9998a8aa21319fc8845125950a148c544511f84223db408c822709d6198c2d551178a82443e7508f9b0c66443a7c0c13109f132a67c0852b1951442631985d6a09341248b350fb8a42292a824d049140214a45c05049877242648248211023a29a284ccbdf0a52284a83bc9e90a562b82830cbc30a56284a827d46f06ed12f6741854728ea12f2824c5210a5229845008a13246204641084f8f8cea19dc5e64be7877211da1d8c125005a0ec400449018cee19cc5f3441989e62cfc59691c3163109e613c841912023e3a821c6910d1a2ada81dc677209d2b1e3398ac6a057198c81589aea0732f047b69150a0230d14721910897834044294852b178140268048adf0a522782808ca0d0a4e2842536d0d514d92c2e623852b145d2b8e572852b13d927ae4f5852b15c529ae2958a6a958f19d433b8bce956b2c2c5508ab511ea2b1a792c65d1e49401e1188ace9fc30c9482a4fbd969a148c5a84fbb864a3742179c3430cfe24345fe86a10d3e073c1794bbf8a5614945df4f8194c2148c5264ca98a4a32a247ac27d11e93d2e5a18527167937660618dd89e4b198c2a08f2505693cbe33a867316e13b9691b86e49dbb007c8cf862d086d3b563408fcd1e69044608883189da3013402881b09d5f030c159431f8d0230ec34f82c1063d391e09081231c8d37561db8dd490cb14bc432457b8cba199418c8105026e030c2bd4ea786ea03bc16c42b985724182266c0b3018e133264acc950b5537562ba83c7192d1bae93f86eb099932ae292852b19551e169448dd48af715ec12f87849d47365c87c90a28b5f011ca2985ae91d71a04924813311d5390634087b489f7449427d4e37802a02925cac691172938c648884971b91161e2c381569bb739ec05281269b93136c4244d6584722a226aec2eb041a34ea6a5c2eb1a773eac8098e411c6d34ce26d86689a0b054472b4c979f5e441a64ac2bd0829324e1758dc91a951c464b78710991b105c9064c85891e0e5a637cf35093e4bba61fc5211c6126ee1df89ba987314947a548eb85d63cd418f854712de04dc82e8340886314fc28c88eb1a4610c42198f80986f0bac1a28c2b9de225bc18f46318c6618c40644bb7824200b25cac68d18550c6e082831a96ab04647684a3ba0e219a251bc52916a5132e30984ca944f061c1504931944e28dc51d48bb9fc224c20c6c18d00c606420bfc17f11752c560fa81588c5718a431580c895ab35748ee4a3f82a21432505c52504fa282a110c22105190cce19988d7882e235a505c41d09aa0544757850e8f4b1e9428749c183ca3b92482c1dd1da921ee29790fa82c730e451f8163176e30dc61c8163138228fc43d8bb70a5614944828b5b191631dc5fe84db1aca301c8968c9b0ad6047476e49058cee14ac2928301120a136c8b788070e860e1c299814f17fa2d345948d6505d20ccc13e84f2920b19dc1c38b5090f730e451f89c102c621ec61b8bb690f721ec79a854115aa2eda43dcb1514162eec5aa890517fa21eca308b94987328fc336800b18721a5439c8c3f16b604747de4c3f801619b46994c3d82623de261dc3590d3d30e651f866d02c6002c5228789100e1a2451c47cd8f9a1f5ca054a3f82c628fc64b8c390a5214947dd8c8d190a136c2a08d65241a325420b8e830d66324a61ccc97001634147714c378a5234ec648439b89aa0e6a56ac52519162d4441c8ad0944f14942958c6e9383058c56a8c3b1882289c4e08c390a52259c59d49c198821a2c40387df144e002c2a78c350cea3b8c292852b186e30cc26d89c1241a487c20b8c3f0d66360483b8c3c801f003c2104ad589fe376c56a8ea30a561494753868b191631dc0ed854109b635948738c9b0c32186c7cd8c989d4f20443b08e5c9d4719b400587890eb239760ed8df29bb7058c56a8a450d16203435e9173223d372e7088f80946f148c51b4d378cfe07e43344ad5992e058c56a4c718c320ad25dbca4513ee20e44ef4bb58a524db2281c4d50a0613da56aca3f18f619d40ed8ad51bed2d5650585291769040e3138102947b09f48f74905941614945d945118a2214ac2948c708bab12b49504511947a149c51b4103820642e42ea43498cd23974272846e83c30d2434c416383c2058c1a386990a223c846b08ec9192e31ec64a86750bfa2d543449445100e046496a87df0cae0b8c5db8681202114460f0816311fe0d1c34c86171b9634dca2a81b10242048c27484e7096a241447f86a10d3e19a431385f9234214426e5cd37222e056269bc1f509fd34bea3a80c898070b94a004305860a1a82124c2491806111c2218ea2980740e42278ea684933aa482184492075058e0f081630492048427f83470d32184c0fa85fd024e31cc0bb8c030a8e3a0a639c5411cbe11749064c0382ee253e06180c50a8e253631a86a28f6b151c35045fda57602742358d230a8a151c0649457120a3742124c3470d32092427f43919e5e06ba124c34703ea51140d5846d08d613ac1828d2282c7058c27f422b8d424d8434f416383c20d1c34c81f50c2e08ac32f86710d0219fc84c83910232) (q (ReplayFast.packedGroup 6 0x20443b081d7059639e407d42db823601945048a95162604741188e0c8237019408d82db0d16203435e93bb216a18646838b2085b7075c0a5c68b10221d84406871d0295075e345880d0d7a4eec85a86191a0e2a820a5c2cb226a08c413981451c19046e54a8b1304621a2c403880d0e621c749e28b93041a13f4a128ba481f71a2c40686bd05a2424c31d830b142901b6113811907b10196032811b064e0b5c33b868510221d8440686bd0fb6052c16893f31d9a18ec07d86190c3e341c036414b8cee1a1440887611cba19dc342866b059e275c418909321f6278a08dc065176a19dc342880d0d7a1f6c403873123324fcc6478a77023627d416685250c762d0433f8c70823728c49648b4680db17a442983e9082610042048e17203e407403686ee81f70d440eb836680cb03ec33b868510221d844038731064e01940a5811b05a24f64250827105ae3b3427e85e90aea323c1b0834b05b618541e08d9717a23a8c89e823f1c96007459442db90de12ac594917b1f7909c616892c7226a04fc0a284fd05ae3d9c38a8e168237052c03280fb0cee1a1440686bd02362a1c27e90b511ba2a0c33f8b34823719ac33b868501f601940a58c8f101a1af44038731100a3f3c963822702320f6485a811b0a4609c445d912d1569046e438811b15b509c6574887721f5052e03286770d0a20443b088070e62052c168836106d20d2c0f2820d14ee2cc20a5c065029608348c6414b81f6083427f86770d0a201c346866b077a447c8c185e10ade2ad2032c3270cee1a1440687db100a052c13893f305b622645a382d727920b34250910f107a019459f42db8cee1a1440288070e6220343ed8a7704e319dc4368a8109fa2aec55f803f20a1052e07d86770d0a203435e87db0ef6201c398868d02964fcc64782db16862d1c7a58d7d1c022cec1138e6b096201c4138861907ea092c1e58e4e85b74b1c7e78119044e0f6462293572461052e33b8685100e1cc45408ac314b64b1c7e785270232089c1ec8abc81f7052c07d88f5213a19dc34288110ec2203435e87db100e1cc416d82d127e639e431d90110617186468342db93d24b24546414b91ea03ec33b8685100e1f3c7ca868d0e620b6c185839f257220443b0880d0d7a1f6c193814b05a24fcc73c863b140627ec30c8f9b09fa04c441e8418829719dc34288090cd6275c54387b30a4a052a16dc6770d0a201c39882da883317ac7bc42db864e445c824919881f723d48b680fb064e13f42f582db1ef204c457682d71d9903ee47a86770d0a201c8b689ab10721d0c27e81631e3a03ec20c49aba2da23d433b8685100e1f3c7ca88050e761cc4346830b150e22f427e8a7f1ac226aa84ecac5064e313c824c4fd0262058c2f58f7900e21c5471948f5864e23d40fe86770d1a427478a8fb50bd64124771509d8cee1a1440387cf0d1a461495c50298aa644d247ad02922da19dc84e88f4a05345b48ac90291e3a46328acc6770d0a19ac43e8aed151a456487d516d8cee1a1440387310f9e45b25dac6770d0a201c398868d233229dc4fa8bb51685466654092c913b9464e0918121135d46461ec8bd10246048449089aea31b29fc4e08a8a9c5709345a348f58cee1a144088761041a23d45599313184526ae54289ab1505052e33b868510221d840ed83690cee1a1440786bf026238ac0a5811904da48c4544518581fa2ed446351838e620b8ca02516f8d1a4db28b6d16d158a29dc5a2516da57245a6119898888b314ac04b84ab08b1111641b84451b89262e4c5903187da38ca16dc13b0392030c05890351f6a0b6c8185159a0ea44e640686bd216942960ed90a4a22f2cfc9648a2a966b201439d880d0d7a41bc45e84ab166a34645b240fb8d0a201c3e7866b1f2a40a407d91389aa3030c6a850518cd641447b6510387160f8a87dc8070e6220147e7811b258d057e09c813b021e057a86ac2a709e5414608d8210949343ec5245011940640a4538430b9eda0e7c2c5830a9e2b43540ed8f1518b93e4e74691169e1724d48084e398c8e38e20f4c0dd03d13bee330920291ef160447b4e6f8d1a13ca734c0291df536ae26e8f0a9647148459145db8cde176a6cfc4e71b552f163378bc490e71a444394cdb8d1a3e4a4dac66d1cdd093e348824e83b314a40ec42dd80b20b724a5c0c328cd227e3468cda8f63185473441e78d1a079a32dc66d0cb50a9e33b838680070a9c00140db81b626d20dfc1b91b3d00160df80048dc7148c4a546c18cde41420f4c1b903d109ee348827a8d4f18449b842098a52469a08fd363220500fe33c803e823700f439d82e30d821a3408d40fb82321a34402879d100e1f7c3e781790ad63e5495c92050ada0e7c02084eb09a61ec410480fb023e1b8c353805b00be13e444f51398d16203c35f880d0d7a04c40a483f120dd21be34588050f3a4de45ae912d1d0604c45af852f10dd15b61d0856d0b19435651781e514d142960f289fea0531a2c40387310f9e1a342b590291f2938c62928b5e99df40f482083eb208d294632f89a08dd71bac52845d99b9210e406292431c610a3e14785d8996725849b64cad873e3e525d0c3b909fd0ac61588cee94db284c2928bd691bb203435e92d127751c4e3758a650a462942375c5250a5632b2355d0d514da14ac659457f8dd610542b8d0a511b9) (ReplayFast.packedGroup 6 0x14449b64c6d80ca482c3548c0918d93b4e1788ed2a43327dc96386eea42b191c8f8520b9eaa01928ffc7e31c8a115e20b91fe866b14ac22b4117850a0cd408b802ca3ff18644ad4ed38d52302476951f7a5120ce24eec52b13b947ae2f485aa9e934d0c19c48e791ce3d228eec35b082a058a8dcd1b9072201347355015859a405243fc08d23b9024e33a809290d721fc43551dd8112368a793d1971e4d41268ee8668851b412414651e58d02030c61d51dd844a3eba307cf7b0a26183a8e8c627003d473e47291b29e4f1a5c8ba8f26a39b157c3504491892612443514b91972235c28e5c9ef012e2b9a56ac57d15a910a621480c898db15dc308867f0c4e31b456a47cd8f9a4ae28e0c283019146e673b93a0a36718bc31680c8a35b19fc30886271ebe31b48568d1e91430ba44504d9d9b3a30928d4c27d098b4b4466d44bda57607d469184bd098a413c58a86a30c5e0b626cec755184d25364a6941e8993151432e8b151b3a0b7c00c84c8a34f105c8cf51a58bd24c8a1fac4db1e4a0fd28ccd19914ce148c52951998a56149465747f38cd61fca636c01f12b6178412e8c6c92af255c2f5518d8bc2255a65bc3db196d1d5683a875527e50eee1dd8d84a30b12b4361518389aa505233dc67b17a619e45f7467b8cf619f466b4ab5a45e2ad27d1c61104c230244664f558d5236141de85e882873e8c7aa81431bf12b76131870c929b14842938adc84cb490c132894ca2db0b34770494d818603144a65159a14e1a828a5cf192191447e1688df6a22f29ec2948cf6a21f1e8c2394cef94ea14a4678424f8a4a093a4c5d041207a262c6774c9d993a058a87dca790a5632f22dec3d10b791eae20e87aa9dcb3b9467d439d873a00b24bdc97b0c1943a6340831922861a8286acedd071a467a84ed31b265941b6348868d1861418e843869ea0a348c420484fea09343a414343bf877e48c281bc173039e1a82815c54b27c9365e323923881433ca40258d8b014211bc05a8e549b1f00cc6c742518d3609443034483886e120c714439da05a0e7236ac4b51b2e00b235bc0990d6e1b52808c66b20213ede9578fb69b8b159c71f473f9b8a1cfc35945bf8ad216fa813c39f0942432a808c8090f661a3c34888dd17ed36861988da120d93ef633f8f1a88a7114c19c4e31873e3aca6d0c275029e3ada6bdce311af60794537446588ca36827dbc4b51a6535ee7188a34851f35ec1474d218a56025c69045438a86032278dc57d24ae20542eb49b18c262b7a47dc9b1028223ea449c6990abe117428c4279912609e46d04e3d9c7a3edc0a28f1a9e9b295c1e88a709e7b493441e89109de715f47a690c90c193b9613e8c2c9d472164816851a9cd739ac1c84e7f8ac63b92735c0a5016205da727c16909c210d428f45bd8ad216f4922858e8b07160c6cbce531b2d0e7621a839c9c7f184c8db88f90c0d1b1e83186c69c6307740ed8c609c5f1494653c529194d38b62e486089c5318b43514e0b8d1e1a446104c1d8d1e1a4460e4dbd8f8e4fe26cbc42d236d34067198fb502863de265bc3dd0afa1322655c42b0a3d24f60478089049224f22adc4b10ab517be2f78154993b178c5914c71812e0a82134c26926b931167e383ef1f89224e779814511252b7e237923d06b5243e25884ab15bd15ee2ba857a8d8f31dc2568c9084f31b1c6de4269921e09a413c4c438c2611d2606d0ad24e2256a604c25d08c6007a5dacbb51bfd2efe13e8894976b3fdc1f78ffa92af42b42e3895a929303bca0c48f9857e0a1a442c6090c16023c25a484392ae24f447c8843110a25222f7cbb504d617ba5dad00b1cfe409a5d6cac71dc52e968f18b228b97172c1cb4b938166030c0fd4b85a29607ea59ac0f3239d2ca68238e3307e240f256dcb8515b64dd47174b239c66411c1f79040964320f43504ae5999a077452e4adba06e0fac7144ac98112023c2384ac3857618d255ec3c7024648c255bc921078240aa523cc9d0a4a291a55acab507b1293e6558a4e94bf149c291852b14bd2ad61e0861528563ca402680a1016a039c550c43f21991bbe377852b1c61287e550852b0a46287a550cc090a4a2872514c675189614942918a46906320c462185251451296e606852b1445289e89a82cb0462289a525c4db02360e3428f452d8a4a148c52544218a5a1d8c21041f9a4a207e48834a37a3de502c1c0848725f528c65d09230945b19d48d24a118ace38fa506c227053d27de5df8a0d0a46283a4f6c6db08dd26d6508852517a926ae680838492c33cf465b48f5895a41ba43bc68510e3201c40487cf136921be1138f6c906314ac2918a2c8b771a5c2dd471da55e258238ac52714bd17be7168e350bde382a377c9f90a4627f230fc4d50d81106651b89f687eb19fc77d8668879714ac7c843678d1a238216dc61504e34e0c23341d78a622c8a08dc4db27de2442032c06502362a8c5d6814b09e5046e03286770d0a201c398811b03ae019486a89ec83af075c33b868510221d8440387430e62019427982711f9e29dc8598ab684e319dc34288070e62075c03284f31f9e089c16d92c702320f64408876110120c9c335820d117609c45728be915f50b6e33b8685100e1cc403284f3108229dc58341d78cee1a14403873100ca2b2408dca7709e503ee11a8fce80cb019408d82db0d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c55e92311122412408c91d305c21a2c28f8807082e1cc43ef82fb09e617d42f8856f0e112246331919309d521ae79a8c6f23ca153222cc269077a23c422c8199001a1a049778f3518de479461d82bf202614dc2a6445989fa09a60cc800d04d211641a3868125de0aec1ac82d9252a453459a88470442039474d87551f2613fa423c34711d60832421c01502460e423aac34706e2049c0d881211bbd176671b82068b3307d41a38dda88b316642ba8269058606640068459283612f497794750c324a5416c80b11baa4e9c2e485370d1626b440387310d060acc45a866705c213ac08c82fb0dde1fca2ccc269033200341efc68125de0aec1ac426984d22c5427f43158aea375411084bc84d309a400683df0aea1a0c0cc845920c612f463783e11baa3aec29b869706290f869578917196509a60068f3504d215841bc4269801a0f7c79a859907c209a22ccc5991d7509a600685750d0606647b7845920c612f479a882f078e3754a2980211086049413485998d2e15841bb4269801a066422c86831ede40dc97786190b124e1434c85c906da21ac4488269108d14de2ec9230897b0bb446142218d0604cc14590870442031c4d044598d060bac8098fab026639b445a43df87be0d1c0cc800d162a083434092ef18761a6483180b9058217a424183b7078e41c422c4483a3d6198c72384ea88b30f1c2cc904887bf066400685e90d024bbc61d80b3057e029c6d14315a2b20dda15ad1fb22860c52103c1f509ae14da0cccf55001a05963548d85077a15dc1db88e5078e255c64b86271a55028e3408e9a80872a742938a96801b010c051800d02ca0834103819912c24db20ccc043014600340b2820d040e066427f83bd11e24db49188ac71b7e2e5c2938b9c82cb010c051800d00ca0d1c1ef81f502ca1d549b682b508b2120c96d8119035613ac182c65f0609120e5cb8523173511661e384e9288a0fde16f8b14856b2c5c2918b1a82cb00340518be300c9028e00680430d5236140518165077a0e7c308866b21220ad434883f70d161a4433588070e621e243a08961023241421fbcb13162e2c744f582cf0a4e48e215ac68b172e11645ce41659b0a23941a284bd02c9066658b8b11163a2c64348943c814736141db857711ca184400682b525ce2b1c342880d0d7a066486a848312b61864317862d0c7207cc25080a28333184434c854109b60662135c68f0d222e6a021c04304d600341fb8aa30cee08344d6894d1dc52a8e00683f7008609ac106867720861a1477188070e624d5c9188119258e449a4ecc28521d905961e383b7005a13a40b293c0808719dc34288070e6200344ec8065154607d41a392c7023251140d58043249a0c946c94aa38cee27643aa826b154613ca281c8a10262140a551d125191d1d5600689d900c2019225ec5771da5066629986a303321864694426b91f609aa1fbcd85077a38ba030c34700c2150425e426b84d62a8c27983f716c24f243aa91ed16ca226e1de88f087ef09ac55184f311360ef447893cb07ed226e9e5889a954700347dd806480c307d472f8b3500c109ae33b86851b0a0ef44ec84c70d523024135889a93b31aa46c283bd0bd2184415a490f8c224242135c80d0ef636141cf845904d62d3244dc89b16a5116640686bd100e1df48ff4445a6f23b8a15acea10c4e19fc7af82b525e50fde3aa8b82801b003422283bd1b0a0fdc22c48f18bc24e9a22cc66b0d16201c39888f108b2243c4f8836709e523c654e89d906ce2a8a1fbc445077a361400686770d0a201c1fb86770d0a201c398890f22a21d968b784f288b31cc4335890f13fe2d8447884f287ef1cc433b866b201211649638ee302321a3c346876484d712c41fb846904da09ac7e54bad8cee1a144068b498d7a3d8256ecb490e6923ee33b92b4888b23ec222800d15b923ee00688fb08892c8634288070e6229dc72d8bc115c7194c7714add8d16201c398890e93d712ac8f68b5293374db41928d5e921f08c453b8bc11e0523ee3459151101a1dec263851126da226c34684f31b0a0e7c32391ed27a636ec6a3489b96c212ac9e44765a4622bea222c00d088911665458e6f08b11116192844488b323844eb4445898e40249b68511121e357a1bdcb6b02a227ea095c5631f69003627e8589064a0dec8ae9111166a0b0c234868b101a1af431d800d0d16203435e82c3061618ea006c5e9105a3ab47ff83e5208204ac3b2903d28a638cc4cd8b2300190dee22c868b100e38bc1928c6d06f61114636867f07ea0bcc8318b21177a1cc4192936d243204646c98e8911f51116345880d0d7a201c3ef85e91ac63f7c8128e3304da2eb457189eb088a226c56644599c5e39bc56e845886f7514c03e8f9701d216ec1bd45d99c22176256ec3f50dde4db222cce2f09e61a2c403877d064a17a49bc8459058644448498ead1406025c5b244598bd238bc73786eb0a823c9490691eb26320e7ca2980c715ba1162717cc6d0d5218442f49207235911665428a8308b2275a5dec68f0c8e194c346945f14c91c564048be9100e1a3447887150f1129ae9e18e2f0f1128b62228a6a9137186c9c38a2d0c762d745de82911ed91bae34288091dc624c444d86eb149e4e4c523489b8cd614ac5f4889b14c6186c53240a38aca139412880a2a41717a435445118016) (ReplayFast.packedGroup 6 0x20e44c591510dde0fd427e89449317255c43b83a5055a20e4006816313423e4427e898a934300340ea495792ae210454249579082010c00689570a56275a4abca8110ee0e9453e81631f2213f44ab498b808617344abc1fd0646429469f45cd968617344fa48778cd621dc3248647253910ce006804300ca2d94377806b09b610cc1cf84fd09d60f940b185e30646262a4a2c5230a56010c00681630bc60e940358a1514c615044888a590646493461e4917995a48c2461d2311835230653489671701221e11c8c7491030124918487596ca14ac501458194be292225ec581097921ce2be88748a5b148429643499a660d2241fc68f1d7d1e9629287a48fe7102c85047518cda33422eac681186d0e1e2a592af1a49010e021838725de0b0c30c92630d150e1e021800d070e4bbc2ea862700c11756006838700861c1c977815903d6179443f91b300c1132624c920c86b318d41ac8499093e2202021c00d070e01841c380430c5e0d1c0a582d903e249aa021c00d070e0184021838702961a7c351914d22ba15345f184c9040d018630b9090808700341c3806102961a7c351867f0bca20b4192883d1ac63f7c18381d51532010c45b45d18ba211621efc2351ed90f2e33f8fe0870f00341c383cb25de18641ef8751108219ac8a882ad118e1c5453f85d515091d462f883ca8bdf09f459843df87960e1c7b788410dde0ab41198a870cea17ba1e5c387079621048a88751055a08cc1ef47518fe62a2c53e8a85095a19dc9e982c30ea11fce8a8871487bf29fc96e8a7c87970e1c42083df0fe629fc53e8a8513ae1a441e547f3907e0e1c1198e3907ea4de43f9483f870e21041ef883f12fe29fc54289d70d22374a41fc00d0bca0e1c11983251fbd1fce3778ee28e2b08cc15645ef8dde430454443df8ea220fc56b8ac70586230441f875122ba1a8c192908c870f003433585ef22ce0e1c97786190be20f7c57f8ab315c2175634885d487bf003430c916707be191c3f94709846209ea1efc00d22ce18641ef87090bca189c5ca8ee28e1300348b392df0e110f7e59982cd07bd17c679a92ef0d020d0c80988871f550e1e00685ef0cd60e1c323867717862a7c50981d5059a3b621c3c5f10e2a27a41c38a9e8e2b2c842f8ca8d16c62e0458f82cd175917be006866b0be217bc9778f351ede1864297871511862acc4f48aed15ee135443948c399524fd43f9471585d634ec71d45ef801a17bc2f8883f172a1c5449e88c31f222a7a461cb95122e230a49ec3f51951245e7c881d504f5230e52d88b59f222e7a38ac00d12021c5483b8ee28e13003452d8709156520fe1a18bfd121a1d448a681711067009c00a80292686047a371c4d50dc51d461928ec48be300342f88751156641dc3488ee30cea2bb23a8c5f1001a1d449778f6f0c32307465487f3859a1fca3a8c00d0bde17c438a83f50ea220c627e85ea8e2b00342f289010d0a201c3988709278a296a384c2311a923b8a2f8cad71c760d0c34c83251d8a41548ae8661211a114a2f7ca8d229e0b342f78b330d223b8c3f986770c324bbc58f45ef97fa2dbc5bc86752181176e4038805073e176a2a1c23504f510c695d84310a8517360ee853f8d16203c3e2896287db179420a43158c9a1fbc3988e5a85eb0b347b04221a5964d6a049c131012506666f883ed1fb1059616682a082970d1c1928372804b0bd47e1400d84de226c34588070e6200342ba81650d0606641948709044212f416b814b274e16b434b8315135a404429f94751c823a841f085cd258a022c00980251f2e39fc85c8adb1279173621d81f30b9a50ec2f845cd8d0615d4275924f02323e5c9348d9f05c20bec2e385cd09e617bc89243e191ba20c218ac26f113644b427f414b84de226c0cc800d0aea1a0c0b283290e120f1c1db83150d66022c04483e109d2052c0d485611d05052e48b936d259e20fc377814b10651c261758c93062d1ace95784db220d14461a28cfe89070d14924426f89060ef46c2851104de08340cc800d07c21a2c44888070b561cc434087090d1620443b0880d0d7a201c398820d07c239a49188d330232100417082ed05f6367c2798b37082e4db43598f4b0e231f645c146eb876e0f1c95790710dd5120e2f4920b0a2209bc106800d0d021a2c1f0880709061cc41e383b720e21bac384c9ad0a7d1bae73489af1a6514fe9b69427246a4f144a6451189fa09bc29f8511017222448f545f19cf63eba29fc00d1eaa1a0429f80b9187514fe1db83c704de003472086811eaa41c428880b3250e1a8418f896f102615840d44511801a1a047aa8c3a88b30bac61544338a7e10cc906426f9eaa066434586eb04de11649ab853684df1bac3458f5503320034137845988b217c2137c2eb0d0209bc6994459901a1af440387df0cd614443848459077a13cc355931d24611c2640787c510121c545f48cdd18b2251453246eb9eaa00347208f6f0e1226b49b68a2909fa1baa384c68105d64bbc18f87110565144622c851103fa131c3558a3326da12ac6a045f1a78619ac345936d0be2201a22cc68d145a4db2137c26f12de11622f8ca6b149111661948f3287bf1a443f942698c0e144c352419984d2226c0cc800d07be09a40cc83bd08b20d1c0068b15041a1a049778f3518de47941bb9063187618642a680b90582)) (q (ReplayFast.packedGroup 6 0x4584561822525c232ac01643f389220fcc23881a109d510861a388230d16201c3ef86a10d3e186424f91591462136c0ca842111aa147a214c00f068e49aa213c46d2435108675c84f287e7031c2138e0911661a8a1d3c49b093a1a8a1c8c0ed21f10306315861324ae181c0608428870b07d41a38d231d06413a1b4c58900d50ba6345907f100e13cc3e785dd0b2604641cf9231072108b60b489810246417c91841cf839e35420bfc5990bb205da035c2410085003e420822d0cee003c34288110ec20fcc032817f00d60ba41b485251cba2d021b4c6770d0a20443b088050f3a203435e88070bda110433687890d1e19445a088a711464e6c9dd906f1be60d3c1a8848101ba077c1c2879b0f761fa425b853b0c4a43c45b542e9901a1af440387cf0c2635342178f5f01260e7c9bd88710a522e0a049c42f0c26432c471944f0942039c31c861920e63b6c3058549238101ae1168677001e1a144088761101a1af41f9806513ea01ac4fe89fb09aa4eec30c86a30a5e024a035c6131a9a10bc7af89dd20de409c035417f801e08b403283f305d219dc34288070e860da47b28ee30a4a2cbc5a0834b02fe0cc21b4c6770d0a201c3a18d4d06d214a45988da116850da6718887685d308b433b800f13ea27cc1a5939a845b2104007806507e62c4c167822d05d22c6c3478444845b27c46a6822d163a1a4c0ef85db06d108b66a6937904590ba64f88525163509963138fbc836f432c47184c122bd003e420800f036e1a342f683f304ca24349bc90e3073e0ba49088ee285d32e4426d8ef502da48c427f877b009611c426090d684cb4de40db800f04ca0ba21d0c8d723dd0ba63468ee30d0a438c9088807073e136c3ef84eb23de105c42442658d1a099449685ee84cb09f44f9422d93e224b458e400f90824de40db85ed21c60e7c00782f317fa24344a79059125d003e0db93790d0a201c3ef9205101a1af42c485ed07e613f40b190e3074215ac8408041073e153c34684410cda3b8c17483a70a4a09945978b6b1146129c13e8ec3045a47bc26c800e84cb136c2a092310a663a0c13243a78fbe15ac33689f313f609f476184d50be647bc243842085d327c4588852504fa2c6c8f78541191906de42081b707e613cc309920707e64de434288070f9e0ba4908875a85d3136c2178eb3108a0e7c0138dc50b1906de42084f307e6184c90388230d16201c6a68583036e189c33f8f5f1a3e3c6c20090ac836f3d949bc8ee30f9e19b44328525165e2c6c45188a716d62dec174806b0ad2414c3fe822d09b213f42b4858902c60f8c2f1856d07a23bfc1d390410c421abc1b5836d205e3f1482681b70da521967b2866d13e627c44fe8a0313f60ba48c1477b9d6213fa3adc66d0f12285c11c8f648e2b26d42948521141d1bf630c827524ad1aae30992068c9700a40b843f387e60f84113835687e70fcc8a883e1044e0ab21f9c3e1044e192c1f982ac8c970f84113905310ea0ab229fd1511dc50fce1fa86ee87c300341f983e10a7e1a04526864b1962010c62381df22ce327c9d28b888c970f84006864b19521d6c29f464b801a0f841f98b6312ce293229fc00d07c20fcc5268b63054e2f0a1f9c00d00860f841f991670c961aac33a8685101a1af437e853f001a0f841f9916711811bf647a8a688d5700341f0804307e6459c3258a570bb6331c0ef913515d9192e5178c4f18ba19d445b86850d1e201c4078c550efa1f1449484db10ca1bf21f9c3f307c20034325875b1951192e00683e10d560fcc32587150cea1a1434088dc8eb71a044f5471592ce2dba325ca570cea3b8c3478f6f14c10fce1f98715023a192a38ac3f30a5600341f086ab1f1e2c7c00683e11f221a142ed868f101a1c545bc43f3801a0f843558f8f1402295c3ad8ca9127a29c4342864b101a04643bd84fd2462058c1cf83f28eb70f840068a131f1e0f840068f910d0a176c347880d14c21c5635e8db68d571aac021800d07c2313c33a8b0b0d0227ac8608c548d57003402183e1145e2d141538baa8c970f84006821120c2388229fc1df0a7d10ce72091b325dd0f86420804307c210cc59e89f922a22d840ef8df30bb719ac3ac875b242a1e22219c3e10866176c42084f30d1a192a2edc3e10866010c2ed884112ad192e34089eb16ba1bbc45b45db90822cf22e6c233053d0f862e6852308661a0402183e1108245421f0c9eb18960f8434245cd90821d94021800d086621dc1d28163055a176c34082eb09fa192c2e686ab0e2a1a3c7718233135d1c565bb82cf13411aae59f8b41230a2d0a2e6c64b073e34cc91885cd0afa04648528f2f1a1637dc14b81928c9719ac4fa89ff059e12b46cb93d28bb710cc38a8a2d0d02192c2918a290bb6297c355868b25b6201c08c87cf122d176e7b78c4b0e261a14871856b0bb5192e51687150cd620e4710887702320e7c91889ad1dc6192c33a8af1155a278c6828ae8945b1c542198b3726da45447b786ee9453287c4f588e6942b15f488349eb9e4a3bec699471590821c5421989578d02255a4eeca031dae2e0a4d7c675150d26860ef84ad22c9255e56b88dd1e5e1a1238ac0430e2a20e44fa8b270a561a4477189458cea2cfa38ac043154e1a444ee936c8867255c38a8839128a454437783f508651c5638a89569317140484b494592ae) (q (ReplayFast.packedGroup 6 0x74c86745438362182c2c981192462250c6178b8f09fe2c341de854319f1182e08c8a310363138c08c834703ea06ac4b7860b036233a491887f309fa17a413c41b189c60d1c0fa81ab029e335c26a89590a16148c0d88cbc8c17250c6178b8f05ca29ac3d44585952e09ea271c943185e2e3c17284e321f629e43488e2489c7250c6178b8f158a33e454c8a79202e161413a88151bba053c0a88ce9085e15cc28e865f0cce138a2c2ca990c26250c56e8ce90b0a3adc6d8842f23b2199432e8f2d0c152b764a18c2f14f2149413d4ad5878229e46c28daf044e33a4890815109aa1cbc6ee90e1159f09d48d3850e958b250c54c8b0d14f230bc4e78b8f04622b1413a92891bba053c0a88ce91b5e10bc2b983b50a3a197c271c4e31f992b165868b8f278a1cbc8708577233e36c420b8ce90a4a0544929850e954708c49ca4a99928630bc67e8b8f142e2c3254bc231161929ae86c8e5b16190296456814f014906c65c78b15058607d41a381b10122208c67e81ad185e09f44e688ac835b346478e8cf8814b2c540fa8347035604640d680e5012239ec16180a5231233e411c8add05fd29a63378e8e94cb2b9c1188b6888930e042248e81286602620bace6b02e9297e1678b428abb0774294855c94b7005c8dd4a499472083213bc2410d56010a102c20504ed28e641489438d02250a519ced1047d28b611c8a26945345346fa4a27840a2c224c1c66b130526ae1a39188878b0f146c2939893071a5484d8ee2911b089c16d40cf969e033c61a888d17621a04514898312862ffa4c1cacf111a2ec497786190e9f4f143a7873492870d0c517493f823a077486d488d945231f435d8ace8ff3089c8c4800c8d770b34126888d14ed188e1658a0488a3076c4c140cf819e31fc5148c7d059e424c64040cf959e114413a80cf0cde002c803871127761fbc3fc87250e621d8453b9121144e2ec45ff848314711146067900720ca1cb43fc93ba819f28b463d8a2918fa250c49f800b0c32007c13a86230c42320416786730d0a3b8c35d93d3100e203440887250d7a1d8414e87d91be6033c22889aa945f0bac8fb8458945b16240b145399d7214e2514cd070c322d3c5678c81062b45b418a93cc942f0b3450247c7846a4e5439390d90f8e396c32b888e940b08c4997917f2789280e16782cd158927ee7508e411a5d228e1928ad92396228a4f8cc451bd5262650c9085178d121e243898904622d12328c651041d27ae106828a93c7089403249dd8d1e41f24dacce917ba093457e49af841a50223fec43d0ff91bf638886fd20f9268669c8e891a21260630a8dcc92af053c29392e2927b19bc77341a388f633840d1492f83a20aca2e3c5c724e1245e5e8822704f523d65e8800c88f711ec22187fe89370e5c642849a91af0b341678abe91ab189c56a48c1a1ce2aea459ceef1bce05047a248a787160f8a451cea51aee0fbc754431b9c220494838831a91034684938869c833306647eb48758d020ad479a426f84de21c61e0846690cb0f6413744b58cbe12d2244cff709123ff2111c66f0445126e24d85648c4b18941ba4111822219a21cad1a10db60f8c1ca851886a71b6c1a990ff08dd21163478531266d1ff630a85771b0a10bc4bd47e98d0a203435e873e8f7710bc422479ba2160de23c2c04d22ed1d9e26d87668ef70f0416d4767a262328a3adc819140a233a3a7c6bd27991c4694993cc8dbb165c44846a584261e12328c57d102a38b2094c247025244321dac3b5078a41c2315c5e51fa9037e33680de8c4b458c1b945ef8c4e347a18cc2331ac90c5e18b92810632030c09b45df847213ca1c5ce110715177601382ed21d1176e7088daa8a9b31bc2a68f348bb3152c79a45bd8246417c2754599824622022c9ccf50a4e32f21dfc123077d162e11c85bc896b199c18b439da462048c09084b50739054e25581528b07128480c449d94be12722c0c5830b0219b43e587d30b06491c11c858b16d23a545ad45838cda4cac70f8b8e8b0332641d28cbc8adb10bc86588e31c7e005c6c544d982f644ea253c2ed004e1a0410e8ed4893b16042968ca6890f16248b4446da5861b74076847687671a048e6412b813e3702060c0c1044a003c2c48241064e0b5c03284fd02c617ac7ef902507661d3c719826d131204ac1af90348767184c914807b16462ca485683b321fe35fc6c84161885a00b2060c22500ca003c06092af02cd0306112858904820c8c06085eb090d030611280650c26003c1dc944f088a16242368345093a17942be80c11ebe189c439867f0186058421682850d4a38246cd81ac893b08942c482410646121e6b18fdf26da231c290848688db0894345806515ae11b2243c2d704724fa47668a8882cf184c26d843d085e3c042b9921f02ce12d4730869b0ecd11b64088761101a1af440382250eb6210423690530e222d1a236c8110ec2201c3a1846d0a422c6c59790b3168111b64088761100e1d0c5a18b1d21662cc2222c4c121f110a62ef84010bad10862a4945a8723178c56f4079872201e21f9c12328390da68a68378844b0da400783472122208c6b0822503ea17f41c28c7305d3151c10342258852003c1b484210cfe0da40078d6100fe10a4210865f1e0219743308347104607c40f58ba109d604840ca81a105d2089c1f9814b2836) (ReplayFast.packedGroup 6 0x10166ff805901020b2c7fd847f0792032c22384b70f261bdc7f9400781020b2c7fd8ffd08fe02cc2858763037e01640038dff01d63fac2028ff9088e108c14b82930bda3f248fe8fe8880b01646ff90ad080a3ffa285c3c905963fec06580b509c71e4c25b844f0a150f267ff83c907d2171c1e480b52002138c285d1e31fe9138e1658ffb07e237fc07586371fd50f261f482cb1ff62ed47fb83eb28a63fd21c4c38d00de0f247f485a305223f2219fc297218a3f2219dcb8d1fd10bf67678145228a3bf2141c0b11bfe0a0c7d242cb81da37fc0788fa5055f02c4141c14504e73b3c4098efc845b13a477e41359f4a37fc7678145026a3bf210fc8cd275d0296118880710221cc4052420ba65e3a1c39341ad859a08cc643418d887a0832052c2ff05961d8438f8273028a44d202bc7590fde1f6201ec06518d62fc41a58c308023004453c80a518d200f4294852519ea33a466b8f6f171e1d345f7403d961a004453c80a518d20b2c73c8b8f0cde1d643988e5b0ca61e22008c011185e00f4106805719d20d141164057807a33d410f8cbd095a0044617820d031a029463482cf00ae33e4336868f2471015e0088c2f007a0834052803d19ea0044617834518d218442bb82cf031a015c8cf801f082e18640d68cbd095a18f43f787310efa1f8c1cf85ad0672089c7d38b8e835b004468c8c2e831b00f467a8011185e164c290843d19d1015e13a8b8f0cde02946348011185e00f467a834500ae32f42568a910f961a3c4544057971e19bc0528c69002230bc1678577087a2f44674822713b900f65c782fd19d21a3c3378011185e0d1466b84d5031a00f47788f35029e14bc671403d855e0bf4674818d19ae135434780a518d219bc0088c2f068a05e44e48853139e2fbc33d835105c6015c19d83391996053c0d68283216200f408c852f1c5244aa0d6c011185e33f40d68e571979015e15780a518d22fbc1a8867b05fa33a466b84d5002205e44e488530cc21a84297818d007b0b8c347866f00ae1a5440b90b112820e2439c90e105f2142c105803d0d610bf6008917b185d0abe0528c690cde063417e8ce924ce0044617868d055e33f217ec18d0d1e19bc052926718d106360088c2f043e063465e421f802230bc1a28823035906c619484b4831b148c8bd8ce880232e3c0528c69002233e480b91210e6a1af4167915322e62fba008c0110b0a2e3a008cb8f014a31a4167818d197a164c2918ce90a82136c28d814f00220294634834b1ede2fba0c6c0a5065618540f080a518d20b3c1e08b8f139e22445e8822722421cd439486bd054241bc04884a11b1904a626d87ba814b087c53c80a517de04a465e8097171e059458641298252087c53c8cf5014a2fbc0c68cf903621a443468c2f0d5633f20d8cb8f0cda14a43d990d925910636094821f14f233d429480a517de18545c792070cde1ea46174129825233f42718cf9014a2fbc5c78cd7031a33a40d88bfd185d063633e84d5113d04a60528bef171e087c09487e119d104a610f8a79171e02945f7818d197a025c87d8129147e30ba0c6c129185e138c67c9017014a2fbc5c782e3043e29e417e8ce902a20cfc929818c867f047453c42fd971e087c05287e117dd063629282fd0e5e1cdc87087010a1e06440c684170122310a094c3430252208c65e4129971e087c53c811d043e29e45c780a517de0b8c2718cf9202e025c295844106860bf439a87370e521c044aa819104ea053c19f866705e202a409484fd110e1602271c7a5240e1434674821f14f214940528bef171e30bc0a884e325b232f2271c50d19d2087c53c84e319fa335c2928ad5171d138e2868ce9014a2fbc5c7821f14f2150c61781511142138c3a2416594ee08c439a872902c91e962868ce919ae13540528bef171e0b8c10f8a790d2e184430a8cfd197a107404b894f141630bc3f9890d03a6053c3d247f3921a05c441983768a1b087c0528bef171e14343f0ca7909b635342998cbd21f6053c96c450d971e087c53c80a517de33f43f08c2f04fa143455a8dc92592105c39a87dd0bea1864a32450d843e29e465e809721f602945f78b8f0a8222fc28647e199fa150e3468b8f0cde087c0528bef0686462487d8542843f02947dd821e874319bc3d9421f971e19bc10f8cbd014a2fbc1d087e1185e1fcc67c8fdb068e43645f488a9845a33a23f9c90f07411f865c7866f043e164c0528bef0f531a442a1c7b309c7436453b8b0c87432e3c337821f197a164c67a8347014a2fbc67e820d0d1a30bc13e92e3029e4eb408c81ab03a625b210fc21f074202945f78b8f0cde26ac67c90171fb609ec39c8c2f0d2a10f43478ce88743087c67e8b8f0cde02945f7868d0f6643644d58fdb19f1087e67a89cf0a4233a40b38cf50a4233a40528bef19fa083461781b1135633e20d8c27d171e0b8c26d856b202e47843a287e107422282052c1b1128630bc2718b8f0e821cd43e990d90cde1a440528b0d043e164c3d9421f868e26ac4118cf91c3a33f2052cb8f0362029467c821f19fa15ac7328b0c843f06c40528cf909c6250c6178b8f0e821cd43e9834710462c3465e88a909fa3262052c4e3121e2e3c67e84e3128630bc3a0821f014906c62718347128630bc3488119171e19bc0d88cf50a8633a466b860b8a621484400884f0f5a)))) (q (q (ReplayFast.packedGroup 6 0x3846ff803902f2051409a8efd00960c6a01cc001027a3a62000c1091ffa02ac7d282cb1ff6154423f83c90196020406d84b70f2a1e4c3cc86cf0e1601240f48099000200e401781bf1f9237fc86382c71fd5012607f8efd01563e9402d80b102f205f402440db85963fec22780db1fe903fe1658ffb02123ff40558fa50aa211fc1e480cb006e060c1168ff501b644cc04c40db80b60b2c7fd80b50882111c9798ff8815702ac77e80e91bfe001c0a0810f1eb102ae00380ab01b6085c11f40db816202cc05a905b1d3203bc15540ab81de3fac05880b3016a416c74c80510549016e0848501122202ac0bc80070162044c0b782eb00b63a6407080e30269016e1398007015605e408980b102de0cdc02d40ab85963fec0848ffd08fe001c1e480cb027a3a640d48fa501d203bc6ff8feb038a043c7ac80ab01fe036c7cc40ab80b2020437886f30d9202ac16283ce821f043c8e341c582123ff40e28ff2835306a47f9422d889e44cc4c841a982123ff41658ffb03a6001c05881a903d20d7c7f580eb04073b3c0878136835304247fe81b905963fec2a8847f040504f61658ffb02123ff423f80cb01c203940718dff1fd63e9402c813d1fe60d7c15481e90a861c1209ec0e301c23b3a084c13d035204247d280070162038474c822d02fa060c7cc8efd131a01143bb422d81d63fac0d4800702123e94332866101623fcc1bc835f14560acc15a8f59026228220d4c1a91fea04247d283c905963fec1168f99027a03ac0708feb1d321b9401d844f21f23fcc1bc835f0552247c619938108fa100c7fb422d827a03ac0708feb01b63a620d4c10904da37fc07580e11fd63a64116828301b606a2141c40b1f2d08b60848fa504da37fc0708e99045a102c07583c91fd63e947f9837922b508b60c1822c84db01a409ec283021302c405980b520b63a640748dff015a41ac7f580070cca198433382b31eb205042b08efd217a042414b82931f923fa410b875721860a1c72789ae81b7001c33286610cce02cc14990571fd101ce6ff8141045901267338f98800f01cc74c800701d63fac19f8ffe800f01cc74c80491fee001c1e480b5016602b46ff80db1f4a41ac09e8fff05560bf41368ff485fb089c05680b501663e948358feb05963fec01783c906fe0bf436887730ed232ec6c383ab0c6e19e42df9245248d0bf605680b5016641ac7f58561005e032c04c829302f23fa40fe82af9d8a4322155cfeb054b0a5c7e4426d8812168c0b1413d800e02b405a80b301b63e948358feb088201cc74c82cb1ff6001c2238ff90a2618dc80092ad1add036e0e9806e80e7001c07080e300df3e9417e8dfe8093001c05a8fff0802172c8d04007816a001c0248ff71ffe10042e383e514a2170a024cffd00923fe405880b3016a0b2c7fd85511f4a416c74c80ef1fd60a5c1498fc91fd22e3409e404985963fec2a88fa501de3fac05880b3016a416c74c80e91bfe11fc1c182cb1ff6111c1e480b3052e0a4c7e48fe923fa17b421187810d920b341e7400785963fec7fe847f0792001c7fb80731d3201247d280e901de37fc7f5802f00de3fe42238405058a345a037c0e91bfe00bc0778feb01b60b2c7fd847f079201bc68b826705260cea037c0ef1fd60b2c7fd806f00b70a4c7f4404981b6020402f82cb1ff611fc1e480cb00b606fc3c9826d096e37fc2208447089e03ac7fc8ff51fd601247ff840d0711016e1368dff01d6016a037c441089e01bc1c68ff484db01a40e982ae848713a47fa40dba002036c139419f8a024bca06dc2cb0c6e3fea039c0071fee3ff41658ffb01ca3fac03980db027b18dc80040db9ff20e0c0718fa501ca3fac0708dff00be0b2c7fd8ffd0792186409e80db1fe904f623f803508f6110c68b87970f2a35cc13687690efe0a941d587cd1e2d036e7fc80e31f4a06e40728feb01c237fc1658ffb079202d405980db1fd20a9440185b10c6a3ffc8cf840902c5036e0278ff901c63e940728feb01c20b2c7fd80b301b604f48fe82430b461a9a09ecdff04ce363c7e440db810e017c1658ffb08fe1b1406d8ff280e7038c7d281b901ca3fac02f82cb1ff611fc1e480cb00e612dc31b84411ffe40041558fe91f3e067c3b9813c855701bc1e685c51f85067e0728feb06fe3fd40278409071104f61e482cb1ff603947f58637200211fc06584b708824ab40718fa5037203846ff80b501620f543fa84f10b623d641e68fe9092a1edc29d8501073210dc33480290d0204f2039c0e301c2017c1658ffb08fe032c3c9807301ca016e1558fea800f3ff4003819f1ff2016c139cfeb01de03ac141419f85963fec23f80b1033e1e5436782ab1fd6039407780eb1d323e9422387fb04e50aae1548ff283874bf41e7419f87920b2c7fd80cb096e111c2218e991fea03947f582ab0a15001e1658ffb1ffa001c74c80e101ca038c6ff8feb038618dc02d90011ffe3fe40cf847b1fe9070e6ff805905963fec23f80cb0f2601ce40f850d1d9d016e1658ffb0c6e400468e8ffe800f0b2c7fd8ffd08fe0f2406580b50102001c7ac805b03861b5c271400785963fec7fe847f019602d405980ad000e3e940748bdb1bfe3fac02c80730a87207c286c96f1f31142e800819f1ffd01ce01783c905963fec06586c50f2601cc25b863725fa113c800819f1fe9) (ReplayFast.packedGroup 6 0x8343089206817b20ac1e08921112102b634e817f0cbe10c2055cf570019027e3fe8dae8133130c87c408d8cea1b0c7ad80758942105c86640738096041c0cd812480df0934000406993562ad45e8805102ad019e331859d09d5017e2d98e3480b719bc39940558cde08c43888d6b20f9012645e873d2385010692387d50e720be43298ebc80670b5c1208055008200cc420804900b30b3c1668a808067121c167803300820154420805a806701641f48055008219d49e98ee109020b5c19490250bca104c20484010b62385c80e901f00660dfc1eb87790d9608cc433405985ae17ac02c405b84662a1a020ca0305ae01042f2805986524092020ca0300b20b5c2d88329204a17ac2048401081e0fa480e901f204601041bf8d87075a1dc202cca0304820b5c024405585ae090480a820500930ca47e9403b9606318467b8c290c462e1a018c031212100e685582d88063136c01890d3013a108401c80f308e2145c3098e83007500e6383803180621084815944d0c260324a3a80391356179402492ef02964584192813b060e07547ef404985822b0c3868599214500ee3518f351586052a01cc42120565134064947500723a447904039935600e43098501007603049778f6f1e6a0e1c30c852f02b21a2c8a381d3100e203440785df118e1f3c3ef86bd0f8a18e47ca8d810ab6267a01dcb0715662efc58240398c2626ac5878b09152635846018ab8806326ac120402fa20e4baa003c9f904f62872002c49f019100060028ffb0076001c7d28001000a3fec2b1802f200607ea017c0071f4a00147fd856300623a640248dff005e0334000817900aa133c26380c708f2123c246849308823fdc7fc809907061b343b184230bda27ac0aa4031800a3fec0038fa5006200e404f8059215237fa02cc0051ff600e422f8ff908d611040038fa50062065c7cc81a11dfa03e40bc81411eb23c3c033806906de3ff47f98feb090a141c15480d70d5900e601c80051ff6131c02ac0051ff600ee2078ffe8073001c7d280050ac63fea018c0051ff6001c7d280010062158c0fd4031a2ea37fc0038fa5039200ec7ac4005806200140038fa500aa00e435c80591bfd00e6002917500723fdc0038fa503923d640e58ffd09e212845da84fd019d016688091771dfa00540a081371eb101560029175000e3e94000803103f607247ac80051bfe00ee0a0803a806300e47fb847d00be001425080071f4a00040bc81a1032e3bf47cc80f900aa37fc5da814100623d640e480590402019c02d813b096a13aa034c8751079019e0de8ff280b737fc06c808300b60dbc7f98feb0f060aa47f480bd2646099c2d190ee80b700043874059800a001c7d281a500021a6402c870f1fe9016600280071f4a065c7cc80551bfe15847fe854f00b23fe428381a280b3001c7d28005034a1a6402a8dff01b2068477e81971f3203e40bc80391fee11f402f87871fd21e0c7f94055a2ea001201cc00522ea00140038fa5007200ee8808efc807337fc01c8ff5000e3e940a08f590392043c8e38029007610047ff403b827612d41f883e3249e058a01cc005000e3e948808efd02823d640e4810f07f604ec25a90ff0b863ffa002c03b000a3d6401c80731fe900ee01c8ff500021dd2002c03b1d32001c7d280010392450409d813712de3bf401080f51f32060402c84ff0ac23ff40028ff900aa472202cc0391fea10247ff405585761264390403b9d323fac1528e9900723fd47f58055052644f47f44039800200e41f483f100fa37fa01cce99089e0e7c25080071f4a012401d80390172016c84f4039800e3e947f980391bfe016406980810002019c0bc89910d9a1d8c16c914d05460adc15d86d70dee3fa480081c1037a3ff44cb8f591f323fe408690332499019e0038fa51fe600e46ff8059089e034c040800100d21e543c9877f05b20a8c15b82bb0dae1bdc7f49001038206f47fe89971eb23e640338ff880d31ffc2a78b8480b73fcc045808d011e23fc7cc8fe908e20cb447e403b9d323fac02d876900923fac74c803b00b7113c3c082970c6e0a4c7e490011fd208545c682bf05123fe42f689d080773fac6ff844f00761b240e183a91fee100431b85c7200101267ff8001260d00e6240847f20021f047fe40078002001c6ff80391eb204fc40d8efc807325bc0038dff000200e48d791971fea3e6477e817b22863ff402483e90822100c7fd848901ba154411691751d310126000807c8073001c6ff800100e9001e003806903a6051477e8ecf020a3a2c09c400780d2074c0378ffd028a3bf476780d50cce198433280391d3200bc02d830105d60bb42748ff5015602b47fb84891d5e14347fe81b901aa05f47f98ffd00b201241438fe918be001a056c105026e25bc05b8f9902fa11247fc83930db642b43ab84291f92094c14a8fe8815713a47fa802f00d20fa410c83f1215a3fec8ca896f1ff238447cc81790891016e03481d3028a3bf48948ece8093090c7f9808100b200048d1877322260aa416c8fea807301a40e9806f028a3bf476780d500b2080c89481cd1f32020c7f980c3009602247fe81b9020a0c0417582ed20e204941be81791d4613a41438fe918be0cb40038c110a0e3fe41c98ff70912086435a4007865a020c8b8815a800302b405880070cc202ac7d280011d32)) (q (ReplayFast.packedGroup 6 0x89c44d80ab11ea010c612826f184e165439f40f19082308a076cab11662304c344880710121f3c39280ed0232038c611888f046a4c12071c4ff12120ef444888c311ea089c07140ed89fe304c34488070e622ac459889091bd2308c1de88911b2a23d2061c0c31561038e3358be9181618541e082cd0b0611a206bcc2310822cc2061c0c3184a2e742ba886f11e9030e61480d7044a030c61140d798522e7412685b1064201947b68001046a3e8c61140c398522e742d88d9d10de3d52056c3f5015902fe89680ad9ede02b472f80bf0a82030c27e80b1241a095c91840c380ee0c8c0568e5f018602fc74680d7019203b479e8d9281af519405f80ad1cbe1504901862f0cbe146422d84ea8187150424684931ab502fe26d94650186150428c85f9017e01dc254810b024a1e4401940c38a821a8c0568e5f0186150425d92030cbe146422e845b0cba12fc1ca83b3017e3c1c085807723b6065c1608125026a1e4406b40c3817e02b49018e5f0a82197c6e58518817f02b472f92030cbe14cc0ce88930d3202fc27e9465015a397c2a0865f0a3212340da8358817f01dc3088032815b02b405f81950a66197c90140bf8a82480c32f85190db619740568f6f103a01dc2b1832309d213f409a8adb193a23d40678bbb16b629143a68c40815b3dbc0568077006502b603b8541015a03bc05ad16b0d4502b62a0920d0a821a8c0e98e8d093202b40f98635086a0f9c05a80f101d2038c6a6861900ee0c8c05f800d01ee01dc27e85e926462c8c46040bf9a9a01dc19184fd04c6469445140b58a8236a49048532815b126405992030cbe14cc31780c310ae01dc98a918880ef3a342a08bfd1e6a02b405a81f503de03540fb8f3d1ab2032435086a30c5e197c29991d3017e0054014843909fa07d403b84eb156a49e42f1836d1ed102d62a086a30a8202d40838378832f353431a40b59aea397a056c54117fa031c05a80c5032e397c24684bb092602b46ac4197818a15045fe81f51ab2126435140d189fa08340cb84fd041a41b4068823104722ae4172819909fa0ef45258cf11dca255a0ccc4fd2462046485885271605034626d906d09fa0fa406882ff023248c41de9121185230b4293859081a341b433787350e5e1ce439487dd22321e7434a8527199a26dc6148cf705ca09f4456932f065e0a7c0a780d1055206f42258911023617dc2fa852f06fa4a142b7848a832f13f40cb8c0f142e2b9a0cbccf7197e149c0cb820d14f604740ee896a832f12b4293866f20da30c43ad82e5073e13bc85841938a92132203ac4fd00ea337c5bf819303ba07945338c5b068e065c94c89ab0331065e03a84fd19be064c0ee8a6703ca316c0e98b7f09fa508c13d81c31841064e03a8b7f09fa337c0c98caf12c625b43df865326921cc417c822704721c5c672419380ea2dfc66284fd0326065c39887591be6316c4d5834703333c8467288231842300c675419796fe4ec41dc89a509fa448417c8fcf05fe30841708bdd02320d141068dad1996120c5248dab088a08041f989d883272dfc66f924114ce04744828bdd0d02064c32993491c160bec51c87310aae316a0c9c959109d060611a8afc82df1cc43ac913515f901d603a868f09fa065c0b7818118c237cc3ac819b0f1106063478521109e1e2429887591be631420b7c4fd00ea065c347816f24821e243d987bf21b2064c08e92c9049e06042f88be503462f4a0b7c4fd00ea065c34781b702de066494c416f89fa0d743d990d902de2f940d28f3518de429c0d441b786ba13f403a81970d1e14840db81eb0a9a068c5e987b312da43646528fdb1356334a0d1c5211e75065e347819680eb1a3c27e8075170e2dd40ee81e50a62281c5a5834703462da479089ab10462ce45c584f3035a2a4a0d1d337170d01d60d181e50a4207740e9868f09fa06dc57284d50a62211452980751ee106de27e81b7068a06e40df81c3949243420dfc5210d1e31443d9908b0c1506e627e820d044e1c5c10241b78a421a3c3d990d9035206dc1138325145a0ef40dc92ab019a22442d584131b2604643a093ad174506e634b83470b5a24ec44841b78a421a3c3d990d91f9e06dc1a38bae836f148434787b321b23f3c5e98ba316aa182a0d4c4fd03522fec9e28aca835315348a6815883471a3c27e819b0f6643640d1816f17ca069461493c51605069634083451492257a0d1cd7b14de0474964874117ca17c4614419b89fa4a6492081999e4213f494c83b9248226e4614819924b602f444889ab0c2a103c5e8901518c248a41948227047e085c10991531d162f920ccc4fd18520b9466684d50d1e08e43a880110cfe066467b861304ca10042f74199847209f42b591211bba1cd42829226832f2e1c79b8b74832729bc1868a5c830330641868c2882fb2f140c9416f85c613f472d8b0282bf33cc9de415b8fba28f20aac4fd077206dc51840758d1e250403a8818827b1a3c9b64113877a044a09ac4db0a3648c48988ef682271784782410f91c6136c91880730ae5043651c82248213197c33384df062d041e79a832481ff505c2d440f98af216b207ad0fd227a1b9a070c01115e60f4456c40db83aa29f411c8a9e81b308147ef40d780ca0c84102826703322b6206ac1f703de51d475080c881a744a49ea84ea819b44a49ea815e8197) (q (ReplayFast.packedGroup 6 0x6fa080c23b0202374217ec78b11910b7626a898e847726dc11d89a3010e0b74834898e85bb08ec4db89a30a420a6c46487af0e961e2c903891a855b29dc444423b810602044db88c90476246c3c587470e921ca43c68701055a21742948191023248c4169c39f010e0204042895513860cd41e08974855b232411d891b0f161d1c3948081010a0ab44aa89c2855b0d1c4d5869912ea149c14d423b8686145411d885d02d24454276833d0d3e180c486423b8a5208ea127c5c91f6508ee14d86988393089409ec589006504360e4923081272104169868b100e203440887cf0fbe1af43b08093027a1f6416985210a4e043444c8f4b168206340b38b2709e6093c13e8f9504760c7451b413d85a604349b6868f027a08ce8ab8b40827b0b4c9b6868d09e621dc1cf868b100e3d8c049880d0d7a04342c4813d046622645938b3d1c9e13b45ac816309b648c41df81211c86251a119d15705a504f621e90cb28fa2c9a049c2d30d1620443b0880f0f8a203435e810d046627d409e87d910ee4db4156839f0d1a089c279809307c104f6908813d13f90436345822510824bbc30c8807101a1f3c3ef86bd279a18ec16e8829021a414c547410d844e0894977861905a6210440387cf0fbe203435e863b05ba18bc08685890c7212c40b182c31c8a3cd411982fd1ec6148418689fd02aa0f82186c34702b21c1c411871d00090bf659591b513e50b762799431049d0b4e42081488467210416e823305a621dc1cf82fc81273fc433180930ad90bf611382d302f20f840a482fd15121a3c45b8a8685fb136c9b6868b0d1a203c27987c51fe10b7642082ad05a714a40a442cb84823be2163cf091ece050470b40cb819607d4a2a42c59d8a2e8a134c2690291014e02991d518f210bc42442b7a13a22ca007c32703fa3ed46bd800f1e29047e08f864b067905860478160856b18247a8860c85570be40a44187830e1a7a152c3251d350a8e0f58158800b072c00242958d1e187a110c2211fb5017602e885a8527477c9e64287859a31c2141c4d50f790a06416837284e70e2c85c426d930613ca134c7410185095e2ed80a0808b011420a42539e8237840a08eea84a34484061424fa57213ca0d3c1a722bd090e0d39188847b1364186422f8cee47c2116d0d91f5103ee2b480fb046a4b320a9c3a502a5087e2bb88f484334364404895105f1080e113811907b20032100c577105507261a28169031a4f02081c1c9020507ee231821e83f319d47ad41e98a5624620eac8730c1d0736563867a839318a46cc41179c86045a0e2c3e91361070e32f8268837f0dac7a441bd8d2e114a0dcc65d04a106de51c8d4a836b28e46ae41ad8c2a00ca0d4d01314722c549a18281108d03b630892e6815b0d148c4816280ef01dc56c80ad044e00340b140ad95062b64005898300ee2b34293852315a202b4569407781da2b640b1807715a606a44d589de8353002c29488b7019d01de0768a8302c618549038aa9135601dc4ef8ad10a4a09ec1e0888c81db2b6455d832901da0b5c81285e90cfe237434480ce834b322462041a3868a0ce20cdc66f0f6608c470c4199a3e62f920c4cfef018505265c380c181822e0c0a48199031227fc0608b830ce619ac342880710121c940cd81a316c2003404b822726e60a820d1c3c1013d066e5bb92110d1e1eca0ccc0c1170619cc2798199168644e434241998332185427980c11706225413e920701850666279868d031203045c186730a7d06260608b83029203045c18673031215dc30888f52122089c5a181978d0a201c40687250d7a06568328d6b277506260608b8309e608345df80c28293065c5c040c183122e040a48225168603045b089e30bda2c7433b85b1115622bc52f939b27a63b841a78351094a12bca3b414983122e0454580330332052427981ad0185062656b867f0aea13cc7378195041a030c13e81a311ea089c0cd8b4320ca1c9c4048188834709f43358ee30c9213120cac67f032a15d4908876711e9066e4d5876724690656279868d032906260c48684833306644148b8283332e045c38197918e414a0cacee3031319d45b6418785d618048eb8ef0830b15dc3088019078e3b746c290c912f6031c21b41838cde20020a6c14d04720b3c150866f030a0bfc0c181892821061639c87310d2a1d640c38df2829b08e433787270e5a1ca486c875d05fe0be46f98653030a1a520a4c3430cfe1a7c31382eb025f48ac22c40f7a23a14d2078d303246103b61678aba81af0b341188f8d1cb5030e55880c301da308a061cc2901ae030c59840ed9852035c5ce83df1661038e732864f1d8d035e6148b3101da2fe407180d701ee304c33a8685100e1cc417f822701e2042e5e883290af503de0718b3101ee308c987800c81ef038c5988e85047a08bc605883901ae3884473942709b6048409184ff07d2240c4838909182619d434492d5100e203440788110cae0b8417387cf0d7a1afc3b0858d03f20b4c1d1844d184a1abc16e86390c8205240a68621025e1b4a06bcb311c42304c33a868525aa201c32b87cf0e620bfc11380d7284e003491889c71845035e1ec80d681c703dc08c80d7182619d434288070e4a20240718ab081ef2cc408e8a2081db2cc40768a21023a035c27f83bd1662304c33a8685100e203439886bd05fe) (ReplayFast.packedGroup 6 0x2ac1848e5516e50c3657e830d25de186418c874f18410c6616f8a490be10c3657e82cd01b6004456b8ceb140a0f2c610424b861a2bf467282cd0f8e09d475c871927ae092c18c8bdd136a500c6758627196e083a18cc7c704ea404c61082e5142e4cfc675882900210c36186831906ad0c3657b8231062a3db430c92ef17ad08ce5a8830d16fe08cc27e8148861b2dfc6f6833509fa1a2c403809316f218544d5920724220c3219acb7f15122d7c27e93cb02910c367478b2e83cb07948b24307801a0f1455b88f48537077c14d42d989e608d467d42ab9b9e0062140cceb14f630c41cd8cd8849317944c085e88327286435d89ee81b72f7435d8afc81a3152446886a280bf05248fa82aa80331a0419280db061a02fc33f868105020dd41b980ef0cba197c34c82d922ba185415d84cd1726006402190fd0b4a16841f3857f09fd0066008801921fa16841f38fb08033184430a8019087223640c940198032428c02f83b70b55017e00886110c2a00042f4840101a216e4a1b805e83270044308861500020f9c21c85b91f6229942cf824881b7036c33f868105020dd42f29179060d036e186867f0d0219c4330819328860cd41128b1f173e036c7f7433580222fac5528b251ee62e8a0c9c30d0cfe1a04140800106e60dd40c98beb154a2c9411a85e5064709047ef4193817e03bc0e986810cfe08941918bcd21322e2429786a31222064c15d8da8865f01bc0988a930dd227ba186c30d06e60dd407782d905761584351432399da2bfc1268bde861b0c341b9852f0d460aec753431d802226d40cc853106350c36191833515261a04552837506e619fc140867103a60c3418e8001136a0cdc7ed8b0909aa03bc8c4832f2396029c4f78eab1a620544853869b092e053c55c895b12190cde5498681154a0b8c26a868f0cba1cbc39c86c10cb615bc5848b0f0c22252219ac67f0d020a04000832306ea074c338830d063a09345928231066a09047ee90a70d360e9c2dc433586461a041ba83730cfe0a0433881d3061a00044da84d501de46245e3832f1432029c04b8eab1a62429c34d8497029e05444ad890d17450cbe84881eb0c22457456192e086470dd40e9867f0d020a04338830d063a00041128323049a0cbc61f8b8917ae46244b0432f86ea074c33f8681050219c4186831d06460004126822517aa05245ef868f046246244b0898286471a0411286710cfe0dd40e9830d06462a740a483750cfe1a0433881d3061a08941918aff15ea1a3c335865d231223d44a682271f710c8e61f8b8915ee46244a6431d8d0219fc0088323065e0c745808c3f15f10cbe0a48c3f16f50c8e5f08c3f17b10c7633f80110ce24ad2186c281061a0c740088aef16e223ec5e7431d8d1e000418d866b063a2bac2908686863b1a3c1268bcb163208c4290898286372f4c0378af2862f44845cc806f15590c366608bc900de2ba2184c98100190c163518d1b0ac90bf669181f502b203cc27e83471d06124484884cb209d0b7e340834314720bac4ca88ea85bb02fc678411f82e605c400a811e85a7077469e8308839f07d409381cf040d06a60d4832482eb07d41a3865f0cce515c0ba80171cf60a247f6830482eb137c0fa834709ce51140d5817505be4c5a156c2f300210a7e2568d85073e233c22b92a083470b840d1429b91c2503a11dc57d1b61080e16686fc837f2da404b8a0683772e4c7f241a79c1a06763778764831f12fc27383c10abe185426184bb0d32069c0c780bd026a1ec20c7c615078211d402885e921fa46f402889210242067489e87570376171400f41018d0219a2063c1211c86419c01640818202201c4ce8080810f0bac241834112663a0a042c5750d02031c319825b221239242f0839681071a343c4408181061a2c0c78087100e1f7c0428081270e342447440818106089440387310e4a020404281bf11da26fc27992c704060a7a0dfc083044a201c3928081010a0a7414f82cd044e087c43e4087831e201c3928081010a06fc11d808710c508ee40387430f16203435e823b25de18649e68868847728e49778619279a220a0dfc7df114a23a20c7c897010202140c788070e4a08ec14f418f81061a1433a892482031a2c0414087859a0a72041c1bf10ba021c04185290535020e0808939037e21740418081010a485c3958701031d0a6e05f89b6810f06fc42e81011272020c04089a30a4a021c0c7c1db031d021e0df885d0a4a020c04386f921c20b720dfc29b0e4643840df89a322320bf448d8345020224e4156852312ea46246b089c2855b1a3c04180870fee1914287429b8202261449c41bf8106021446481bf123637741188888837f06fc78f88f2837f232408089390102021415681bf0e6908ee118886c837f1ca490b41018202217411d89d30536270c0df8083010e020404292071192246c45687470e521e343ee82d3053e28442fb42dd85ba143a14dc23b13a648143f3872d061a22220dfc23b13a6040442e869711920a6c2958975231206fc4e1430d810202142e6423b9192040442e8081010a08ec34c834312361e2c3a387290f1a25544e182d3141a361211dc29b0c2614ac4ba41bf81020214902922512a90406464823b162a0b0c04080850202246c4e6878a820308ec6e88b15068e0404479868109060bac22c8a390436))))) (q (q (q (ReplayFast.packedGroup 6 0x296415e8ca1001a14ac1138f02857b0af45e78f6d00da084215ec3c114b219bc34582b9100e33241b38cd5012a361215cc68b100e1cc4404866f05723c0c89082ff182e046443284fd012a0af445d8cc117d232842f4861c857b296455a852b19410ae61188aee84b71a3c8d542599c562c4a0e1c64d05f23cba07cc3b701f104be0288ca2817713748c3408781fe44f2042c34502d239dc73a4003800615d434182eb0cd223d404280870dbe47f2003c5750d060bac33481c3010a47f40434003800e15d4341868b100e1cc447a822701760be417f82e1023234cc0978003156904be34588070e62089c890812e836b0b0c32040bb8176000e001857511ea1a0c3088ef3215a17ba05dc0070d16201c398857511ea089c05d8d670c2a1a0c3b3909104b502ee00180070d16201c398857511ea089c34180bb036a0d7471382ff0c9a0b3c02382d706524a5c6fb40bb9a661bac05d41b58d16201c39880070aea23d41139121101206d46b391e7237106d6335834717e62fa45fb40bb8cce0b8405d84ea8007001c2ba86830d16201c3988d7d0612000c0da82590cce0bb44dd823e84b322c434b85751afa1a0c699924f09be46e40918258836b0c24113912105f20b84699812f943e3c0a001c68300060ca41758a39068604ba003c5750572044c279868d11ea35f44588697044e1a0c345880f0f8a203435e88070cd60af43b38259009a13f40a49235036a43744708843000d09668f390fd255208fc83882591da90af6194800285731a2c40686bd00864bbc414861909e618e415c814911a647b425886751356106464742b990521a2c40686bd25de186431d82c30c721284637857511ea02fc58a90fd0eca10fc86686ee8387189c308857505d6070c927429984820f82049cab901262aca12dd2a907822ad4194939921bd02de30a942e812b089c10c87270c2215dc05b8079227a025407f80c195ae17a205bc22704321fc400f86190c72128434080b70ece0f0486a40b78aee18448e886a511ca089c07890fd23ce0ad423b804d20e23b5204ac22704ea085404a92ef147223e204ac29909fa4ee2040c3150432186439380b680f301e404a808080f301e404ac4b10d16203435e88a50c7101e603c800d0c2a0254166807706123d7474e86630cca0c0c79a9145063d0256345880d0d7a2592040c57711ea01e634082271e0614843b380a4808700cc3358059008601e40a4868b100e203439286bd0c8212c43c48e6f0102002c13a80ab044e0a6203cc6810cd601e446e86850c8e4b449e34079817e19ac5a0868f225e251434240438066010c06080bf00b20b5c340868b08d223742508b410a4a148c4fa8b3d06520c1c1e0861509fa04ac03c8e4b1675010e02c86810a4e148434584691022154c25887611be6010c59e8767021502063238e6f1b863b8202ec17120ba047a01ac08100b900be03b823116b5000e44d85e1005e000c01a83bd0aea51042d382b90d2e409495480a3202900d62ba85e1005e510415e83bd082900be01785d310e900be00185e11afa15d434185d706aa23dc12d802f006a0fe49d382b90a7a04cc04a402f87b615d42f085d71afa1844472895b01fe00bc8169096806b178482385750bae35f47be83fb0bc241146be903d0266110c1c78cbe80070cdc00186190aea1784a2083bd192a128470240038bc20cdc30c8d7d07ba0f6c2e983ff0002411c1f4858906020fec2018f05207a38cc21c8035208a0e04221868b075620343b5876d0d7a441436580030c750cde2ba83090bc235f41f485890d06412c2eb8355057a0f741ed83ff1c66411c24083fb1e0a40f40998439006a0e3c2ac9044816f02dc00f4335803e17aa186cf9d20160cb480d429f9e1a05147114287a07a40c4820426b8a4a44648708151159e48020a6c14d19a60b3c02a8af2829b19bc34a87611be6074c3e58729059e053411c8a5d04f624f41508c19023202441fe422d8a4e1ecc116829e849719bc2589396846708c4143422f8cf2162a085c10b07b1032e3308fed1e3219fc31a86a30ea64b82052cded008601d464540a19b8e4192021c0430466028403b8231062a3db430c92ef1765028601993d10142003487e8c4b001a089c3428ee1100e1864392829904ea3b749778064814335f40528227046202ac05040a59afa3db470d8ee1014a18649778ba8816f09d455140a5832e1a1405280a195f6424c57c40438466010c6458163016e300411780cb044e00345e8861507820f642ed85770141032e17280ca845f0b940b189ab001a089c065c2f90e7220446258684816f058c645800b1bda0d0c18c8bb3045e1ecc34c86150c220034498801d0419010e1258ded061a02dc06584fd008635f44d5826b044e08c40558af513ca25fc821892c84d70cd47b687390e2a09aa021c043044e0cd47b6873912c209ae1358694866b44847b68b9a81970c3405b83430196312c8c486850086201c1138731003a3db417c89f715c500761a1890f162a07d49d4801d1465032e18680b7066a0c94065433586860cd41188f6d0e2a3c0a19aca9b0ff23db205bc31925de186418680b7062a2aba05bcf3518de0cd42a690a71bb202dc0e8914d06ee056434b88b123ca15dc05590c923ce43f48a486a51daa3b7441083b509d50cd66258685100e1cc48908227001a) (ReplayFast.packedGroup 6 0x26b405c800d044e034408d8ee281a31bbc7b689f68173004c0018c6f00ba003400e809f017230ec0c280f481734bbc79a80b9058243f48f38fcd0cce446c83840a3813e0174009800d229643f476e89ad014612749b640a3813e004c006805d229600741a392a901fe034405140ff802600349548347003a0a9207ed0911f5e16942cd84eb24d220ea02ec01d20aa0c64192401d81fe045400980fd001a017433f809f068e243c00e8ed1129e0fdc95840ff802603f400690fd002603f4006805d0d0219fc330865f013e13f488d814b023e3b744a785e902e604ec32f800d09fa089c32e81a70232512c27585a50b5e03fa08fc01301fa003404f9409042a23e4308811e829744f47f64115802603f4006805d03ea04542d2865f237e13aa092ce112855045602e868103de04ec00980fd001a07d40fb867f0cba479c8aa84fd01ff0c942f480ff1ef238cc09281411e2503f6009805d0cfe19744d580fd078218542d385ad0f0a37ec2f440fd8d0201740098615135619fc32e80fd0b4e16b42f48dfb064a1e6a07ec3c100250176009867f00ba027c7aa90fd022a452c76e91e701fa197c27f911b1d610456009805d0cfe19841a189691eaa479c51482aa81fb004c487805d8ce2017407e8ee280bb1974009809f00ba23d408c82271c1a48444d5923481fb1a0433f809f0d1e1a34737934519ce1aec57d405d8cfe197c009809f10ca13ac1e085a521221272009c013068e03f40f5837500ba0c9207ec06b00ba089407e8155013e4fd408a865f0ce23b8c6299213042204645d084ea822b004c02e80fd02aa083403f81151f5a052a08ac013013e0d1c07e8155041a4ac40ac81ab02ee0454213909082b3046402e822501fa055404f93f526da314c108921282ab004c1a3882300d5047e0dc86a281fb004c02e8fba80f74534151405d80260d1c04f868118de3cd4977807b03ea2c5416f805d00d60d1c8a68039207e027489b8de480f74bbc3408013013e424403d8a492112034611592ef068e4aac0ac914d1a4a03943aa407b80261a041a3809f04560dd2009c01309fa1a2c4038731101201ec04f83e9014a19ac12d80b1918e094203dc3430026027c13b890d00f6047c0b88027051213f478c407b84ee24341a18a2880bb0aec1bb401380ba004c112890102c6027c3358685101a20243ed807b016229c45308a57007e2fa453986ab149902c627f807b00ba004c11289010d0a201c1a18725013e19ac03586ab27ea253c4868789023e149413a8af715462de203dc66b013e004c112805d12021a144048c1d00f620143ce880702c602c45308a571e9a13547c040b18e624b2407e407b94da1eca009c4ff0bd601ec0118013048e4a5443f407b80ba1a044408e4125de31bc2f5816300f6349468d8ac305760394075806b0c2607148878c9d06d649e203dc06b0bd6090402e86811102027c71d8e4125de3cd40b181e30ac20ddc34b8f27072227c427284e9053e129c23288f9028a37e41488e1480bb17ac0b1809f0cfe13fc750805d0d163cd49778829036e201c83187cf00f61a5c05889fb00d6090406884bd084a026c35c80e50bb609cc64b91dd0ace173c1cf84e90b1a1c3423280fd023a27a2058c07b0d2e0174345880d0d7a4bbc30c802300260224047824707c23944239407b8cfe027c02e81b71052418c2f5807b0026022494a928b1b4501ee03d805d09fe390475094750bd60354035813706ee03444de827904e613a48ee407b80ba13fc75085eb02c6008400a8029104e27ec06a807b21720f841bb80d101ca47744f884e900c611940a28d8280bb13fca3a809f1a0e189c05883431d063c8c2a3805c8163027c1128d070c4e4fd430c84ff016209540aa88b484ab3e4447741558cd609f466d86491dc502c604f822527ea29b433b8685100e201439880fd0f3a3d4c05887431f1e04745098a6114e6295c281936c81fb19ac5bc8a0120f62cca068d4750cfe1ed43d140b1973e4b24511409f81a20c2404f806b016214bc05f868b100e1cc40aa8a31023209a426880fd05fe451c5004155817e055427f40d1813e01ac01880bf09d228c2058c30901a2095414c80b11436027c035429990b21a84351865f205646ca12ac6a101a2027c32f921f0531034604f80d100c2034484880d109b61464230803081a30c2479a8225013e2e5405f84db0a36053c35180d128ea2b1c3428ee3100e426415882550e862282068ce830d4218d432f80d0866f0ee423843158a9605ac7c24309926a14541a1801906121a7c19282eb0ba228ba184c0191d3509b660485e90cfe235208dc66b0c9219c433a867704da46a45cc409f817e046c00688f5078226ac1ec8e01013e1854438865d09fe103c23b915f016630ea08dc0bf02360d0c90385a50c2248c410684a28237046c18492308237136c19b902b13560d1c18a84e91e0a44c44098ca321fa1a0408d832523a615c46804337a26246f218ad1310b42168c84891bd24610c2605f935686072c3c0378bf084a309440a4425984b22a02126cb25049a2a4a15ec57711ea089c797819684d7135413542b985722dc202bceb900ae4ffa15cc2b9199e210400842b980222dc44c382bd06022f3c34582b9100e1cc413782272242305c04a820c84df09bc36e88f486030b8c33b8f6d044e003468783d8857b)) (q (ReplayFast.packedGroup 6 0x2d60ae8173016a0076192801c816b05cc5ee815d195e029425583e901b60d1462d82cf198a033419381311eea3d9c0799005016905ce06d80ed25d2036a0aec15d02e605d466f8c2116fe02944d280db078218544d588910b5a316c113934b1d8244820bacc2116fe269406d8173078218544d588910b5a026462d822702de0b3c5ee820b086633aa0b9cc2116fe0b9405283e919ca3b7ca00801119d617ac132416f859e0d2c49182c924460d84675827519ca1d7446f801e82bb036c6b08d1919c90556255800a81b702940ae816f19ca055406d8c5b03b605cc08e8f1082df055406d815d18b6076c0b9811d02ea089c0b782fe82eb036c0ae815518b6076c0b9811d02ea46644b58cae82eb0fa43bd415d82aa05cc08e8c4b02ea06140ed8f3906c637dc34282a728c2517c1548807101e0b9c37d86bf028e0a5c0e0818b0dea05720c2cc4b01b6315479c822707c2380447a83c10c2a315c2bb87e918b105d6420817396fe055406d8b4103b6312c06d8b41223e2a220aac9e502e6299c6258685100e27f40aa800302ce29820b9c3e901b6298c4538a5507a217a4194904082ab27f40aa80db006505c642583d881b7004c06d4167846a22e20b1c0030775036e5bf80db014a0c640accc2105ca2dfc06b8afc82af046430e40db8026036c6728bdd16fe0b8c97a940100222b5c67540db80262dfc5ee82e314ce2bf406d81650022025c6578d7d01ae002a0aac301141d035e03880d682970b5c80a83211d3d04be2f4882a823f097444e40ef81de07fa08ac2d111723b1c3ac87ef2052190203bd1bf0c39019e8f681488017002c6968163001601dc27f8115023e028c3408e41017e1a2c1838003100e089c706873105f20464170806705660c7a08fc00b00ee13fc33580a3017e1a2c49880a50006201c4068615078201fc52086bd0e7e290a08ac01309e6019459d82cf2126000c5ab407782c6002c345880d0d7a201c392821f044e01dc07fd3cd1ad64e52056c231010100be47a8227032d002e5ad80ff034a04540178a450cde002c056869504f641f439c8c0704ea068c17c40ad815a31dc2938523025d04561188076815b00bc5228115015a301a08ac0ff1882045403b862315ae326a08ac02f148a058c067c5e9017900be01782e50016052c712402f980e04545dd81790cde03fc620800b053632440178f351c821a040c3402f8d2e033c07f8c410016058c33782cf005e3aec76c83c118ed033e113800b01fe19bc620829b19220b3c0678115177602fc79a8c8b0a5e149403f84d5127a1d64891883e822b03fc62081a508a103fe0b1811f0aee055408a8c0716b6245c08a8c0701fe29145ad8c7700ee4f148bf8232823f2d6c08a8c07023e326a0aac0ff0296291208ac0ff148a04540a5c5250a5204be64580bf192104565ad800b24761ca40978115177504be5ad901304ea2a8c03b40ff81fe058a08dc66f1fb6436412d40ff825e301c08d8c9116b619bc005814b193628e45dd82e3045a31dc21e8c8b0a42096c85890d901fd052e0978c07023617b4106412f82362d6c03b8c9112ba285c3848c9b0a42149c645816718ed046e08d890f02c5046e64d811b180e2d6c08fca1700ed046e0d48dd0822b016c03b40ff80da3f3a07ec013006503d681d819704b1021e30885771eaa17a404340e985e2419a06cc66b0f123c0c7b240d196322cfc596837b0661032e3ce873b05c60a54098830f0b6e13e2051c01300c900160029316803b0014a2a401984062a92002c8ff0686006405f81f503ee0074350869f1296001200ec01903ea00740fb81c70cc23fb44b480bf02e2009c3dc93e70d45006600e820d038e0d0c3128b9321760074051851500321a7c61d832505d61742051c343019608aa00ecad7003900965e992f519a5007600e80250146004c05cc24101b1028e00e85e4804b00742f2802525de0c92012c01d048218bc31683251e6a072c82d801d06e2004c43f820523663a5c07481f123961c349448da2803b007427f8025016603bc05192ef003e0c941578716814700940f8801d03a6028c34d81d3003a00940f880a3217a1d9c7aa40a3802645f40088f351f460c9418d8001033209340c9811d120a4bfc4c44025803a23940e98013004a18b431791cf1b5200140f581c71e6a1a84008917d1f460c9432f80010332093428d866f1c160c744274025803a009435190b70a964c92012c95b003e3c647048d7122961c5a00ec8e50aee18440e98013017e42440fb84331f4600741f480a500220c9418d8001065e093450c811d1292436c162401d83de07dc8e788e5086602fc308869f0d4606e413694488027027c00980251356007405186151c0223d443283c104ad028e00e8013004a26ac02ed1e722922ad200ec013004a00744728ad700ba4bbc31783bb23ce4a0476a8667076a04bc275405d80ba1aac012405d8026017410f407f8d1e091202ec01300ba15dc56b8025003a42bc00b86151356208c41583c10bd2055c20793d51e4e0c946c9878508ed0176012801315ae23942bb805d10563ebc02685e9081e02da02ec0130aee00748f48668804b0074009809f001a017405c807f0c2215dc4bd8c05004a42bc1468edc80ff017405c807f0146004c006801d013e03441a381f50d323b440ba90af01f90346009809f00ba) (q (ReplayFast.packedGroup 6 0x2be01c84fd255e243418a8b9128ea12e419b409f97162fac6788cd3120a29d2049c3b9246200c4024804d14b600e46be80331fda51d41444051864e07f411c8fa0809b136c1dc9231255e0efc09089991a6d012601c80311afa0024051867f075e0ee4918811909b64abc02683bf024240ac5be802d1a6e087417084290c3218cc31884b9088a027434b8471082e014417d8b39164a13cc5ba8049054a2d2a028c0a30e6a1cbc3ee873b00a2360477285f480a3028c66c8bf121ca0a9401e404d80720024051906d006235f41dc9231023213f46e48417008a01343a080c51b1101365d18f47275900c601c8030804b00945ba40398772043a018c031081e00e405b85e480730ee49188073122200c400483b9246213f42f2824301460044192852f14b60984000824d03320c0c346910105a6064a018c4db077248c40189175009a105436d8038809b136c1dc923108be00e6039851e806313f40048f3d255e0ee419280310c2a02dc07980bd00a204d40dd8d008063002419280a3017100260268033009a202c057800909824abc07383b9021e136c004840f009a12fc26084a700620904340809f25de17c401c80931f66264a073d2ef0bb218c2026c009077203cc0739131009a103c3d840f38772103c23340e7847e479c17682131da9036e5ba8a5d127e3062062c735222e056c677404589e62e2c9bf91811a69002600480451afa00cc1dc92310232432c27e84db013e00c497785f10c32212420b8093018a13cc5c59181126d031610282928127024c5498b0918062c3a022c0db077200248659231255e011430a80f9016e260402580c5112242fc18f40458012179401983b92462432c340803125de176c2c389a70089036e00486810ecd021e30a891280134bbc043800909fa21ac6be880b015f004c03a4087815e021c0258681065200cc0858d7d0212328a057c009077213ac32f86630cce06b41a44087816e00ca004c3b90c262f9c2379175010e02bc2758009082a075436d4009877202bc275865f0c26002451c84010bde0ee405784eb0c262f9ca27846f085a031426f86630c2609243528ed4815f184c5f39175010e0ee423780db003e227405783ec81b7184c5f383b9289e11bc21685ff018a139c0804009810e0ee4309846f17ce0024275804b01b6221430481050652511a06dc42d0772184ca2780c50bfe0402004c4e70c262f9c1dc944f01b6013400482130361036e33189810065021e06d80e7077213ac32f861308de18143018be722ea28e489f8815130210a404383ec81cf0ee42758613289e2f9c0738009006601341ec40e7843606c206dc3b90c2611bc302944f17ce10b48ba804b09ce28540438415227e0922062c6670f1e41c205acb75023a2972043c3b907fe27b2037c6530d1a13cc63581ed05f5019e03387ed09e5019e17287ed1dbe33ea02ec813026e137c275405188222f9a00bc6ed00dd005606d8047002603f400b8067024a036c193805d002a0f1c0288139016a158c6c9405d81fa028c308801703c203f406d805d014615dc308806701ce0c9c04388e50aee184407985a3042a3ebc062813b022e1a62062c00b018a21e45d240f3801248c410a82b481cf005c8df80da80cf017400b80db044e40e426380db044e3c0c033899a80bb005c06d80fd00ba0f0478285e907823c14192800b231a13fc56d818f0ac6034c6c940b581fa002c0328321016a3c1200bc01709fd02d60728ada802f03f405180b501b6005c1db83c7047e03f406d86110aee0854043c0bf0569005e07e80a30c2215dc05a80db1e0a021c00b80270056085410b85e9066a0ad42e28fb6810f03f40518f0501ca18442bb88e5016a0e74073865f09ba0ad404388550d320d1447c40e781b6446c11f40b581fa033c07e80a3017a463407e80b5041d03968c68c0c81b703f43bd800c81af065c54a40b58c2207ec08f40a5814a081a056c2e501ad0296072817e810708d408a403781e600cc0a980ad01e6039c05293d101b602d434588070e6244840ac880d0d7a19ac0bc864127c612ac25987310e4a0a8404182ff006e1ada0acc0b501e6019434588070e4a036c62c8c1f20ca0d1463140e7816a039c06d4153816a03cc056868b101a1af45a084f3216a4eec1858b7a815b02d4056815302b22a6c1808a8882b302d405680f302b22ea483a88070e6203cc53b8b4082b302d40a980ad01b60c1c11381590cee065a0acc0db016a0c1c1138b1b04321c9c3f8819482a703cc01940ad81e600cc05a868b101a1af44038725015a054c00682270329054e05a80f302a602b60798033016a2d040568ac082a700cc345880d0d7a201c3928195044e058a079c0130169039e1138306816b2dfc05a8ce50302057465780b519ca02941d280e70ede2dfa073cb7f016a33940ae8caf01b64a6407380a5074a08e4255815312a60b0c62d81f5262d039e052815916fd02d60798ceb16fe02d461080e718b605bc5ee8681059e0b940ae8caf014a12ac56b80111cc641bc3f787f10e621e843508cc50a5e0f4433c84fa81e72dfc05a8c2101ce316c3118afc81cf02941f480b502ba269406d80f3121e073c0b9887901ce05fa0b9cc2119d609f40ae80db03ea32bc05284ab28da05fc05980e5051643d480740f396fe029405a8e0b02ba337c94c824b15f9) (ReplayFast.packedGroup 6 0x8c00b866b0aee019404e801480cb03f405582270aee184401180170cd6044c3528065013b1a2c1758681101234cc04f406581fa004c190897f01ae000418080f4804703f404e8017004602f4005868b100e203c39887c500ca276c29480131dda2a9a05ec09d0046005c00483bd001a1a2c1138807101e383407887310f4e1f1401b912113b608f45564023813a005c011800d044e1a2c403873122422aac2938f0280470024011409d813a02f40048015010b004c04240bd950a29fc3488017287a2a1a04ec09d151900be30a8009078209c200bc02f01fa004c00b8085801218541e08ebb08da002c00183530bd20ca41434017817a1a2c404866b002e05240428a84802f005c1f082270d16201c398811d05fd02f600b868b101219ac4f380bd010a278205ec01713ae03f4017861500120f0475d8003044e17a40ab8e0c802f005c07e408597d2006200bc085002e02f40068227017e1a2c4038731101219ac01b80d917d244948908aaa817b00bc1a28074802f00bc0048016810b1a2c4038731013a052457f80851a32030c128822702e1021604e8aff02921a2c4038731001a089c12882ff1e060464042894c80cb44841138171001900be00980bd00ca00cc308801511622b1c2bb802e817b00cc5408301152902be9188036813f096c01b409d802604f204ac519006d0236488803680933a84a3a8e41017e27ec0f987a3009101d634c92490baa04cc2fd92ee80c31394883832480bf076c08e817c809b0d740194039807200ca024c09d19864ac201cc049009a29d41a388230d32023401c805f03ea0e142fe85472561017e0498048809b334c02682dd006e135401c8c2d17160b9408e8c3905f614bc39786a11d063cd4338801101962faa026c049007230b43488b8b101614a40c180090f5a002c2588cd30b8200dc40c84db0a5e487c4888cfb029e35b2024c04d14ea0d1c1ae805f009230b403a8cf100c22fac66980cd02620c9451382411e9d013665c8b8b023a025c0268beb02ca2c22026ccb90a562e2c18c804c811b02541ae808c812b0d1c4e284db012a30b40c68169041a16f49d08e4f018d025667880750127002427f408d98ca0d1c03081f524d50186632909100c2153c16e406198ca0d1c5c58061104633ec9cf8c2d142e2c22030cb8b006e32e430b85231472018461640759972149c5c58061944e09ea02fc06118c901463378816809b362461640399716271418c8beb0072012e1a183190cfe0a92024cb8b009231940258037017e393c78f8beb009a1d6439892c702320432026c169068a37cc0e98e7b1e15012e0248c6519a63b2465c8b8b0a461a3c1a2880b102e1e2487087591be6074c34c804b0a5e242c0a78ef1231e06aa025c6a10cc206f2024ca3917d62e2c024867f0071012651c8beb17161a7c313803980221aec58440318016179c440835a8047005400bc003019d003e6288031002e1a2c4038731167e003c493800304de089c8908bf5068a249c001826f2492175404a8132802f008c627801500ca18440558abf064e2e9c4588017057100c6627802390822cfa007ca2b001e14a42928c4d003302fc01b400f92ce2cfa004c049007200246be81cd0d0a201c3a187310c2a13f40118019006200dc1dc80130146003c1938d851f4611bc113841700be07e406883170571012607e8039807235f40088009039a00c401b8019004613f4024804b14de2f9466692c909aa032c397404b807200c401b8019004613f402492410012036c298804b082e2d9c250840f01e6155430e8227241e1efa025c15f1c06077450c40498292281c59c865516e9008e27e83b9004613ac331804b17a2185405e840f0012034c19284131afa1bb4000812b227a089c0e68019006200dc4d5804905ae0b1c80a88d701ea02340c4404b8772008c27584d3003200c401b80090072004c0e480a31f1e184c3428807100a203c3d3873b0f8a012c0eb8c4f182a27045e6404b8186317466388bd17bd00e6405803880470064026861321220024193804b00460464018803700a2072403a8d7d04de3e8c11380011c1a03d203ac66b1f1e1a1440388090e62096c134405180620144405807480a3139c02683b90c261114848804b0246002419380d3006235f405e8d851f46428c2078215215e00045f3801f063a068434d8f76809b002401880a300a226ac19082d7202a354c0264051801200c40284073a12200ca025c12302420ee40188009009601cc5f38475081e05843d8805080e700c400486150c260142025c1230242002400c803101121b54025861500a3202c026c0a300e9012e00c8123024202240168e530daa012600c803100124244051832700ea19bc9bf8d4e8033006427e8f20801f028c009800e8033002427e80190146004c1dc80d3064e07f402486b91b26296c01987eb1b09012600480a30c26004c1dc8be7001f103c782800e8033012402583b90062490401b868f0012027c6be8d850aee3e8c1928011044e000418d824d0326066433789050031012e024803100120ee42ed809f1242185455a8f29009601cc7218969064e35ec0fe8d3d00e90126336803980ea00c600483b9255e48c479e84fd007200c46be83af014619fc024804d14b6024c3328e4321862144025809f015e0c9c6bd81fd00a23cfc5ba81311649)))) (q (q (ReplayFast.packedGroup 6 0xbbc08840ef8cfe17ba066cad705e5006e0ef801a817f44d403240458256005c07980ad017e03340228036819b02b4841841d0fca272c3d6864512b2142205fc681017e00dc08093a501ed02b62918527006e02fc0a4408b895a03ca022c5ed0292031c09580450116229426d8bed021a1a340f38003157a15d49278c9705c202b432188171396446419940ad89b617cc94f87e5029e1f1428d851f0a5e10ac49480f2811717b40088e73212a1f7c3f793cd00c901162f6804509fe00241de8536808b0524033804b0d1a17b400180451772105c3df887b2419021629187aa80eb0d1406580f3021a02fc03a8037019a040406283271be61354098867d03a6349c7b38be905aa1e84182852f09ed01de16a80670272032c0ef911101de4f7c7494053846202f2025c1230096014c00b808b010a01dc00180d71e62019a045c1090229014e092804b015a00dc292861300ee000c033800902a6022c4118f2b00a60db40ab40ad82523dac11d802711f1014e2ed804b0012002c0928053021e00dc292806701ae02b4042410f8afa043c1e186b280a700243098f2b0bb6049420d832502ae149401b84db021e3cf41e080531b25055e004800b01ae01dc03885eb1c65054e11c85390c32227413a9065014236f4393404b822a012c084c5250031012e092810900ee012c0194125824601dc00180090016004408a8693017e00dc292804300ce135411c822f0ea2186417192ef007d048e08a80bf024501de09283c100120b6c2f48076824b054c3418e01022a2484092876713f63a8456b84c31541054e30a8009106a054c136801682a717b455a861500120f04700846d106a002c08a83252186139c0c785c315b504560498114829b0e94005414b85ca0b8c04f403984fa0202001c003007104f6001814a808b000c02240258006009205ac003016902e600180b88273000c0df41378006053209ac003032500ee001803a81c3000c070401180060042099c003040904be0018a64825b000c8e5412b80064dfa091c0032331048600186c6823f000c83641178006405208ac00322f9044e0018976821b000c465410b80062312084c00310bd041600189b88207000c60c410180062dd207ec00317f503ee0018c6081eb000c5e340f380062da2078c0031949039e0018c4881b7000c65a40d9800625c206bc00313dd034e0018a5281a3000c53740cb80062d2a063c003167103160018b24817b000c58140ab8006222a052c00317c9028e0018c0e813f000c5d1409d80062472045c003146902160018a248103000c55c406f80062b9a035c00315e5019e0018a0680cb000c549405780062b2a024c0031549010e0018a5c807f000c50c403d80063c7468c8038802f000c0218c31007e31ac0248343231232fc00b8a7b09e617c404b803c8087000c27982e5002e015c67b8a7b023a0bec39b87c5008621ec79a4057800613cc00b8a7b017e00dc02b811d05fe1cbc8708cd909aa0194140852f1e6a2fc4741867d01960042032c003007e31ac024801714f602fc01b852509e60d0c16f890d23122fc40a792d9197d015e00193ab09e501260018039161e0b640248cf7000600fc63584f3002e015c61882df17e203ec1564057800602fc00b84f30656448439a872f0fa643841408f870a5e3a0c008404980062c3c16c8039000613cc00b8a7b0a522c3c0718ec70ede04646bc9348807f000c024803f19ed012600180bf006e010c279801714f614949778619269219bc9e34043800613cc5f8801714f6010c67b890519b100fe001801714f6077c279835d007e0474037404380062fc400180bf006e005c53d852526923b2c279403f8006005c53d84f30cde0a6a00bc003002e33dc01f8cbf0a4e01240218c30807f005c049403d97e205945874017800600fc00b8c6b135602fc0248b1505fa151c0524017800600fc05f803709e60124618866f06ba0b3c00b8bf1007a454c4308361044e148c3ac8cbf0e6239c41ec403f8006012461884f3007208e489090d9017e00fc63590910c2e0e142fe82e8807f000c2798049186241b433782cf0f66454c01f8bf08093000c6338c6b09e6369c9a48037068a01248c48017197e2fc4291805b161d0126001812d0071005e00b8003186200fc021c4f30e122c3a01fc00313aa00fc02180bf006e148c65f80090092033a021c00319ee149c65f800927ee002a01fc00320da13cc01c803f00ae33da01fc0031862275405f80370a4632fc02480670021005e00183451e3e00dc00b8523197e46246b08038802f000c78f9349006e0d14778814f09e61a0402890e100061a844b98cd88027000c0458e131239003626d80368007000c006801300663d5411380170102004c0198003001a00fc15e8b46807f000c0098033001a3d54113801721ee201c40687250d7a03fa017c577002b00240974003802a000c0358032802b0024001800d0bd6040a001c003002a044c006c0fd00ca003401782270086028c3408767006e02140ce80a300061a2c4038731038600dc40687db09fa002c04e8523148e1c4c01f8a4e813b00dc3478f7e810b05242968f0280cb0214051402f805e0f82006c0a300ca0c1c0068e01255e09ba03cc3290a210196340801300060ca40848023a236328a00bc023002e010e07e8013014601e4021402381fa) (ReplayFast.packedGroup 6 0x15c02f80d680370b5c1908d550096354c34a87390f961af40198061003604f409c82311f9e008200dc6b9014e20bc7f180b311e2098c1334007800a012c01982d7000e0174065810100ca042c03381390452015400f81490036077c4d0401f80aa012c00c92ef1e6a135430c852f00ee190c68886e3003d01de8758d211dd220fc84784af094a09fa02ec007000a00cc16b866f0462015c03580d7025a015414d8d21017a09d400c8f3521e61354297814f107d01563468d13003f1b8400b4007800a001c16b8d451a86007c02587cb0d7a1ca4175803320fa3b64150827501ae024419c805500c21a5c03b401f9db2019a003c03305ae00140038fe30022017403381391a22007a02ec66f00aa007c06b40558cde012c00f80410d1e194c00c82f9011e0342002c2c3000a045a015c0a3018e020416682310056021c0088093008308c4166866f0082000c02a805d0e21024e347865300320be4061808f96921cd2043cad7018e0204337802b023e0b343e586bd00c2021c25684fd0185021e08f80868117049c26b8158810f00ac06380810cde4e5a015c5230a4e00640614029801a15dc3c8802b0052512409280bb07620392038c02d041900fe0af81488043008401f405d8c36005a00fc09705ae045c6898ed88003186400080710027341c00840018032110430c832b0002005c20e861b002219fc7cd906300260b5c08b827d2019000622080190a461864172866f06561a444ad8611003e01744c5881525de135407781cd00220c9c2da800080e3186430d8017003e09d400c92ef121e04d42919020809b1624026402f810e14bc08080711ef600ba038c009002e01c4008867902ba4254739856f0fa101c60048e0100ca089c1668070810f18541958093011600446be8ea11c0201940438227059a42e4077801700e34cbc39380710e35022e2d880930032002408084d50cf2057427a879f0fbe39cc0178016805b03b4024401b8196019c016852f003501fe3408a3a80fb022c0a440779eba0042039c06f01e6285c051406182aa1902024c03300e63c840018073149201fc030804900ee083404780ab00f9023e1a2816501c6046c0488119022a06ba024c0490136059c3f7406180e62924052800300fe08e47e7807301b60414001820d21b2043c0304089814a02f40b28167059a1fbc110844f0c8101fe0398149020201fc047853100e62924044807f0115023e039820d021a0182044c07300ee08342aa87c30d7a022404d87bd0506134c030808f02ad026e07a82f5009102260a78e7d022901fe0398f2080fb046c0304077841a00dc38e806080e70d14039803d27d600cc031cad70061017602e800e807b184c01e4061868a045400685bd068a045403080e9176e4e82030c111024a055a02ec1370201013e05286bb017900d607382d100dd00c60058003002215a409980470bca090401a82cd0c5646c4018404780063f0403240358bca04cc1654031a29a002c09980b91df20dc440981428043025c07a4013892e056a005c00b00420da400980210aca046427e800b1e6a04ec6818d928043046427e800b004207bc01a805d0ac600c40138155136637ba018c119006a13ac3318563006246245e88825016d00c601a85631592046401a84eb0cbe158c0fb84fd01aa01f4018403583de07dc009811909fa002c010897d1e6a04ec2b184e51bde0554013922d026617ac191402781e604740694021a88a07d41a392c3035625bc6c94013801637442a28547001613f408c8013107a15846c9897906f1004e00584fd02320b7c977868110ea09cc2ee82c104be093c41485cf051e0acc00980d501920de40758d928017002c0fb81f50f72041a005c10709fa0d742a7855f0016450c4b7883d03a2009c0108029062601748cd9453008e051402780351c99013e2f58dd50bd100d60a28311023239646eb8e3d1c0e037423e817b036600d48c54047a8a624bc0238fc71f8a058c6f540478b2e17aa005c1190abe13f402784eb0cbe199c24d8047056e018412981610016378a030c145027e36cc0058db4808f13f408c804f09d6199c32f849b0abe25e40238061027e3e0c7c5800b1f11011e02385eb0b760dda030cfc71f7e002c7e2404f89fa514c08c84fd233a157c15b8279009e383c848404f823213f413c80b502aa013c03181411bc6057400885eb09ca15d491683c702260182031cda502c63d0a027c119016a13f413c8145027e018c6da8d6902ba02240278011106215d4030d42b00c100de290852301b500b6016801900ce076c033807f281d00b60a4806700ee077c0b480c7017e0a6c1ae810d0d1e1a34279803702a6184c0918129012a0b3c3318111236e181c15f828523661b64016809b08e502fe033814903be03cc10487010ebe02fa03bc14906ba053c0b5868f0d1a13cc167803701e604e425680771aae0f4c689403782a600da0b5c0670292077c4708759017d05a6033804b0d223a3c34a87590e061a440a481df012603cc1b282cf1a420cb4104400b87d6002a0b1c3ef001505861f8800a80e301c4005415f8962002a0aec3d10015056e280843a82b314040bb40378a3a00da0abc51f006d054e2178036825305ac01b4125886a00da091c16d006d04560b480368223138401b410f8cda2fa205dc3b701750426347860a81ef)) (q (ReplayFast.packedGroup 6 0x4485a801680171d74006804b0d1e1f2c3378e5d00cd001e002800b009614842918007013a031c06180a3001218541e091910132089c007873505f2052c4fd80ce801f0b3c00287290d7a0a848378091094202da003c04b000a00040039191044e448439a87290d7a00141678195265e005a005c001000e002c34782e5000a42c4036827a80171a3c0028103018e000426a866f0d2a205c3c4873921c21fbc005841725ca14bc3508f351d06197c04f801105ee1b02005c00528fa4332003c0010006001c06340058066000e007800100120054009800300163c7400284fe802719fc2ba80688017003c33f80150002418c00b8009048204cc2f58fd10072006c0058015002e0004099800300124ae43e787ef0faa1ce4058801302be18fa00dc015002e0004099800300124ae43ea8739001e19fc83182410bd63f4417f812a802b2b5c007c00f0002185400a80090782198c32e80231d75003e00880030ad200c42f28001001204cc120858f0f9e1fbc00d800f007e4f3a00dc011000615a4099824101c2011c7f381192205003e00880030ad200042c787d50e7200247329121023236ac1f18fe702ba009418c8102800f001c0178002801b00f497340058002481c0668615006100060028691000200340788527020219bc3d990d9278a01aa006c00f0002153c002801b003e008403e80670caa15740ec81dd001a1efc00e8699027202a4686836d1a29008600d801f000a00042a78691065619bc0108119095a211499b896d015e14bc0a2813f09fe102c203808d23b236e2010c0050036012c6c4401f8096001407980271b11006e000800f000a0d1c848802101e6006c08c8d890e821cd439b87d30d7a1afc00f80f50262051c0e98553036a0dda00fc00501e60b94037801f00064cfc70e80111052005a00fc005065618440398016803700042a784ff000a0084079866f001e0d1c00f839f077a006a010c0290fde00840008527001e0d1c0028691005619bc6c48119003e0e7c29384ad12c6471446d402b8002003c2a7807d12c624a40e9852f135100a6007801d2121008600790910f7e00760008527000a29a43ef86910656037c3c480030c86184400b812b002617ca007c001000a007429380290042000400e8527000a00ac3378a690eb22114a09800e80570084000801d020214c44944021800200740068021082e0254297802b0f7e24a2015c00d0042105c04a852f00020074293800514d2032c02c884c8043000400e8527000a0084014c7bf0f9229a43b080cb00b24e8a010c4ad0a4e1a4401088cf073e02bc08c91f91b12032a010c66f23f2032a00ec035000200742a7812103ca039a00ec00501e6039c0008691003a000c041806e803f0424057401d81e60004002801d002e00141958072803b039c38b8035044e37f4890401b80063ad4037400180020014195801b0076007400c8017003e001400c832b0a4601ca00fc00504fa19bc348891514d24b8c11186950e521f743ac87390026420c2fa80d901ce107c1a692171be608dc9c0401d8196005c002832b025624ac06280130089006e0008017000a006c0a48a170179004e30c861b0025006e0028017003209f400d80f3003a019c0a88084803b005c00d800504fa006419581f500f60194166801d0fce1cb414e80910115007600c8017003603cc002827d1ce6420c18580108037001413e800b00320cac3a087350fba39cc0088d070c32420c0394007809a032a000c0050002001c172801d01b6006c0018edf002220a4044401b8002001c00e81050aee184456b801100364244014800d0f2201fc027401b8002001c00e801b00090076002801900161d0439a872f0e6e1ca435e90e10e022b5c0088031121e012c00e92ef1e6a1864297801f1906035c02182cd046218fc9728447054100764878019000a007400fc0d304d603c200ec04b001600646418134800f0524031800b003203cc05680050656243c033813902a2064437f878d09fa001a000c0010292032c0268003000a0cac00e861109fa17a407286508003000407d8033059e007c0028021003700dc00d40219b0a18442bb80f9059e014c082800522a602941e3800d00fd007e3088577020a036c002832b044e25ec13d91530a46029400681250f2201fa00ec6110aee00643548f0512f6067c2a28e2880030064002800101ce148c3848056800300cc2bb866f000a1a4400e827b025e00049e3401d85ae0b3c00c800505ca0cac291812f22a6028419480f504ea1a04720830d01ee056200dc7090179001e0aa81e908aa0e7c0a68417083a000c00b919f1b0a48fc4ad40058056001c09780f300de001432786530d1a396c00b87350fa61ca435e888f01fe000a002c007025e001400e92e70092006c16b801f06423f4c2d09024803f00b403c401d800e03cc337806f025e0014025801d0066016c020907d01ea004413a82eb1e6a493c49990f2803b001c03780f30632016c07a4007800e006e18c801c800f001416b8007005a01c41a280170032006c00f80210652354a010c0710032148c01680170d1a1a543b08074803f148c346866f074208c440090d905f241f43d6865905c241e200dc523083a1a34032806b0cde014426a908f0fae14bc41b8e830021001e16b80050096001c1908d551aa62004380801b00ca) (q (ReplayFast.packedGroup 2 0x1400b8a1700ad00160018007000a000400580e68013001c001800101ce003c00180070002039c0028ab502320024347804b0196066c02b4009800e000c00080e70012006427f400188820002003c001001213fc0038018801f0014005c00901820802003c001000e002c35e80050782003c1138e011b0a) (ReplayFast.packedGroup 0 0xc00380cb0002039c004800d01fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35262 : (runProg 6 (evenMask 217) (s35262,get4 s35262 0) p35262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h76 h84 h86 h90 h95 h106 h107 h108 h110 h120 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u54 := (R u62 (R u56 (R u22 Z2787 22) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R Z7596 u28 28),(R u1 Z3 1)⟩,⟨(R Z809 u76 76),(R Z4946 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u108 Z1852 108),Z5524,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2758,Z6810,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R (R Z5075 u84 84) u90 90),Z1060,Z1060⟩,⟨(R u7 Z1987 7),(R (R Z5678 u107 107) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6919,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4390,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z5173 u84 84),Z1341,Z1341⟩,⟨Z2295,Z5959,Z2295,Z2295⟩,⟨Z3456,Z7102,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4599 u107 107),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5397 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6728,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7269,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R Z7691 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4972,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5564 u124 124),Z1893,Z1893⟩,⟨(R u56 Z2831 56),Z6836,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4278 u90 90) u107 107),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),(R Z5097 u84 84),(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨Z2030,(R Z5720 u107 107),Z2030,Z2030⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z6990 u52 52),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u106 Z473 106),Z4428,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5322 u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2351 62),Z6149,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3519,Z7152,Z3519,Z3519⟩⟩,⟨⟨Z689,(R Z4642 u124 124),Z689,Z689⟩,⟨Z1715,Z5427,Z1715,Z1715⟩,⟨Z2599,(R Z6746 u52 52),Z2599,Z2599⟩,⟨Z3719,(R Z7401 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4073,(R (R Z7752 u28 28) u52 52),(R u1 Z45 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4997,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1924,(R Z5596 u124 124),Z1924,Z1924⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6858,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4299 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5119 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,(R Z5791 u107 107),Z2069,Z2069⟩,⟨Z3339,Z7046,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z548 12),(R Z4478 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5344 u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u127 Z2430 127),Z6331,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3589,Z7194,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R Z4686 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1755 106),Z5457,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2638 u52 52),Z6764,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3760,Z7469,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4126 u84 84) u90 90),Z7834,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),Z5030,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,(R Z5636 u124 124),Z1956,Z1956⟩,⟨(R u121 Z2957 121),Z6886,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5142 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7069,Z3390,Z3390⟩⟩,⟨⟨Z628,Z4522,Z628,Z628⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5366 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),(R Z6559 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3619,(R Z7225 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u12 Z775 12),(R Z4910 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1814,Z5489,Z1814,Z1814⟩,⟨Z2695,Z6785,Z2695,Z2695⟩,⟨Z3805,(R Z7530 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R Z7632 u52 52),(R u1 Z15 1)⟩,⟨(R u1 Z819 1),Z4953,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 Z1858 108),Z5534,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2767 u125 125),Z6818,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4183 u84 84) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u86 86),(R (R Z5080 u84 84) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1995 7),Z5683,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6932,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4396,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1361,(R (R Z5181 u84 84) u124 124),Z1361,Z1361⟩,⟨Z2316,(R Z6023 u52 52),Z2316,Z2316⟩,⟨Z3471,(R Z7118 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z670,(R Z4606 u107 107),Z670,Z670⟩,⟨(R u1 Z1678 1),(R Z5404 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2560,Z6733,Z2560,Z2560⟩,⟨Z3672,(R Z7276 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3915,(R Z7698 u95 95),(R u65 Z32 65)⟩,⟨(R u22 Z865 22),Z4980,(R u22 Z865 22),(R u22 Z865 22)⟩,⟨Z1900,(R Z5570 u124 124),Z1900,Z1900⟩,⟨Z2863,(R Z6840 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z298 u86 86),(R Z4284 u90 90),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u7 Z1137 7),(R Z5103 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2038 56),Z5726,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3318,(R Z6996 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z496 12),Z4439,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5328 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2364 62),(R Z6195 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3531,Z7158,Z3531,Z3531⟩⟩,⟨⟨(R Z700 u110 110),Z4651,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1734 u42 42),Z5435,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2608 u122 122),Z6751,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3737,Z7427,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4086 u107 107),(R (R Z7766 u28 28) u52 52),(R u65 Z65 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z5004,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1931,(R Z5606 u124 124),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6864,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4307 u90 90) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1189 56),(R Z5123 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2078,(R Z5797 u107 107),Z2078,Z2078⟩,⟨Z3353,Z7054,Z3353,Z3353⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4484,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5348 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u127 Z2441 127),(R Z6395 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3595,Z7202,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),(R Z4701 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,(R Z5473 u107 107),Z1761,Z1761⟩,⟨Z2646,(R Z6769 u28 28),Z2646,Z2646⟩,⟨Z3764,(R Z7491 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,(R Z4135 u84 84),Z141,Z141⟩,⟨Z973,Z5036,Z973,Z973⟩,⟨Z1963,(R Z5645 u124 124),Z1963,Z1963⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6892 u95 95),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4351,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z5157 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5830 u124 124),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3433,(R Z7073 u95 95),Z3433,Z3433⟩⟩,⟨⟨Z635,Z4531,Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5371 u90 90) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6714,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z7240,Z3635,Z3635⟩⟩,⟨⟨Z782,(R Z4915 u84 84),Z782,Z782⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6790,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,⟨Z3823,(R Z7568 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z7641 u52 52),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),Z4959,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1862 108),(R Z5551 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z2803 126),Z6823,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z247,(R Z4256 u90 90),Z247,Z247⟩,⟨(R u22 Z1077 22),(R (R Z5084 u84 84) u90 90),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u71 Z2012 71),(R Z5691 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6939,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4403,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5313 u90 90),Z1375,Z1375⟩,⟨Z2321,Z6057,Z2321,Z2321⟩,⟨Z3498,(R Z7132 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z677 u30 30),Z4623,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1695 65),(R (R Z5413 u90 90) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u54 54),Z6737,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3679,Z7295,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4051 u84 84),(R Z7732 u52 52),(R u1 Z37 1)⟩,⟨(R u22 Z875 22),Z4986,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1908,(R Z5582 u124 124),Z1908,Z1908⟩,⟨(R u127 Z2868 127),(R Z6845 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4288 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5108 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),Z5732,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3323,Z7017,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z503 12),Z4451,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1470 u30 30),(R Z5333 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,Z6247,Z2402,Z2402⟩,⟨Z3564,(R Z7165 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R Z704 u110 110),Z4658,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1740 106),(R Z5445 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2613,(R Z6755 u95 95),Z2613,Z2613⟩,⟨Z3742,(R Z7446 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,Z7800,(R u65 Z69 65)⟩,⟨Z935,Z5008,Z935,Z935⟩,⟨Z1939,(R (R Z5623 u107 107) u124 124),Z1939,Z1939⟩,⟨(R u57 Z2943 57),Z6869,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4318,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1200 56),(R Z5130 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2082 u120 120),(R Z5803 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3375,(R Z7058 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z609,Z4495,Z609,Z609⟩,⟨Z1559,(R Z5355 u90 90),Z1559,Z1559⟩,⟨Z2463,(R Z6455 u28 28),Z2463,Z2463⟩,⟨Z3610,Z7208,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R Z4714 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z5477 u107 107),Z1773,Z1773⟩,⟨Z2657,Z6773,Z2657,Z2657⟩,⟨Z3778,(R Z7510 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4147 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z994 u28 28) u52 52),Z5042,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1972 u110 110),Z5656,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3018,Z6902,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),(R Z4362 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R (R Z5161 u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z5841 u124 124),Z2207,Z2207⟩,⟨Z3445,Z7079,Z3445,Z3445⟩⟩,⟨⟨Z647,(R Z4545 u124 124),Z647,Z647⟩,⟨Z1649,(R (R Z5385 u90 90) u107 107),Z1649,Z1649⟩,⟨(R u57 Z2524 57),Z6718,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3644,(R Z7249 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z798,(R Z4937 u90 90),Z798,Z798⟩,⟨Z1831,(R Z5504 u124 124),Z1831,Z1831⟩,⟨(R Z2740 u54 54),(R Z6796 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3828,Z7587,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R Z7671 u52 52),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4964 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,(R (R Z5557 u107 107) u124 124),Z1873,Z1873⟩,⟨Z2825,Z6831,Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4264 u90 90),Z269,Z269⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R Z5093 u84 84) u107 107),(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5700 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z6961 u28 28),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z440,(R Z4414 u124 124),Z440,Z440⟩,⟨(R Z1390 u95 95),(R (R Z5318 u90 90) u107 107),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6083,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3509,(R Z7142 u95 95),Z3509,Z3509⟩⟩,⟨⟨Z681,Z4628,Z681,Z681⟩,⟨(R u65 Z1703 65),(R Z5422 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2592,Z6741,Z2592,Z2592⟩,⟨Z3692,(R Z7322 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R Z7742 u28 28),(R u1 Z41 1)⟩,⟨(R u22 Z882 22),(R Z4993 u107 107),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1920,Z5591,Z1920,Z1920⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6850 u95 95),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4294 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5113 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,(R Z5741 u124 124),Z2057,Z2057⟩,⟨Z3328,Z7042,Z3328,Z3328⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4463 u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5338 u90 90) u124 124),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2423,Z6305,Z2423,Z2423⟩,⟨Z3570,Z7181,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z4668 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1749 106),Z5450,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2632,Z6759,Z2632,Z2632⟩,⟨Z3756,Z7461,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4108,Z7818,(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5024 u107 107),Z958,Z958⟩,⟨(R Z1950 u54 54),Z5628,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2947 57),(R Z6876 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4334 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5136 u84 84) u124 124),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u57 Z2099 57),(R (R Z5812 u107 107) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3384,Z7063,Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4506 u124 124),Z621,Z621⟩,⟨(R Z1578 u63 63),(R Z5359 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2478 u64 64),(R Z6527 u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3615,(R Z7217 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z765 12),(R Z4906 u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1791,Z5483,Z1791,Z1791⟩,⟨Z2662,Z6779,Z2662,Z2662⟩,⟨Z3787,(R Z7524 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4162 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u22 Z1025 22),(R Z5049 u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1977,(R Z5672 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3032 57),Z6909,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5167 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2213 u44 44),(R Z5855 u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3451,(R Z7093 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z652,(R Z4590 u107 107),Z652,Z652⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5391 u90 90),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u121 Z2541 121),Z6723,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R (R Z7255 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨(R Z805 u76 76),(R Z4941 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1845,Z5514,Z1845,Z1845⟩,⟨Z2748,(R Z6804 u52 52),Z2748,Z2748⟩,⟨Z3832,(R Z7591 u28 28),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R (R Z7603 u52 52) u95 95),(R u1 Z6 1)⟩,⟨(R Z810 u76 76),(R Z4947 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u108 Z1853 108),Z5526,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2761,Z6811,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4175 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,(R (R Z5076 u84 84) u90 90),Z1064,Z1064⟩,⟨(R u7 Z1990 7),Z5680,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4393,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1353,(R (R Z5176 u84 84) u124 124),Z1353,Z1353⟩,⟨Z2299,Z5963,Z2299,Z2299⟩,⟨Z3458,Z7107,Z3458,Z3458⟩⟩,⟨⟨Z663,(R Z4602 u107 107),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5398 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R Z6729 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3666,(R Z7270 u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R Z7692 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4973,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5566,Z1894,Z1894⟩,⟨(R u56 Z2832 56),(R Z6837 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z295,(R Z4281 u90 90),Z295,Z295⟩,⟨Z1129,(R Z5098 u84 84),Z1129,Z1129⟩,⟨Z2031,(R Z5721 u107 107),Z2031,Z2031⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z6993 u28 28),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4434 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5323 u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u62 Z2356 62),Z6151,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3527,Z7153,Z3527,Z3527⟩⟩,⟨⟨Z690,(R Z4643 u124 124),Z690,Z690⟩,⟨Z1718,(R Z5429 u124 124),Z1718,Z1718⟩,⟨Z2602,Z6748,Z2602,Z2602⟩,⟨Z3722,(R Z7409 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4076,(R Z7754 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4998,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1925,Z5600,Z1925,Z1925⟩,⟨(R u57 Z2935 57),Z6860,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4300 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5120 u84 84),Z1182,Z1182⟩,⟨Z2071,(R Z5792 u107 107),Z2071,Z2071⟩,⟨Z3341,Z7048,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z551 12),(R Z4479 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1530 126),(R Z5345 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,Z6357,Z2431,Z2431⟩,⟨Z3591,Z7195,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z4687 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1756 106),Z5458,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2642,Z6765,Z2642,Z2642⟩,⟨Z3761,Z7471,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4127 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),Z5031,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z5639,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4344,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5143 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3412,Z7070,Z3412,Z3412⟩⟩,⟨⟨Z629,Z4524,Z629,Z629⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5367 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2498 108),(R (R Z6563 u28 28) u52 52),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3620,Z7227,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4912 u84 84) u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1815 u107 107),Z5490,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6786,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3806,Z7539,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R Z7633 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z821 1),Z4954,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u108 Z1859 108),Z5535,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2769 u125 125),(R Z6819 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4184 u84 84) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u86 86),(R (R Z5081 u84 84) u90 90),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u7 Z1996 7),(R Z5685 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6933,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4398,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5183 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,Z6039,Z2318,Z2318⟩,⟨Z3472,Z7123,Z3472,Z3472⟩⟩,⟨⟨(R Z673 u30 30),(R Z4607 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1689 65),(R (R Z5406 u90 90) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,Z6734,Z2570,Z2570⟩,⟨Z3674,(R Z7285 u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3931,Z7705,(R u65 Z33 65)⟩,⟨(R u22 Z869 22),(R Z4982 u107 107),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1902,Z5573,Z1902,Z1902⟩,⟨Z2864,(R Z6841 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z317 7),(R Z4285 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5104 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2042 56),Z5727,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3319,(R Z6998 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z497 12),Z4440,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1447,(R Z5329 u90 90),Z1447,Z1447⟩,⟨(R u62 Z2368 62),(R Z6199 u95 95),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3533,Z7160,Z3533,Z3533⟩⟩,⟨⟨(R Z701 u110 110),Z4652,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1735,Z5437,Z1735,Z1735⟩,⟨(R Z2610 u122 122),Z6752,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3738,Z7436,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R (R Z7768 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z917,Z5005,Z917,Z917⟩,⟨Z1933,(R Z5617 u107 107),Z1933,Z1933⟩,⟨(R u57 Z2940 57),Z6866,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R (R Z4308 u90 90) u124 124),Z334,Z334⟩,⟨(R u22 Z1193 22),(R (R Z5125 u84 84) u124 124),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2079 u120 120),(R Z5798 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4486,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1554,(R (R Z5350 u90 90) u124 124),Z1554,Z1554⟩,⟨(R u127 Z2443 127),Z6407,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3596,Z7203,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z740 71),(R Z4702 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z5474 u107 107),Z1765,Z1765⟩,⟨Z2647,(R Z6770 u95 95),Z2647,Z2647⟩,⟨Z3767,Z7496,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4136 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z976,Z5037,Z976,Z976⟩,⟨Z1966,(R Z5648 u124 124),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6894,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4354,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R (R Z5158 u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5833 u124 124),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3437,Z7074,Z3437,Z3437⟩⟩,⟨⟨Z641,Z4535,Z641,Z641⟩,⟨Z1643,(R (R Z5382 u90 90) u107 107),Z1643,Z1643⟩,⟨(R u57 Z2512 57),Z6715,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3639,Z7241,Z3639,Z3639⟩⟩,⟨⟨Z787,(R Z4916 u84 84),Z787,Z787⟩,⟨Z1819,(R Z5497 u124 124),Z1819,Z1819⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z6791 u52 52),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,⟨Z3825,(R Z7578 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7646 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4960,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1864 108),(R Z5552 u107 107),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 Z2806 126),Z6826,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4258 u90 90),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1079 22),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u71 Z2013 71),Z5693,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z3182 62),Z6941,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4406,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R Z5314 u90 90),Z1377,Z1377⟩,⟨Z2332,Z6059,Z2332,Z2332⟩,⟨Z3500,(R (R Z7135 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z678 u30 30),Z4624,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1698 65),Z5418,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6738 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3689,(R Z7298 u95 95),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4052 u84 84),(R (R Z7736 u28 28) u95 95),(R u1 Z38 1)⟩,⟨(R u22 Z877 22),Z4987,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1911,Z5587,Z1911,Z1911⟩,⟨(R u127 Z2869 127),(R (R Z6846 u28 28) u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4289 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5109 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2049 56),Z5734,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3324,Z7037,Z3324,Z3324⟩⟩,⟨⟨Z519,Z4455,Z519,Z519⟩,⟨(R Z1472 u30 30),(R Z5334 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2406,Z6271,Z2406,Z2406⟩,⟨Z3566,(R Z7170 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),Z4659,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1743 106),Z5446,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2625,Z6756,Z2625,Z2625⟩,⟨Z3749,(R Z7450 u28 28),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R Z7801 u52 52),(R u65 Z70 65)⟩,⟨Z938,(R Z5010 u124 124),Z938,Z938⟩,⟨(R Z1945 u54 54),Z5625,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2944 57),Z6871,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1202 56),(R Z5131 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2083,(R (R Z5805 u107 107) u124 124),Z2083,Z2083⟩,⟨Z3376,(R Z7059 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z615,Z4498,Z615,Z615⟩,⟨Z1574,(R Z5356 u90 90),Z1574,Z1574⟩,⟨Z2469,(R Z6493 u28 28),Z2469,Z2469⟩,⟨Z3611,Z7210,Z3611,Z3611⟩⟩,⟨⟨Z758,(R Z4715 u124 124),Z758,Z758⟩,⟨Z1779,(R (R Z5479 u107 107) u124 124),Z1779,Z1779⟩,⟨Z2658,Z6774,Z2658,Z2658⟩,⟨Z3780,(R Z7512 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4154 u84 84) u107 107),Z164,Z164⟩,⟨(R (R Z996 u28 28) u52 52),Z5043,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1974 u110 110),Z5657,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3020 57),Z6903,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4363 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2209,Z5843,Z2209,Z2209⟩,⟨Z3446,(R Z7080 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z649,(R Z4546 u124 124),Z649,Z649⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z5386 u90 90) u107 107),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2530,Z6719,Z2530,Z2530⟩,⟨Z3645,(R Z7250 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z799,(R Z4938 u90 90),Z799,Z799⟩,⟨(R (R Z1839 u44 44) u52 52),Z5510,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2741 u54 54),Z6798,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3829,(R (R Z7588 u28 28) u95 95),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R (R Z7688 u28 28) u95 95),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4967,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z5559,Z1876,Z1876⟩,⟨(R u56 Z2826 56),Z6832,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z286,(R Z4266 u90 90),Z286,Z286⟩,⟨(R (R u22 Z1099 22) u54 54),(R Z5094 u84 84),(R (R u22 Z1099 22) u54 54),(R (R u22 Z1099 22) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5703 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3254 127),Z6976,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4415 u124 124),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1391,(R Z5319 u90 90),Z1391,Z1391⟩,⟨(R (R Z2344 u110 110) u125 125),Z6103,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3510,(R (R Z7143 u52 52) u95 95),Z3510,Z3510⟩⟩,⟨⟨Z683,Z4630,Z683,Z683⟩,⟨(R u65 Z1704 65),Z5423,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2593,Z6742,Z2593,Z2593⟩,⟨Z3696,(R Z7333 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R Z7743 u28 28),(R u1 Z42 1)⟩,⟨(R u22 Z883 22),Z4994,(R u22 Z883 22),(R u22 Z883 22)⟩,⟨Z1921,Z5592,Z1921,Z1921⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6851 u95 95),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4295 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5115 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z5743,Z2058,Z2058⟩,⟨Z3333,(R Z7043 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4464 u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5340 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2425 u63 63),Z6307,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3572,Z7188,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),Z4675,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5452 u124 124),Z1750,Z1750⟩,⟨Z2633,Z6761,Z2633,Z2633⟩,⟨Z3757,Z7463,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4114 u124 124),Z7820,(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R Z5025 u107 107),Z961,Z961⟩,⟨Z1951,(R Z5630 u124 124),Z1951,Z1951⟩,⟨(R u57 Z2948 57),(R Z6881 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4336 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5139 u84 84) u107 107),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5817,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3385,Z7065,Z3385,Z3385⟩⟩,⟨⟨Z623,(R Z4507 u124 124),Z623,Z623⟩,⟨(R Z1579 u63 63),(R (R Z5361 u90 90) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6535 u28 28) u95 95),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3616,Z7219,Z3616,Z3616⟩⟩,⟨⟨(R u12 Z770 12),(R Z4907 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1794,Z5484,Z1794,Z1794⟩,⟨Z2663,Z6780,Z2663,Z2663⟩,⟨Z3789,(R Z7525 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4166 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u22 Z1028 22),(R Z5052 u124 124),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u7 Z1981 7),(R Z5674 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4378,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5168 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2214 u44 44),(R Z5858 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3452,Z7096,Z3452,Z3452⟩⟩,⟨⟨Z653,(R Z4592 u107 107),Z653,Z653⟩,⟨(R Z1658 u128 128),(R Z5392 u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2542 121),Z6724,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,(R Z7258 u95 95),Z3656,Z3656⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4943 u90 90) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u108 Z1846 108),(R Z5519 u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2749,Z6806,Z2749,Z2749⟩,⟨Z3833,(R Z7592 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,Z7605,(R u1 Z7 1)⟩,⟨Z811,(R Z4948 u90 90),Z811,Z811⟩,⟨Z1854,Z5528,Z1854,Z1854⟩,⟨Z2764,Z6813,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R (R Z5077 u84 84) u90 90),Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z5681,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6922 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4394,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,(R Z5178 u84 84),Z1355,Z1355⟩,⟨Z2304,(R Z5991 u28 28),Z2304,Z2304⟩,⟨Z3469,Z7112,Z3469,Z3469⟩⟩,⟨⟨Z665,(R Z4603 u107 107),Z665,Z665⟩,⟨(R u1 Z1674 1),(R Z5399 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2551 121),Z6731,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z7273,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R (R Z7695 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z859,(R Z4977 u124 124),Z859,Z859⟩,⟨Z1898,Z5567,Z1898,Z1898⟩,⟨(R Z2851 u63 63),Z6838,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4282 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u7 Z1132 7),(R (R Z5100 u84 84) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2033 56),(R (R Z5723 u107 107) u124 124),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z6994 u28 28),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4435 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5325 u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2358 62),Z6183,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3528,Z7155,Z3528,Z3528⟩⟩,⟨⟨Z692,(R Z4644 u124 124),Z692,Z692⟩,⟨Z1724,Z5431,Z1724,Z1724⟩,⟨Z2605,Z6749,Z2605,Z2605⟩,⟨Z3733,(R Z7413 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R (R Z7757 u28 28) u52 52),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5000 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1926,Z5601,Z1926,Z1926⟩,⟨(R u57 Z2936 57),(R Z6861 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4305 u90 90) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u22 Z1183 22),(R Z5121 u84 84),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2074,(R (R Z5794 u107 107) u124 124),Z2074,Z2074⟩,⟨Z3351,Z7050,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z557 12),Z4481,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1536 126),(R Z5346 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2435 127),Z6359,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3593,Z7197,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R Z4688 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z5460,Z1757,Z1757⟩,⟨Z2644,Z6766,Z2644,Z2644⟩,⟨Z3762,(R Z7472 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z5032,Z969,Z969⟩,⟨Z1960,(R Z5641 u124 124),Z1960,Z1960⟩,⟨(R u121 Z2962 121),Z6888,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4346,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5144 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5826 u124 124),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3415,Z7071,Z3415,Z3415⟩⟩,⟨⟨Z631,Z4526,Z631,Z631⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5368 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6647 u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3632,Z7231,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z777 12),(R Z4913 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1816 u107 107),(R Z5492 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6787,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨Z3808,Z7547,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,Z7637,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4955,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,Z5536,Z1860,Z1860⟩,⟨(R Z2770 u125 125),Z6821,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u86 86),(R (R Z5082 u84 84) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u71 Z2007 71),Z5687,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6934,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4399,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R Z5185 u84 84) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,Z6041,Z2319,Z2319⟩,⟨Z3473,(R Z7126 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4614 u107 107) u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5408 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6735,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3675,Z7293,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3939 u107 107),Z7713,(R u65 Z34 65)⟩,⟨(R u22 Z871 22),Z4983,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1903,(R Z5575 u124 124),Z1903,Z1903⟩,⟨(R u127 Z2865 127),(R Z6842 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4286 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2044 56),Z5728,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3320,(R (R Z6999 u28 28) u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z499 12),Z4442,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1461,(R (R Z5331 u90 90) u107 107),Z1461,Z1461⟩,⟨(R Z2370 u42 42),Z6203,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3534,(R Z7161 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R Z702 u110 110),Z4654,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1736 u42 42),Z5439,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2611 u122 122),Z6753,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3739,Z7437,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R (R Z7780 u52 52) u95 95),(R u65 Z67 65)⟩,⟨Z926,Z5006,Z926,Z926⟩,⟨Z1935,(R Z5618 u107 107),Z1935,Z1935⟩,⟨(R u57 Z2941 57),(R Z6867 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4314,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u22 Z1195 22) 56),(R Z5127 u84 84),(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,⟨(R Z2080 u120 120),(R (R Z5800 u107 107) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4489,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1555,(R Z5352 u90 90),Z1555,Z1555⟩,⟨(R Z2449 u107 107),(R Z6443 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3608,Z7204,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z742 71),(R Z4703 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1767,(R Z5475 u107 107),Z1767,Z1767⟩,⟨Z2649,Z6771,Z2649,Z2649⟩,⟨Z3775,(R Z7499 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4139 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z982,Z5038,Z982,Z982⟩,⟨Z1969,(R Z5654 u107 107),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6896,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4355,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R (R Z5159 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z5838,Z2200,Z2200⟩,⟨Z3441,Z7075,Z3441,Z3441⟩⟩,⟨⟨Z644,Z4538,Z644,Z644⟩,⟨Z1644,(R (R Z5383 u90 90) u107 107),Z1644,Z1644⟩,⟨(R u57 Z2515 57),Z6716,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3641,Z7243,Z3641,Z3641⟩⟩,⟨⟨Z788,(R Z4917 u84 84),Z788,Z788⟩,⟨Z1822,Z5499,Z1822,Z1822⟩,⟨Z2719,Z6794,Z2719,Z2719⟩,⟨Z3826,Z7581,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R (R Z7650 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4961,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1867,(R Z5553 u107 107),Z1867,Z1867⟩,⟨(R u126 Z2815 126),(R Z6827 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u22 Z266 22),(R Z4262 u90 90),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u22 Z1082 22),(R Z5089 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u71 Z2016 71),Z5694,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6949 u28 28),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4407,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u95 95),(R Z5315 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2334,(R Z6061 u28 28),Z2334,Z2334⟩,⟨Z3501,(R Z7138 u95 95),Z3501,Z3501⟩⟩,⟨⟨Z679,Z4626,Z679,Z679⟩,⟨(R u65 Z1700 65),Z5419,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2587,(R Z6739 u95 95),Z2587,Z2587⟩,⟨Z3690,(R Z7310 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4058 u90 90),(R (R (R Z7739 u28 28) u52 52) u95 95),(R u1 Z39 1)⟩,⟨Z879,(R Z4989 u124 124),Z879,Z879⟩,⟨Z1914,(R Z5589 u107 107),Z1914,Z1914⟩,⟨(R Z2874 u120 120),(R Z6847 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4290 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5110 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2050 56),(R Z5736 u124 124),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3326,Z7038,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),Z4456,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1481,(R Z5335 u90 90),Z1481,Z1481⟩,⟨Z2408,Z6275,Z2408,Z2408⟩,⟨Z3568,(R Z7178 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R Z4666 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z5447,Z1744,Z1744⟩,⟨Z2626,Z6757,Z2626,Z2626⟩,⟨Z3750,(R (R Z7451 u28 28) u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,Z7809,(R u65 Z71 65)⟩,⟨Z940,(R Z5021 u107 107),Z940,Z940⟩,⟨(R Z1948 u54 54),Z5626,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2945 57),(R Z6872 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4326,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5132 u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u57 Z2095 57),(R Z5807 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z7061,Z3380,Z3380⟩⟩,⟨⟨Z618,Z4499,Z618,Z618⟩,⟨(R Z1576 u63 63),(R Z5357 u90 90),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6495 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3613,(R Z7213 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z759 12),(R Z4716 u124 124),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1787,Z5481,Z1787,Z1787⟩,⟨Z2660,Z6776,Z2660,Z2660⟩,⟨Z3783,(R Z7520 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4158 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1023,(R Z5045 u124 124),Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z5659,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3021 57),Z6905,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,Z4372,Z387,Z387⟩,⟨(R Z1282 u90 90),(R Z5165 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2210 u44 44),(R Z5845 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3447,Z7088,Z3447,Z3447⟩⟩,⟨⟨Z650,(R Z4547 u124 124),Z650,Z650⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R (R Z5388 u90 90) u107 107) u124 124),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u121 Z2535 121),Z6720,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7252 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z800,(R Z4939 u90 90),Z800,Z800⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5512 u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2743 u54 54),Z6801,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3830,(R Z7589 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R Z7689 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4968,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5560,Z1879,Z1879⟩,⟨(R u56 Z2828 56),Z6833,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z288,(R Z4270 u90 90),Z288,Z288⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),(R Z5095 u84 84),(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5717 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6980 u52 52),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4416 u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1392 u95 95),(R Z5320 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6107,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3512,Z7145,Z3512,Z3512⟩⟩,⟨⟨Z684,Z4631,Z684,Z684⟩,⟨Z1706,Z5424,Z1706,Z1706⟩,⟨Z2596,Z6743,Z2596,Z2596⟩,⟨Z3716,(R Z7343 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R (R Z7746 u28 28) u52 52),(R u1 Z43 1)⟩,⟨Z884,Z4995,Z884,Z884⟩,⟨Z1922,Z5593,Z1922,Z1922⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z6854 u52 52) u95 95),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4297 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5116 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2061,(R Z5745 u124 124),Z2061,Z2061⟩,⟨Z3335,(R Z7044 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R Z545 u107 107),Z4472,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5341 u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2426 u63 63),(R Z6309 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3574,Z7191,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),Z4678,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1752 106),(R Z5455 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2634 u52 52),(R Z6762 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3758,Z7465,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4115 u124 124),Z7824,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5027 u107 107) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1953,Z5632,Z1953,Z1953⟩,⟨(R u121 Z2955 121),(R Z6883 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4338,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5140 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5819,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3386,(R Z7066 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z4508 u124 124),Z625,Z625⟩,⟨Z1606,(R (R Z5364 u90 90) u107 107),Z1606,Z1606⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6543 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3617,Z7220,Z3617,Z3617⟩⟩,⟨⟨(R u12 Z771 12),(R Z4908 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1797,(R Z5486 u124 124),Z1797,Z1797⟩,⟨Z2664,Z6782,Z2664,Z2664⟩,⟨Z3801,(R Z7528 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4167 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u22 Z1032 22),(R (R Z5073 u84 84) u90 90),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u7 Z1984 7),(R Z5675 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),Z6912,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4380,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1312 u28 28),(R (R Z5170 u84 84) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5864 u124 124),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3454,(R Z7097 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z654,(R Z4594 u107 107),Z654,Z654⟩,⟨Z1659,(R Z5393 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6725,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z7265,Z3661,Z3661⟩⟩,⟨⟨(R Z807 u76 76),(R Z4944 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1847,Z5521,Z1847,Z1847⟩,⟨Z2755,Z6807,Z2755,Z2755⟩,⟨Z3835,(R Z7594 u28 28),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3859,Z7613,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R (R Z4950 u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1855 108),(R Z5530 u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2766 u125 125),(R Z6816 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4182 u84 84) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u86 86),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1993 7),Z5682,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6923 u95 95),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4395,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5179 u84 84),Z1358,Z1358⟩,⟨Z2310,(R Z6021 u52 52),Z2310,Z2310⟩,⟨Z3470,Z7113,Z3470,Z3470⟩⟩,⟨⟨Z667,(R Z4604 u107 107),Z667,Z667⟩,⟨(R u1 Z1675 1),(R (R Z5401 u90 90) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,Z6732,Z2556,Z2556⟩,⟨Z3671,Z7275,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3903 u84 84),(R Z7696 u28 28),(R u65 Z31 65)⟩,⟨Z864,Z4979,Z864,Z864⟩,⟨Z1899,Z5568,Z1899,Z1899⟩,⟨(R u127 Z2862 127),(R (R Z6839 u28 28) u95 95),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4283 u90 90),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u7 Z1135 7),(R Z5102 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2036 56),Z5725,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3317,(R Z6995 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4436 u107 107),Z493,Z493⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5327 u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u62 Z2362 62),(R Z6193 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3530,(R Z7156 u52 52),Z3530,Z3530⟩⟩,⟨⟨Z695,Z4650,Z695,Z695⟩,⟨Z1728,(R Z5434 u107 107),Z1728,Z1728⟩,⟨(R Z2607 u122 122),Z6750,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3735,Z7416,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R (R Z7761 u28 28) u52 52),(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5003 u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1928,Z5602,Z1928,Z1928⟩,⟨(R u57 Z2938 57),Z6863,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4306 u90 90) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u22 Z1184 22),(R Z5122 u84 84),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2077 u120 120),(R Z5796 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3352,(R Z7051 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4483,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1542 126),(R Z5347 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2437 127),Z6383,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3594,(R Z7200 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z733 71),Z4695,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1758 106),(R Z5462 u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2645,Z6767,Z2645,Z2645⟩,⟨Z3763,(R Z7481 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4134 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R Z5034 u124 124),Z971,Z971⟩,⟨Z1962,Z5643,Z1962,Z1962⟩,⟨(R u121 Z2963 121),Z6889,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4350,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R (R Z5146 u84 84) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5828,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3425,(R Z7072 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z632,Z4528,Z632,Z632⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5369 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,Z6713,Z2507,Z2507⟩,⟨Z3633,(R Z7238 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z778,(R Z4914 u84 84),Z778,Z778⟩,⟨(R Z1817 u107 107),Z5494,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6788,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3809,(R Z7550 u52 52),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,Z7638,(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z4958,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1861 108),(R Z5540 u124 124),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2771 u125 125),Z6822,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R (R Z5083 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u71 Z2010 71),Z5689,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6937 u95 95),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R Z5188 u84 84) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2320,Z6047,Z2320,Z2320⟩,⟨Z3475,(R Z7130 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4615 u107 107) u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5410 u90 90) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6736,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3677,Z7294,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3966 u124 124),(R Z7716 u52 52),(R u1 Z36 1)⟩,⟨Z873,Z4985,Z873,Z873⟩,⟨Z1905,(R Z5579 u124 124),Z1905,Z1905⟩,⟨(R u127 Z2866 127),(R Z6843 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4287 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5107 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2046 56),(R Z5730 u124 124),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3321,Z7009,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z500 12),Z4447,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1469 u30 30),(R Z5332 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,Z6245,Z2401,Z2401⟩,⟨Z3563,Z7164,Z3563,Z3563⟩⟩,⟨⟨(R Z703 u110 110),Z4655,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1739,(R Z5441 u124 124),Z1739,Z1739⟩,⟨(R Z2612 u122 122),(R Z6754 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3741,(R Z7445 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,Z7798,(R u65 Z68 65)⟩,⟨Z932,Z5007,Z932,Z932⟩,⟨Z1937,(R Z5619 u107 107),Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z6868,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4316,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R (R Z5129 u84 84) u107 107),(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,⟨(R Z2081 u120 120),(R Z5802 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3373,Z7057,Z3373,Z3373⟩⟩,⟨⟨Z599,Z4491,Z599,Z599⟩,⟨Z1558,(R (R Z5354 u90 90) u107 107),Z1558,Z1558⟩,⟨Z2454,(R Z6453 u28 28),Z2454,Z2454⟩,⟨Z3609,(R Z7205 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R Z4704 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,(R Z5476 u107 107),Z1770,Z1770⟩,⟨Z2652,Z6772,Z2652,Z2652⟩,⟨Z3776,(R Z7502 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4142 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5040 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1971 u110 110),Z5655,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6901,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4356,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R (R Z5160 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z5839,Z2204,Z2204⟩,⟨Z3443,Z7077,Z3443,Z3443⟩⟩,⟨⟨Z646,Z4539,Z646,Z646⟩,⟨Z1646,(R (R Z5384 u90 90) u107 107),Z1646,Z1646⟩,⟨(R u57 Z2518 57),Z6717,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7247,Z3642,Z3642⟩⟩,⟨⟨Z794,(R (R Z4919 u84 84) u124 124),Z794,Z794⟩,⟨Z1825,(R Z5501 u124 124),Z1825,Z1825⟩,⟨Z2735,Z6795,Z2735,Z2735⟩,⟨Z3827,(R Z7586 u52 52),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7668,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4962,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5554 u107 107),Z1871,Z1871⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z6829 u28 28),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4263 u90 90),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1088 22),(R Z5091 u84 84),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u71 Z2018 71),(R Z5696 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3208 126),(R Z6957 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z436,Z4408,Z436,Z436⟩,⟨(R Z1389 u95 95),(R Z5316 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2336,Z6079,Z2336,Z2336⟩,⟨Z3505,(R Z7139 u95 95),Z3505,Z3505⟩⟩,⟨⟨Z680,Z4627,Z680,Z680⟩,⟨(R u65 Z1701 65),Z5420,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,Z6740,Z2589,Z2589⟩,⟨Z3691,(R Z7318 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4060 u90 90),(R Z7741 u28 28),(R u1 Z40 1)⟩,⟨(R u22 Z881 22),Z4991,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1919,Z5590,Z1919,Z1919⟩,⟨(R u56 Z2888 56),(R Z6849 u95 95),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4291 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5111 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z5739,Z2052,Z2052⟩,⟨Z3327,Z7039,Z3327,Z3327⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4462 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1490,(R Z5336 u90 90),Z1490,Z1490⟩,⟨Z2412,Z6281,Z2412,Z2412⟩,⟨Z3569,Z7180,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R Z4667 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1746 106),Z5448,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2629,Z6758,Z2629,Z2629⟩,⟨Z3754,(R (R Z7459 u52 52) u95 95),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z88,Z4107,(R Z7810 u52 52),Z88⟩,⟨Z943,(R Z5023 u107 107),Z943,Z943⟩,⟨(R Z1949 u54 54),Z5627,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2946 57),Z6875,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z5134 u84 84),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u57 Z2097 57),(R (R Z5809 u107 107) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩,⟨⟨Z620,Z4500,Z620,Z620⟩,⟨(R Z1577 u63 63),(R Z5358 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6515,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3614,Z7216,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z4905 u84 84) u90 90),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1788,Z5482,Z1788,Z1788⟩,⟨Z2661,(R Z6777 u52 52),Z2661,Z2661⟩,⟨Z3784,(R Z7523 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4159 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1024 22),Z5047,(R u22 Z1024 22),(R u22 Z1024 22)⟩,⟨(R Z1976 u110 110),(R Z5661 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3022 57),Z6906,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5166 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2212 u44 44),(R Z5848 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3449,Z7090,Z3449,Z3449⟩⟩,⟨⟨Z651,(R Z4548 u124 124),Z651,Z651⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z5390 u90 90),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R u121 Z2538 121),(R Z6721 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z7254 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z804,(R Z4940 u90 90),Z804,Z804⟩,⟨(R (R Z1844 u44 44) u52 52),Z5513,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2744 u54 54),Z6803,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3831,(R Z7590 u28 28),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R Z7690 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4971,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5562,Z1885,Z1885⟩,⟨(R u56 Z2829 56),Z6834,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z291,(R (R Z4277 u90 90) u107 107),Z291,Z291⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z5096 u84 84),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5719 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R Z6982 u28 28),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z465 u42 42),Z4425,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1393 u95 95),(R Z5321 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6131 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3515,Z7147,Z3515,Z3515⟩⟩,⟨⟨Z686,Z4635,Z686,Z686⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨Z2598,Z6745,Z2598,Z2598⟩,⟨Z3718,(R (R Z7360 u28 28) u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R Z7749 u28 28),(R u1 Z44 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4996,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1923,Z5594,Z1923,Z1923⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6857,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4298 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R Z5748 u124 124),Z2067,Z2067⟩,⟨Z3337,Z7045,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z547 12),(R Z4477 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1498 u125 125),(R (R Z5343 u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,(R Z6311 u28 28),Z2429,Z2429⟩,⟨Z3579,(R Z7192 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),Z4679,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1753 106),Z5456,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2635 u52 52),Z6763,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,(R Z7466 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4116 u124 124),(R Z7825 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),Z5029,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z5634,Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5141 u84 84),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5821 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3388,Z7068,Z3388,Z3388⟩⟩,⟨⟨Z626,(R Z4518 u107 107),Z626,Z626⟩,⟨Z1614,(R Z5365 u90 90),Z1614,Z1614⟩,⟨(R u108 Z2485 108),(R Z6551 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3618,Z7222,Z3618,Z3618⟩⟩,⟨⟨Z774,(R Z4909 u84 84),Z774,Z774⟩,⟨(R Z1813 u107 107),Z5488,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,(R Z6783 u28 28),Z2665,Z2665⟩,⟨Z3803,(R (R Z7529 u28 28) u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z194,(R Z4168 u84 84),Z194,Z194⟩,⟨Z1049,(R (R Z5074 u84 84) u90 90),Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R Z5676 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6918,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4386 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5172 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u124 124),Z5957,(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u124 124)⟩,⟨Z3455,Z7100,Z3455,Z3455⟩⟩,⟨⟨Z656,(R Z4598 u107 107),Z656,Z656⟩,⟨(R u1 Z1663 1),(R (R Z5395 u90 90) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6726,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7267,Z3663,Z3663⟩⟩,⟨⟨Z808,(R Z4945 u90 90),Z808,Z808⟩,⟨(R u108 Z1849 108),(R Z5523 u107 107),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2757,(R Z6808 u28 28),Z2757,Z2757⟩,⟨Z3837,(R (R Z7595 u28 28) u52 52),Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35262 ok35262)
