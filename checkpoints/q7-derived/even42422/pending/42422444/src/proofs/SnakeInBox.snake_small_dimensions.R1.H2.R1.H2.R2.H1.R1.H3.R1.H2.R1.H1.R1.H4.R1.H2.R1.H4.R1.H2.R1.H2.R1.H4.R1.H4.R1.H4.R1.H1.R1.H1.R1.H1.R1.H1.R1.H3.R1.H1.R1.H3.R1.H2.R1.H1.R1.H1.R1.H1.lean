import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s19044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138001460822078) (lf 155653) (lf 155653)) (lf 101717107957927) (lf 1603338648727339044) (lf 126454307012636)) (node (node (lf 1695919) (lf 6493920523659648335884) (lf 1695919) (lf 1695919)) (lf 106115490054320) (lf 2007219) (lf 8412670146501176623132)) (node (node (lf 846763051944411276) (lf 82470351667222) (lf 846763051944411276) (lf 846763051944411276)) (lf 119310502125705) (lf 3227907) (lf 1130493675550572552)) (node (lf 95669055742114) (lf 6376071191) (lf 3342663) (lf 1130534358689366042))) (node (node (node (lf 1409359877) (lf 1130534363252768862) (lf 1409359877) (lf 1409359877)) (lf 9076653868811560468630) (lf 108203214782563847118798918) (lf 116560447045686)) (node (node (lf 1204243) (lf 7305604284502109274124) (lf 1204243) (lf 1204243)) (lf 6778593349) (lf 8121147495) (lf 139649520484396)) (node (node (lf 10671579287) (lf 999907975236206624) (lf 10671579287) (lf 10671579287)) (lf 6241738765) (lf 3211535) (lf 1103463281961631756)) (node (lf 6936768500368374268044) (lf 122610379350171) (lf 3318163) (lf 1130500274499485732))) (node (node (node (lf 13221798021) (lf 675614717875765256) (lf 13221798021) (lf 13221798021)) (lf 4362592311) (lf 66527500738633) (lf 125358553464916)) (node (node (lf 117108525670533) (lf 675621314945531924) (lf 117108525670533) (lf 117108525670533)) (lf 6912811079) (lf 206716307161176) (lf 125358553464916)) (node (node (lf 15235063971) (lf 909831590682116158) (lf 15235063971) (lf 15235063971)) (lf 16040714443) (lf 3244321) (lf 1103503963892465676)) (node (lf 7449600047) (lf 14832853205) (lf 3309935) (lf 1130500274902138922))) (node (node (node (lf 774704907479523460) (lf 7453376393276635529224) (lf 774704907479523460) (lf 774704907479523460)) (lf 1144019871287656622) (lf 17114718415) (lf 139648446742556)) (node (node (lf 6107144219) (lf 972878684514615316) (lf 6107144219) (lf 6107144219)) (lf 44535120453641) (lf 1810621) (lf 9371927874227233570870)) (node (node (lf 56628540203047) (lf 107759119499332) (lf 56628540203047) (lf 56628540203047)) (lf 51132995625029) (lf 3473717) (lf 137998776270870)) (node (lf 11879702701) (lf 1818844) (lf 3375485) (lf 134703463465030)))) (node (node (node (node (lf 548883) (lf 134703328591940) (lf 548883) (lf 548883)) (lf 101717107859607) (lf 1099008066820260036) (lf 1490998)) (node (node (lf 2214731789) (lf 7305577262904345001996) (lf 2214731789) (lf 2214731789)) (lf 5570601027) (lf 2023603) (lf 8486484144393913319452)) (node (node (lf 990895282651824268) (lf 909809595080851478) (lf 990895282651824268) (lf 990895282651824268)) (lf 118760746303624) (lf 3449251) (lf 134702523547656)) (node (lf 1417261) (lf 1777753) (lf 3260753) (lf 138000520839200))) (node (node (node (lf 2483134469) (lf 7305541231908302716936) (lf 2483134469) (lf 2483134469)) (lf 16644513974) (lf 135805726941383) (lf 139650191573046)) (node (node (lf 10134659219) (lf 909804095509102604) (lf 10134659219) (lf 10134659219)) (lf 125908377182403) (lf 8523800631) (lf 125356540198966)) (node (node (lf 14966579351) (lf 891802893152731172) (lf 14966579351) (lf 14966579351)) (lf 5436465227) (lf 3326223) (lf 134699569905676)) (node (lf 8707709974640019669132) (lf 9224371956933029675210) (lf 3424613) (lf 1130534359360454692))) (node (node (node (lf 1188989885118226436) (lf 7305649318299359805448) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 69823350956087) (lf 7449698347) (lf 125358956118106)) (node (node (lf 116558232961156) (lf 693635711844433940) (lf 116558232961156) (lf 116558232961156)) (lf 127007486173379) (lf 136905708437688) (lf 139652607492186)) (node (node (lf 12013887651) (lf 1071961177267748926) (lf 12013887651) (lf 12013887651)) (lf 1513254010252492816) (lf 3260711) (lf 1103489670777962516)) (node (lf 16040468655) (lf 14832803997) (lf 3391859) (lf 1130512369530224682))) (node (node (node (lf 94568470126724) (lf 8781541966586139164680) (lf 94568470126724) (lf 94568470126724)) (lf 1144019320927797406) (lf 16040960177) (lf 9371765730346996776988)) (node (node (lf 86871888846994) (lf 7453367392674450538516) (lf 86871888846994) (lf 86871888846994)) (lf 48933703852101) (lf 1720444884563640414) (lf 8412670166292385923136)) (node (node (lf 1324114369164197927) (lf 972886377069412422) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 48933972254741) (lf 3391803) (lf 137999044313114)) (node (lf 12953460881) (lf 6913040483) (lf 3473789) (lf 134704671424600)))) (node (node (node (node (lf 1335429) (lf 138001997692998) (lf 1335429) (lf 1335429)) (lf 105015642742935) (lf 1099008066820014244) (lf 1785946)) (node (node (lf 5435957257) (lf 8191020978444014092300) (lf 5435957257) (lf 5435957257)) (lf 14161584323) (lf 1859795) (lf 9371981903129110954012)) (node (node (lf 4228128799) (lf 891797393312579610) (lf 4228128799) (lf 4228128799)) (lf 6107553867) (lf 3260681) (lf 1130511267736879112)) (node (lf 103915728511147) (lf 66526426865737) (lf 3391829) (lf 134703328296992))) (node (node (node (lf 10000343173) (lf 666607513789169672) (lf 10000343173) (lf 10000343173)) (lf 21072691242) (lf 1108016365720846534) (lf 136352327729216)) (node (node (lf 12013723795) (lf 101164465848332) (lf 12013723795) (lf 12013723795)) (lf 1026937276696404162) (lf 16712130791) (lf 125357211287616)) (node (node (lf 1297054836638056464) (lf 7453376409769309945894) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 5302214727) (lf 3277079) (lf 1130496974353940492)) (node (lf 3288719399) (lf 1810525) (lf 3359079) (lf 1130507971215212582))) (node (node (node (lf 109960827576452) (lf 855785093397463048) (lf 109960827576452) (lf 109960827576452)) (lf 106115691372719) (lf 15906676909) (lf 94568469331996)) (node (node (lf 1252030385236402194) (lf 891794094777696276) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 126457663258823) (lf 2056429) (lf 8412670155297269645356)) (node (node (lf 6778363941) (lf 108864000032838) (lf 6778363941) (lf 6778363941)) (lf 745555) (lf 3211569) (lf 1130494776001740822)) (node (lf 12819226791) (lf 17114587355) (lf 3408249) (lf 138000118644778))) (node (node (node (lf 647199) (lf 972852293282758664) (lf 647199) (lf 647199)) (lf 175926223028256) (lf 1949872) (lf 8486367050803601473564)) (node (node (lf 119857371898002) (lf 909808493958610964) (lf 119857371898002) (lf 119857371898002)) (lf 48933166948361) (lf 140203773386943) (lf 9372062987713613070400)) (node (node (lf 100067236438178) (lf 1071967769371410506) (lf 100067236438178) (lf 100067236438178)) (lf 12544200349672429617172) (lf 3350935) (lf 1130500273828397082)) (node (lf 2523172) (lf 15369789635) (lf 3539327) (lf 16443179112)))) (node (node (node (node (lf 1597603) (lf 138002266128458) (lf 1597603) (lf 1597603)) (lf 9076653869361651925158) (lf 57731273252903) (lf 2080894)) (node (node (lf 9731940489) (lf 7305586270103599759372) (lf 9731940489) (lf 9731940489)) (lf 15235342531) (lf 2040053) (lf 116559775957036)) (node (node (lf 6375596059) (lf 891803990382395424) (lf 6375596059) (lf 6375596059)) (lf 119860593516738) (lf 3244301) (lf 1130525561388253192)) (node (lf 97318390243469) (lf 136354006204616) (lf 3539285) (lf 138003608223776))) (node (node (node (lf 11074117765) (lf 666607517010395144) (lf 11074117765) (lf 11074117765)) (lf 12953559197) (lf 1108016365720617126) (lf 126457259802696)) (node (node (lf 1220629) (lf 891789699013197836) (lf 1220629) (lf 1220629)) (lf 1026937276495052932) (lf 16577781943) (lf 116561655005256)) (node (node (lf 2886000675) (lf 101166479114282) (lf 2886000675) (lf 2886000675)) (lf 7449731143) (lf 3195163) (lf 1130507969470382092)) (node (lf 4228243499) (lf 761941) (lf 3342697) (lf 1130522264866586662))) (node (node (node (lf 3020136461) (lf 7305793433487435923464) (lf 3020136461) (lf 3020136461)) (lf 140200686117023) (lf 13503584176538181550126) (lf 119857237147676)) (node (node (lf 12215050386) (lf 7305676346494193844244) (lf 12215050386) (lf 12215050386)) (lf 57729259987013) (lf 2007261) (lf 8043645207327418089526)) (node (node (lf 125355869642914) (lf 7453367415764194721854) (lf 125355869642914) (lf 125355869642914)) (lf 14698569923) (lf 3326257) (lf 138001058545686)) (node (lf 11215908654132681342992) (lf 1144036915530023070) (lf 3506553) (lf 1130525564072607792))) (node (node (node (lf 1433745) (lf 666609712812425228) (lf 1433745) (lf 1433745)) (lf 869299194305118384) (lf 203417570787410) (lf 8043681221830785957916)) (node (node (lf 15944730714125) (lf 81370840432660) (lf 15944730714125) (lf 15944730714125)) (lf 57729796874249) (lf 1148555359906676926) (lf 1130484879457419272)) (node (lf 1400875) (lf 9003002018649834406036) (lf 3547567) (lf 1130512368456482842)) (node (lf 1499191) (lf 1876069) (lf 105563585773596) (lf 1130512370872401982))))) (node (node (node (node (node (lf 286725) (lf 1130534361105285182) (lf 286725) (lf 286725)) (lf 101717107957911) (lf 1603336999258325028) (lf 136349911810076)) (node (node (lf 113261375897744) (lf 828743704692031500) (lf 113261375897744) (lf 113261375897744)) (lf 1597507) (lf 2056439) (lf 8486457122796149047324)) (node (node (lf 990878240020267148) (lf 738672809240461334) (lf 990878240020267148) (lf 990878240020267148)) (lf 119310502109321) (lf 3252619) (lf 1130494775062216712)) (node (lf 11678351531) (lf 5973270551) (lf 3457357) (lf 134701180551200))) (node (node (node (lf 2483101701) (lf 5460866824533992112136) (lf 2483101701) (lf 2483101701)) (lf 136902151184567) (lf 131407143526599) (lf 119858981978166)) (node (node (lf 1543675923) (lf 747674506507845644) (lf 1543675923) (lf 1543675923)) (lf 6778691653) (lf 991351) (lf 105565330604086)) (node (node (lf 12819095707) (lf 108858631045152) (lf 12819095707) (lf 12819095707)) (lf 5436383245) (lf 3244303) (lf 1130484879725854732)) (node (lf 8707709976289488486564) (lf 122610245066955) (lf 3514795) (lf 134702523777060))) (node (node (node (lf 7231862348606289805445) (lf 693629111553441800) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4362592303) (lf 1621361843598311524) (lf 126458065109076)) (node (node (lf 85771907383428) (lf 6125012668180596998164) (lf 85771907383428) (lf 85771907383428)) (lf 12027736546106405347394) (lf 206716307046488) (lf 139652204838996)) (node (node (lf 11476983971) (lf 104465953325118) (lf 11476983971) (lf 11476983971)) (lf 14966972615) (lf 3277089) (lf 1130494775867523092)) (node (lf 11879702699) (lf 14832853149) (lf 3342703) (lf 134702523826218))) (node (node (node (lf 85771571798148) (lf 891787498379329544) (lf 85771571798148) (lf 85771571798148)) (lf 1144019871287656606) (lf 17114718383) (lf 7084369465202851627036)) (node (node (lf 10404368998033204142098) (lf 7305766418486741418004) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 57730333745223) (lf 1126034063100707004) (lf 8486529194683838267446)) (node (node (lf 1324087980348203042) (lf 972885278631592004) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 51132995624981) (lf 3522869) (lf 1130525562327777302)) (node (lf 12953460911) (lf 1818840) (lf 3391869) (lf 138001998348358)))) (node (node (node (node (lf 548899) (lf 1130514570432561222) (lf 548899) (lf 548899)) (lf 135802102669479) (lf 1099008066820260004) (lf 1572928)) (node (node (lf 5435957261) (lf 7453151215494289850380) (lf 5435957261) (lf 5435957261)) (lf 5033746499) (lf 2056419) (lf 9150566931048665137180)) (node (node (lf 1302559) (lf 999881587628425238) (lf 1302559) (lf 1302559)) (lf 118760746287240) (lf 3514795) (lf 138001058430984)) (node (lf 26941055131685) (lf 5973385289) (lf 3293521) (lf 16443179040))) (node (node (node (lf 2483200005) (lf 7453115184498247565320) (lf 2483200005) (lf 2483200005)) (lf 136352328261814) (lf 135805726941351) (lf 116561118134336)) (node (node (lf 10403094675) (lf 999876089398689804) (lf 10403094675) (lf 10403094675)) (lf 125908377215173) (lf 974951) (lf 126456051843126)) (node (node (lf 14966841503) (lf 972867686445547556) (lf 14966841503) (lf 14966841503)) (lf 5436465223) (lf 3277077) (lf 137998104789004)) (node (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 3457381) (lf 1130496976098770982))) (node (node (node (lf 1188989885118226436) (lf 7305658325498614562824) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 4228309039) (lf 199018987405386) (lf 126458467762266)) (node (node (lf 954848892909928580) (lf 693635713455046676) (lf 954848892909928580) (lf 954848892909928580)) (lf 113263121064130) (lf 2089211) (lf 139653278580836)) (node (node (lf 15235113123) (lf 107764488405060) (lf 15235113123) (lf 15235113123)) (lf 1728595) (lf 3309863) (lf 134700107169812)) (node (lf 11745452199) (lf 1826911) (lf 3506547) (lf 1130514568553513002))) (node (node (node (lf 385041) (lf 8191264170624869285896) (lf 385041) (lf 385041)) (lf 1581121) (lf 1949932) (lf 7379562406379015110684)) (node (node (lf 981871590655615122) (lf 882786896194338836) (lf 981871590655615122) (lf 981871590655615122)) (lf 57729796874309) (lf 1720444884563640382) (lf 8486457142587358347328)) (node (node (lf 10847144912193109418018) (lf 108858631127110) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 51132995510293) (lf 3506491) (lf 1130493676758532122)) (node (lf 864788446912544912) (lf 827491) (lf 3506557) (lf 138003206307928)))) (node (node (node (node (lf 1597573) (lf 1130534361642156102) (lf 1597573) (lf 1597573)) (lf 135802505322647) (lf 1892455) (lf 1867876)) (node (node (lf 3288604689) (lf 666609717644263436) (lf 3288604689) (lf 3288604689)) (lf 15235326147) (lf 1859763) (lf 9372062967922403770396)) (node (node (lf 6375612447) (lf 855785094605422618) (lf 6375612447) (lf 6375612447)) (lf 13826089154) (lf 3293449) (lf 1130512367248523272)) (node (lf 97318390292621) (lf 14564368585) (lf 3424597) (lf 138001997414432))) (node (node (node (lf 11074084997) (lf 6124985639985762959368) (lf 11074084997) (lf 11074084997)) (lf 21072691226) (lf 1108016365720846502) (lf 139650862661696)) (node (node (lf 14161207443) (lf 7305766414088694906892) (lf 14161207443) (lf 14161207443)) (lf 954873085387358340) (lf 16712130743) (lf 126456722931776)) (node (node (lf 1297071879269629968) (lf 909818391173873702) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 6375989323) (lf 3293463) (lf 1130500272888872972)) (node (lf 4228259887) (lf 6241869909) (lf 3457383) (lf 1130511269750145062))) (node (node (node (lf 13422895236) (lf 891813890416492552) (lf 13422895236) (lf 13422895236)) (lf 106115691372703) (lf 1957999) (lf 100066027552796)) (node (node (lf 100615985488019) (lf 81370840039444) (lf 100615985488019) (lf 100615985488019)) (lf 126457663250626) (lf 2056413) (lf 8486457131592242069548)) (node (node (lf 125905692565667) (lf 111063023288394) (lf 125905692565667) (lf 125905692565667)) (lf 14698586323) (lf 3244337) (lf 1130496975025029142)) (node (lf 16040452263) (lf 14967070879) (lf 3424633) (lf 1130534359763107882))) (node (node (node (lf 647215) (lf 999873891047030792) (lf 647215) (lf 647215)) (lf 106115691421873) (lf 1933488) (lf 9150449837458353291292)) (node (node (lf 1286173) (lf 8191264177221939052564) (lf 1286173) (lf 1286173)) (lf 57729259970569) (lf 1148555360443678942) (lf 9371981933915436531796)) (node (node (lf 126455515504802) (lf 118754235842640) (lf 126455515504802) (lf 126455515504802)) (lf 121510599237829) (lf 3408193) (lf 134702523695130)) (node (lf 2523156) (lf 15369789603) (lf 1277980) (lf 16845832296)))) (node (node (node (node (lf 106663500726404) (lf 1130534361910591562) (lf 106663500726404) (lf 106663500726404)) (lf 9076653869361651925142) (lf 56631493189671) (lf 116559775957036)) (node (node (lf 11879456909) (lf 675616916899020812) (lf 11879456909) (lf 11879456909)) (lf 14161633475) (lf 2007269) (lf 119858310889516)) (node (node (lf 4228112407) (lf 104465953177632) (lf 4228112407) (lf 4228112407)) (lf 5436432453) (lf 3260685) (lf 134699302060040)) (node (lf 103915728511117) (lf 52232909840411) (lf 3359067) (lf 138004682096672))) (node (node (node (lf 13221601413) (lf 8191020976244990836744) (lf 13221601413) (lf 13221601413)) (lf 12684992669) (lf 66527500755045) (lf 136352864600136)) (node (node (lf 5704491029) (lf 972854492306014220) (lf 5704491029) (lf 5704491029)) (lf 1026937276696404100) (lf 2039929) (lf 125357748158536)) (node (node (lf 11208532131) (lf 972870984980430890) (lf 11208532131) (lf 11208532131)) (lf 7449862223) (lf 3244315) (lf 1103489670241091596)) (node (lf 7449468971) (lf 6241820701) (lf 3441003) (lf 1130525563401519142))) (node (node (node (lf 9887652997286160605188) (lf 882780299124572168) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 140200551833775) (lf 17114718439) (lf 125354795368476)) (node (node (lf 12215107735) (lf 765693307493105684) (lf 12215107735) (lf 12215107735)) (lf 40136939708425) (lf 2007229) (lf 9150449851752004452406)) (node (node (lf 1026915284114751620) (lf 891820483728162884) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698569875) (lf 3375413) (lf 1130507970141470742)) (node (lf 1369121227842879504) (lf 14967087321) (lf 3539321) (lf 134702926594110))) (node (node (node (lf 1695889) (lf 6051198665889813790732) (lf 1695889) (lf 1695889)) (lf 106115624304824) (lf 2023669) (lf 8486403079600620503068)) (node (node (lf 18143888187405) (lf 972858890352525332) (lf 18143888187405) (lf 18143888187405)) (lf 57730333745161) (lf 3162371) (lf 1130485978969063432)) (node (lf 368683) (lf 9003002017000365523092) (lf 3162439) (lf 1130514567479771162)) (node (lf 34638307581975) (lf 57731139264549) (lf 109961632350236) (lf 1130514569895690302))))) (node (node (node (node (node (lf 548869) (lf 1130514570298343492) (lf 548869) (lf 548869)) (lf 105015777091751) (lf 125909316706469) (lf 139648446742556)) (node (node (lf 1187857) (lf 7010429357724455305228) (lf 1187857) (lf 1187857)) (lf 4765294659) (lf 2023651) (lf 9371900838335818137628)) (node (node (lf 990895282651873428) (lf 7453376400973216923670) (lf 990895282651873428) (lf 990895282651873428)) (lf 118760746303684) (lf 3260675) (lf 1130496974085505032)) (node (lf 11544125602) (lf 6376022087) (lf 3178833) (lf 137999849668640))) (node (node (node (lf 4630585349) (lf 5682227753418909384712) (lf 4630585349) (lf 4630585349)) (lf 12886417590) (lf 131407143526567) (lf 125356540198966)) (node (node (lf 5570207763) (lf 101164465258508) (lf 5570207763) (lf 5570207763)) (lf 117111478853827) (lf 8121147447) (lf 109963377180726)) (node (node (lf 14966579355) (lf 122052770775072) (lf 14966579355) (lf 14966579355)) (lf 1495245659191197764) (lf 3260687) (lf 1130485979237498892)) (node (lf 8707655931444491223180) (lf 122610245066907) (lf 3375461) (lf 138001058660388))) (node (node (node (lf 1122313) (lf 891787497707929608) (lf 1122313) (lf 1122313)) (lf 8523358271) (lf 1621353597059760200) (lf 136353669906516)) (node (node (lf 954848892909928580) (lf 828747003763834900) (lf 954848892909928580) (lf 954848892909928580)) (lf 127007083520195) (lf 136905775325369) (lf 125358956118106)) (node (node (lf 12013854883) (lf 972881985465417790) (lf 12013854883) (lf 12013854883)) (lf 16040714439) (lf 3162407) (lf 134702523645972)) (node (lf 11879702695) (lf 1810645) (lf 3482023) (lf 138001058709546))) (node (node (node (lf 94567664820356) (lf 7969885227341442498568) (lf 94567664820356) (lf 94567664820356)) (lf 1144019871287591070) (lf 140203773452495) (lf 7822239228152575868956)) (node (node (lf 87421711769747) (lf 7453340371076686266388) (lf 87421711769747) (lf 87421711769747)) (lf 48933166964745) (lf 2089087) (lf 9371981917422762115126)) (node (node (lf 1324114368627269666) (lf 909835983359918150) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 51133264076869) (lf 3359031) (lf 137998776467478)) (node (lf 12953460909) (lf 1802456) (lf 3416479) (lf 134703731900490)))) (node (node (node (node (lf 1161964990027153412) (lf 138001997496390) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 105015642841255) (lf 1099004218327990436) (lf 1638472)) (node (node (lf 2214731785) (lf 666609716033650700) (lf 2214731785) (lf 2214731785)) (lf 13356277955) (lf 2056403) (lf 9371927859933582409756)) (node (node (lf 2214846491) (lf 747682203089240090) (lf 2214846491) (lf 2214846491)) (lf 1663051) (lf 3178761) (lf 1130507969201946632)) (node (lf 24741897609229) (lf 8120901717) (lf 3342673) (lf 16845832224))) (node (node (node (lf 4630683653) (lf 5534689829625983565832) (lf 4630683653) (lf 4630683653)) (lf 16644571321) (lf 131407143297191) (lf 119859653066816)) (node (node (lf 14161191059) (lf 7305649320498383061004) (lf 14161191059) (lf 14161191059)) (lf 125907571875973) (lf 7986798647) (lf 139650191573046)) (node (node (lf 999903581552459926) (lf 999889284209819684) (lf 999903581552459926) (lf 999903581552459926)) (lf 6376005711) (lf 3162391) (lf 1103472078054785036)) (node (lf 1433647) (lf 9224371956933029609626) (lf 3506533) (lf 1130500274633703462))) (node (node (node (lf 145140366835721) (lf 8781397851398063046664) (lf 145140366835721) (lf 145140366835721)) (lf 8523341879) (lf 1941733) (lf 139653278580836)) (node (node (lf 116558702747780) (lf 747678904554356756) (lf 116558702747780) (lf 116558702747780)) (lf 1035941177416278210) (lf 2056411) (lf 139654620758136)) (node (node (lf 1351717) (lf 909835988728627270) (lf 1351717) (lf 1351717)) (lf 696403) (lf 3326247) (lf 1130488178931875862)) (node (lf 12819226795) (lf 8523604059) (lf 3252619) (lf 138000118448170))) (node (node (node (lf 647185) (lf 972852292208951304) (lf 647185) (lf 647185)) (lf 35738356162593) (lf 15973843120) (lf 7822284264148849655836)) (node (node (lf 119857371906203) (lf 7453376399873705295892) (lf 119857371906203) (lf 119857371906203)) (lf 44535120437257) (lf 1720444884563509310) (lf 9371900858127027437632)) (node (node (lf 127005875298467) (lf 972886378143219782) (lf 127005875298467) (lf 127005875298467)) (lf 12544200349672429731908) (lf 3162431) (lf 1130494776270176282)) (node (lf 12282388643) (lf 843875) (lf 3359103) (lf 134705074077790)))) (node (node (node (node (lf 1335443) (lf 138002265931850) (lf 1335443) (lf 1335443)) (lf 135801968320663) (lf 61029942616135) (lf 1884262)) (node (node (lf 5436088337) (lf 8781316788803793485836) (lf 5436088337) (lf 5436088337)) (lf 13624729795) (lf 1728691) (lf 100067101294636)) (node (node (lf 2080595991) (lf 101165405372442) (lf 2080595991) (lf 2080595991)) (lf 14631420107) (lf 3326217) (lf 1130514566271811592)) (node (lf 95119232770189) (lf 16711885013) (lf 3473749) (lf 138002265882656))) (node (node (node (lf 13221568645) (lf 7305577260705321746440) (lf 13221568645) (lf 13221568645)) (lf 21072527386) (lf 1071983720075411622) (lf 116561655005256)) (node (node (lf 14161240211) (lf 7453376395475658784780) (lf 14161240211) (lf 14161240211)) (lf 1026930679425286276) (lf 17114783975) (lf 136352327729216)) (node (node (lf 1335331) (lf 8781559997477323096102) (lf 1335331) (lf 1335331)) (lf 7449731147) (lf 3326231) (lf 134702523580428)) (node (lf 7449485359) (lf 761947) (lf 3228009) (lf 1130512369261789222))) (node (node (node (lf 13422952585) (lf 101164197216264) (lf 13422952585) (lf 13422952585)) (lf 140200686117047) (lf 8523735143) (lf 105563585773596)) (node (node (lf 100066162565266) (lf 7305649324896429572116) (lf 100066162565266) (lf 100066162565266)) (lf 1646665) (lf 2056381) (lf 9150566939844758159404)) (node (node (lf 125905692565637) (lf 12348883024) (lf 125905692565637) (lf 125905692565637)) (lf 14295916739) (lf 3260721) (lf 1130500273559961622)) (node (lf 16040583343) (lf 17114587343) (lf 3449251) (lf 1130507971886301232))) (node (node (node (lf 1216014783430770704) (lf 5534689831825006821388) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106115691389105) (lf 974947) (lf 9371810766343270563868)) (node (node (lf 18143888236565) (lf 8781559987581718446100) (lf 18143888236565) (lf 18143888236565)) (lf 57730333810761) (lf 1148555360443678910) (lf 9372063008604333998182)) (node (lf 126456052433063) (lf 119311307415701) (lf 3440961) (lf 138001058578458)) (node (lf 20669825044) (lf 15504007363) (lf 94568469331996) (lf 134706147819630)))) (node (node (node (node (lf 1089541) (lf 16845176912) (lf 1089541) (lf 1089541)) (lf 9076626847213796245654) (lf 61029808136231) (lf 136350985551916)) (node (node (lf 11879456905) (lf 6125012663782550487052) (lf 11879456905) (lf 11879456905)) (lf 15235375299) (lf 2007253) (lf 125355869110316)) (node (node (lf 6375596055) (lf 12348882976) (lf 6375596055) (lf 6375596055)) (lf 5436432397) (lf 3293453) (lf 137997836943368)) (node (lf 103915460010125) (lf 12765570287955625001034) (lf 3473755) (lf 1130494776941264932))) (node (node (node (lf 11074183301) (lf 7305586267904576503816) (lf 11074183301) (lf 11074183301)) (lf 105565801250972) (lf 57731273498697) (lf 139651399532616)) (node (node (lf 10182981046450943836164) (lf 999876090070286348) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1630279) (lf 1693419988264484952) (lf 126457259802696)) (node (node (lf 11476967587) (lf 855785096081817648) (lf 11476967587) (lf 11476967587)) (lf 13893198023) (lf 3277083) (lf 1103492968776024076)) (node (lf 4228243495) (lf 761885) (lf 3457387) (lf 137999850209318))) (node (node (node (lf 95118293082253) (lf 7969876220142187741192) (lf 95118293082253) (lf 95118293082253)) (lf 140200551833759) (lf 16040911055) (lf 126454307012636)) (node (node (lf 100066162565266) (lf 909828289731313684) (lf 100066162565266) (lf 100066162565266)) (lf 48933703852103) (lf 1941725) (lf 8412670160794827784246)) (node (node (lf 125355399856260) (lf 891820485338775620) (lf 125355399856260) (lf 125355399856260)) (lf 981901281160872082) (lf 3391797) (lf 1130512368188047382)) (node (lf 11215908654132681342992) (lf 14899970264) (lf 3187075) (lf 138001461477438))) (node (node (node (lf 1433759) (lf 6124985642184786214924) (lf 1433759) (lf 1433759)) (lf 106115624304816) (lf 2007267) (lf 9150485866255372320796)) (node (node (lf 51129505521677) (lf 999880488116797460) (lf 51129505521677) (lf 51129505521677)) (lf 119310502125765) (lf 3187075) (lf 1130488177992351752)) (node (lf 385067) (lf 9003002018649834291348) (lf 3227975) (lf 137999044706330)) (node (lf 1396180759832092710) (lf 57731139018789) (lf 116558702215196) (lf 138001460625470))))) (node (node (node (node (node (lf 286739) (lf 134703328395332) (lf 286739) (lf 286739)) (lf 105015777091735) (lf 130307497435301) (lf 1409068)) (node (node (lf 1140957193) (lf 7231790286609372577804) (lf 1140957193) (lf 1140957193)) (lf 5033730115) (lf 2023635) (lf 8412697168098940895260)) (node (node (lf 990895282651873420) (lf 8191246163922941165590) (lf 990895282651873420) (lf 990895282651873420)) (lf 110514207752328) (lf 3318163) (lf 1130500272620437512)) (node (lf 11678343330) (lf 6375923735) (lf 3244369) (lf 138000118136864))) (node (node (node (lf 1409392645) (lf 630578716770140168) (lf 1409392645) (lf 1409392645)) (lf 136352328261814) (lf 127008828350631) (lf 136351656640566)) (node (node (lf 1812127763) (lf 891789696731185164) (lf 1812127763) (lf 1812127763)) (lf 125907571876035) (lf 1040503) (lf 116560447045686)) (node (node (lf 12819095703) (lf 855785095276511268) (lf 12819095703) (lf 12819095703)) (lf 1695823) (lf 3293455) (lf 1130488178260787212)) (node (lf 8707709976289488486540) (lf 122610245001371) (lf 3391845) (lf 1130507971080994852))) (node (node (node (lf 145136608681988) (lf 909801896485847048) (lf 145136608681988) (lf 145136608681988)) (lf 35738356211759) (lf 1621361843598295112) (lf 139652204838996)) (node (node (lf 116558702747794) (lf 7305604288900155785236) (lf 116558702747794) (lf 116558702747794)) (lf 127007486189767) (lf 136905708437720) (lf 136354072559706)) (node (node (lf 15235080355) (lf 104465953521726) (lf 15235080355) (lf 15235080355)) (lf 16040845519) (lf 3227943) (lf 1130507970007253012)) (node (lf 12819243183) (lf 1810589) (lf 3359091) (lf 1130507971483648042))) (node (node (node (lf 94568470151309) (lf 891787499989942280) (lf 94568470151309) (lf 94568470151309)) (lf 9371810785588483047582) (lf 1144045712428351662) (lf 8486322014807327686684)) (node (node (lf 120407060603027) (lf 855765300040679444) (lf 120407060603027) (lf 120407060603027)) (lf 57729259986953) (lf 69826438225983) (lf 9372062982216054931510)) (node (node (lf 1324114369164140578) (lf 8781560015069509140550) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 51133264076821) (lf 3359035) (lf 1130534358420930582)) (node (lf 11879686289) (lf 1859683) (lf 3441021) (lf 138002266783818)))) (node (node (node (node (lf 1204357) (lf 1130525565549002822) (lf 1204357) (lf 1204357)) (lf 100617327796375) (lf 9003074083391570215076) (lf 1736788)) (node (node (lf 3288473609) (lf 7969660049559096819724) (lf 3288473609) (lf 3288473609)) (lf 13624713411) (lf 2056371) (lf 9371972895929856196636)) (node (node (lf 2214846487) (lf 101165404782618) (lf 2214846487) (lf 2214846487)) (lf 745547) (lf 3227913) (lf 1103489669972656136)) (node (lf 97318390292645) (lf 8120901705) (lf 3375445) (lf 138001460477984))) (node (node (node (lf 9463472261) (lf 5682263782215928414216) (lf 9463472261) (lf 9463472261)) (lf 4228210715) (lf 135805189808295) (lf 125357211287616)) (node (node (lf 10403111059) (lf 855785093665898508) (lf 10403111059) (lf 10403111059)) (lf 125908377182341) (lf 17114800375) (lf 109964048269376)) (node (node (lf 10625612834976808796176) (lf 855785095410728998) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7449747535) (lf 3227927) (lf 1130494775330652172)) (node (lf 3288719403) (lf 9224362949183415074970) (lf 3539301) (lf 134702523793446))) (node (node (node (lf 9664798852) (lf 7305676339897124077576) (lf 9664798852) (lf 9664798852)) (lf 96114251527134608588390430) (lf 1941677) (lf 136354877866086)) (node (node (lf 1237015) (lf 101165002129428) (lf 1237015) (lf 1237015)) (lf 126457260597442) (lf 3113052) (lf 9150485875051465343020)) (node (node (lf 6778298403) (lf 108863999836230) (lf 6778298403) (lf 6778298403)) (lf 6107603027) (lf 3178801) (lf 137998775877654)) (node (lf 16040452267) (lf 14967070927) (lf 3375481) (lf 1130525563669954602))) (node (node (node (lf 385055) (lf 74773770665992) (lf 385055) (lf 385055)) (lf 175926223028272) (lf 15973843120) (lf 8043645193033766928412)) (node (node (lf 119857237680274) (lf 891794097059708948) (lf 119857237680274) (lf 119857237680274)) (lf 57730333745221) (lf 140204310388959) (lf 9371927879724791709760)) (node (node (lf 127005875364007) (lf 999910174930747466) (lf 127005875364007) (lf 127005875364007)) (lf 12544200349672429731860) (lf 3309887) (lf 1130496975293464602)) (node (lf 12282388627) (lf 15504023779) (lf 3383707) (lf 138003608961118)))) (node (node (node (node (lf 1597587) (lf 1130525565817438282) (lf 1597587) (lf 1597587)) (lf 7010591510958326464662) (lf 61029942616103) (lf 2031736)) (node (node (lf 5436219409) (lf 675616912067182604) (lf 5436219409) (lf 5436219409)) (lf 14161600707) (lf 9224480056518695862450) (lf 109962706092076)) (node (node (lf 4228112411) (lf 891802890870751264) (lf 4228112411) (lf 4228112411)) (lf 14631395522) (lf 3178765) (lf 137997836746760)) (node (lf 103915728511141) (lf 16711885001) (lf 3490133) (lf 16844980256))) (node (node (node (lf 10000375941) (lf 7453151213295266594824) (lf 10000375941) (lf 10000375941)) (lf 12953559213) (lf 1108012517094375590) (lf 119860189937736)) (node (node (lf 7748434236364146507923) (lf 8191246158425383026700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8412670170696942895236) (lf 17114783927) (lf 139650862661696)) (node (node (lf 2617548835) (lf 855785095679164458) (lf 2617548835) (lf 2617548835)) (lf 6375989319) (lf 3162395) (lf 138001058463756)) (node (lf 3154468903) (lf 6241869853) (lf 3309929) (lf 1130514568285077542))) (node (node (node (lf 1155085) (lf 101164197412872) (lf 1155085) (lf 1155085)) (lf 140200686117039) (lf 7449927759) (lf 116558702215196)) (node (node (lf 10604437650) (lf 8781397857995132813332) (lf 10604437650) (lf 10604437650)) (lf 44535120453701) (lf 2007277) (lf 9372062976718496792620)) (node (node (lf 94569074278532) (lf 122058139566174) (lf 94569074278532) (lf 94569074278532)) (lf 14295916691) (lf 3309873) (lf 134702523662358)) (node (lf 1450033) (lf 17114587295) (lf 3473785) (lf 1130512369932877872))) (node (node (node (lf 1302673) (lf 5682263784414951669772) (lf 1302673) (lf 1302673)) (lf 106115557171377) (lf 974931) (lf 7822320292945868685340)) (node (node (lf 18143888236557) (lf 999880487445594132) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852041) (lf 1148555360443547838) (lf 1130480481410842632)) (node (lf 1035927981531652258) (lf 9003002018649834406084) (lf 3522881) (lf 1130507970409906202)) (node (lf 20669825044) (lf 15504007331) (lf 100066027552796) (lf 1130511271360757822)))) (node (node (node (node (lf 872488965) (lf 138003608305758) (lf 872488965) (lf 872488965)) (lf 9076653869361651826838) (lf 65427854647335) (lf 109963377180726)) (node (node (lf 96766755176584) (lf 828747003226963980) (lf 96766755176584) (lf 96766755176584)) (lf 1613893) (lf 8523817079) (lf 126455380754476)) (node (node (lf 6375858207) (lf 909835981346619424) (lf 6375858207) (lf 6375858207)) (lf 5033730061) (lf 3162383) (lf 1130534357481406472)) (node (lf 130303739076749) (lf 12765561280206010400794) (lf 3490139) (lf 1130496975964553252))) (node (node (node (lf 13221666949) (lf 7453160220494521352200) (lf 13221666949) (lf 13221666949)) (lf 1564735) (lf 66527500755017) (lf 119860995244116)) (node (node (lf 117108525670547) (lf 7305586274501646270484) (lf 117108525670547) (lf 117108525670547)) (lf 5302198343) (lf 206716307161192) (lf 139651399532616)) (node (node (lf 12013838499) (lf 891817192172601406) (lf 12013838499) (lf 12013838499)) (lf 14966972619) (lf 3178785) (lf 134699570298892)) (node (lf 7449468967) (lf 1810651) (lf 3285391) (lf 1130534359494672422))) (node (node (node (lf 95118293049477) (lf 882780300735184904) (lf 95118293049477) (lf 95118293049477)) (lf 864796144030826654) (lf 16040911023) (lf 136349911810076)) (node (node (lf 1269787) (lf 101165002522644) (lf 1269787) (lf 1269787)) (lf 57729796874311) (lf 1941693) (lf 8486457137089800208438)) (node (node (lf 125355869642884) (lf 972885277557784644) (lf 125355869642884) (lf 125355869642884)) (lf 48933972369429) (lf 3424565) (lf 1130514567211335702)) (node (lf 1369129474381430800) (lf 14899970264) (lf 3219847) (lf 134703329247300))) (node (node (node (lf 1695903) (lf 6272559594774731063308) (lf 1695903) (lf 1695903)) (lf 106115624272048) (lf 2007251) (lf 8043735265026314502172)) (node (node (lf 86322065875085) (lf 891795194289324054) (lf 86322065875085) (lf 86322065875085)) (lf 110514274869385) (lf 3195139) (lf 137997836353544)) (node (lf 95669055742114) (lf 6376071239) (lf 3293511) (lf 137999044902938)) (node (lf 105015777091763) (lf 1603338648727339076) (lf 125354795368476) (lf 1130525565012131902))))))
set_option maxRecDepth 524288 in
private def p19044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42c53b85310b7e152429685dd0a1a023403f807d099629244f68047037e000c01187a902cf059c2098466954f03dc02d47a98fa606143d44a49821629dc29885bf0a921494046807f00fa132c09c81b700ea05ac20984671492115c117812b1005090e12184d509a629b40838aa582162a9453b852d0bba143429885bf0a920234085807f00fa132c4f68047036206dc0df800300461e840b38a850826119c3e94aa5811a29b4085807d13da06c40db8771150a1dba29dc5bf0a8604c2121ca6d01e60234085807f099a1db40538a770a6214bc2df85cd0a4a14ec0718243062a1eda121c10b07361eec09587b104860c4403a4aa3837206bc3ea482180fe01f42658331066a203c4108aa1885a119a54fc02505e601223dac4cd0f692a760e087d2953702340488796953309b40ef479f941a1e7a54bc4e708b1289e03e89dd02c6289c3a94a9580fa27740b18a93944e1e1a4f6ca1d0b42152c0b18007000627b250ec5130a662872508c9ef01a1204e19d881282d328440b44a91899a132c12286e093f701d44fd8132951f01d428f85dd0a9e077a546c7d503f61d52524c1b70272132c292854900ea05ac209845708ce204c41049ff8996071c52447a18f4227fc3e04207840e294a545c1c908cd061609e8184951304a406b4a87827a069a2c0c5710b012a160c98182950727040f84a818072065453fc13d02ad264603a83491322147a53ec1c908d529ee04d81ea8e6f03cc07b8a150e6d06160c78184941704ec5054a79897608a228cc08700b6012451e851894ef029c0684a758996048c0e3826494e711744e64a71848a09ba537c1c3030d29b60928a568ad317942b44a6b811a043c09780d1142e1502534c0311351299e14682ca94cb026c0cc81ea942b026c0cc8a148aeb174c2ba4a638286072c0c34a618332019252fc1c502e1297625f8a5b899e17442f285e294b3003c017810901dd286603b8a1894af134c1f04a55838a274a529c4cb04ea09822eac49f097d174e2ea85d294a3149c03a45918bca1642527c3190ff529360c387c694971fec19a88029493048c13449e1824227822f6c5ef0bda2712523c76f08921dea4c7c98f0df91b561e686d4948b06bc0d887aa8f6b0cdc19987b4948702ac4f8481b80ee206a520c1d71473134423940d5824e035250dca1b08cd2886510874d021a1d3a504c1d71411140e26687cb10ca1f2227ec1b500ea148c28185470a3e13f42a78a38940b07340c18187031204d45024a39899628e44ee4a3f8b9a151a51ec5cd0a1d28ee1358132947307e4130826b03bd28de266833506721ed63db88650f6928d60f88567046528ce049808f0dfd28c60f889c1097d288608781150ed1275e4eb81da931b11e4267898d0b8d285601c8060942328542a3457f86862882283c5450a9613f4283850d0afe2842517c52300e928b603a851f0a4613f4281850d0afa2846508804a945701d41618523145317342be4a27826a061a512c13902c9288e26683149443133426583d8943f21944074a1d808e00040684a1b864e276250cc031009d284e5098074942f17342974a158b9a148a509c525133e03422abc5070aad284600282c2941f17742964a0d804602344eac04700ea27542864a0b83a208140b8453d8b7e14f24e7c4d5099601dc4e74a0989a211ba503c4cb04ea08141304a058362132c03a89d90a4609ac28182610a8e07e40b149e993d21512501c11501a128062ee854493ff04f40c349fd8bba15ea4fdc9d50a7d27e626680ec93ef01dc0f549f58a3e13f429f813093e7026402749f18246261a4f7c5310b7e15224f6c0d1008e27ae29689e98bba14324f3c5070a952796017804e81ab081c06a49e38a9601d4283852693c313344ed415f839a060a0acc1590022057a4efc30300a5277609c816293b702bc07849d983b2275e03a854f13ab177428f481b806e0182409c4cd066e0ccc40988651035274e09d817093a30f2c1f049cf850209924e6c4d108d5272e00989c98032055a2f0c5e1099d261e26680f084c7127c4c3426184c601f413049c789960754233807f04c9167e22d84f48acf167c2b34145828a051c24b450b86de165c260850b0bb1271624f84ec937726ec2b349c383e627062e8855d8bca15724dfc5d1098114262e985090aea09ba111c4b30932088c26449bd8282006a4cec4a909d915962f785648b3f17bc2ad455f83e6133c4ce855e8b2717542c9456b8b3e168c2b5459b8bde166a4ddc5ef0b9d131e24c84c6937317542af49b783d2078c04149b58296073c0c049b38472138a0bfc1cd02fd26c60e58180935f121423e8395098d26b61a6836c9357003c00b82b2935302740274865867a0a5418c42e385c621b416f886485c7268443782e310c5269e0d8816503b626962a285dd0a9d15b62ee856c934708dc27149a185ea0b74433499f8b7e14c22d4c4cf0b5226762ea85e6828304fc0a0849693370cf4165499988d611cc0e48997868e020a4cac0ad06b9264e04e8050932317742c2498f8e2a0e6c38c4573899e09bc2f185e50ae526362f785e09317050c0bf49898ba2169e2f285a692eb10b44ba4987897e261627589838b9e26062f785ec92ff02d4075497d8922121c21b843112f7074c0b84979894a13021abc35506ae006a4bbc241046125d60a181cb02ed) (ReplayFast.packedGroup 6 0x1f8a3aac0610506298c3aa8127045e1d62395c07f00fa13343b28813101e208439547658e5e203c196880c8ebb0a0c030807f00fa1cbc408854510191d6626687f90ffe21941cd87fa8eab140c1cd87ce85070a0c4e6474380c2298c5368737948e1e02399ca6d00c2298c3b7810b0e651bbe0308a630f0e29b43b7810b09aa134c398810701ee1bbc3e7873382521d4c53b8241025d1bbe26684cb09ce0e6c346457d83722a722bdc1f902e10a0e03f84cd05060cc4195831510290a0e03f84cb00fa119c209806114c6042c266857b05061f4440e81b905c201d429185cd0afa0c54161828b10310a0e03f810b00c2298c03e84cb08ce104c2bd82e705060d243e681b914590a0e26685870b1a17342b8857d0a520b0c03a8283051606e418c87ca8af715ec400812702561d941c3881e8af715ec3c78a3900c2281c3c6457b85ce01fc265807d08ce104c39983cb02561bbc3fe87370aab0b0c2aa857a8e6f001400587be8e6728e403087330ffe281c3f7473385ce01fc265807d08ce104c39b8127070e1cca39bc07f099a1ff41a485870b9a15f416182830516293a399ca3900c229b40968a070eb11cbe2658aa08e57219440b46ef8ffe04a43ad454b8a3e01d22a4caa303661f1a2a2c2f9069114c63b784fd8272090a22bca1f102d01860308a568487278c0b2406180c204a43a8812b0eb61d3c24784830442090c0ca851d037a0234085807f08ae152c2d0852700ea0c44511875e88af06f412081628487018409487510a3a29b43a6812b0eb606f43a7808d021601fc03e84cd0996090c0b2841308ae119c3aa8767083a1d74432875f066a01d428f85dd0a2e13f222bc51d0e9e023408585310ece115c377451d80fa04d409c81870ea5090e030812902561d6c536874d0ea21d3c0468243037a15142ee854f0a3a077c546451d82520184536874d02561d6c2a585a10a3a13f627e822f0ea513f653681290e9a1d3c046807d03062a140c4876b0e49090e0de810b00fe01f42668a270a9616842938075045e1d4c0c3801906321d7c194876080c30184121854909f90afe0fd82be89fb13f4030878e8ddf06fc0478a8e8a6306c403f807d0996119c2098165134a077a27ec0610e5e1e64377824314da1da429884fd036206dc3c4878703ca057a27ec10b00fe01f4265878d04ea1e2404784fd0f36119c20981df0aa617342a38165144a2a4a27ec7890676281427e87868ddf018453686ef0e5e1cac3b4472f82561e3a395c0610dde1e6413585310f1d17262f285c908f114c6121806100fa132c13081f90e5e1e5429881b1036e1e243c38a850e560c743cb472f899a21941c387928ddf090c030854994da15243b446d989960914356454983f606f4298c10b14ee14c42df8549152915562ee85850691090e0308784832b09045484167899a132c36c824d0ddd01860ca806102ce0234085807f00fa122c24184cb139a119c3de84370a0201340238a9f05aa0bec00e80210f661ee43a1828d06ea0aca0b3c12b02ce090c39785410a8617342df850f0a8e1554046807f00fa013416a87330f421f640db8a25070e104c16887d68e6702340d881de8e5f042c296c08d0265090e046810b0a59059e0b381f9025602340858a530fde090c3d2852d8ee2140628785cd0a8204ca121ca6d0eea0234085807f030a1cdc3e289f5036e01d41998a230fcd0656030808d14da042c1218195149214043bb87d5014e29dc535852d01e603dc2ee87b50e7214340248a1500461e9a280c10b0486065404682bf837a27b2125c1e504f906561218a6d00c2023403e876d0f62029c15f8a6b032a1cba121ca6d00c2023403e82430eda1ec415f872f0496065607980f50e86206c0ca822f0f5506560c48a85032a1eb43ce81b303b3008c0ec8047147a154a125c2bf0e5e29b43b68061011a042c03e812f0a86092c11785bf0f5615540c18a85031207643d642bf94da1db4030808d021601f407b812f0a8608bc2df87ab0a36060c0c4801f00b5090e536808d021601fc03e84d509a607ec3bb8747014e090c0798105020e1ea4097803704fa15042a18a850b9a16fc3e385010a1e14940db80750e66012400682d5057e0a0c16587f88e6701dc0118a610f4d090e0fd824280c3132c135806103f2098439981fb0f52090a3dfca6d0eee029c046807f09a61334024850d0bba13ec006828306321fec1f2828705161fdc3fc87bb85fa0b2a121c7b5048601dc00e801f00c61ce2121ca6d0eee023408580490a1e17342a082428e8f01f409a81391499090e098807701ea03dc3a382430e711ea626581f904c207ec046810b01e604c42a085cd0a1e1ea43dac7fd05aa01fc17082ed0ff2299c3fb47a9811a0132399c26b099601840fc826104821ec2121c03700c5018604680cf14da042c12181670eda29dc29685310bba16fc28685250e6601d4030879d0ee3008c0234061811a01dc023801d003e1cbc50a80610f5a0654522476b803e2a9a399c07f00fa1334247848b0906132c51b87b50f7e1eec233812b04421ec454883110f6e219421b4167811a29b40858a490e661dc40b3876b030a1dbc0db89ec82cf0234536810b00fe01f4265813713da28740df85a10f02152c0b3473382162924552808d14ee14b42ee850d0f521ccc00f8046949302340d889ec8f53)) (q (ReplayFast.packedGroup 6 0x4ac1f0402980ea120c2478029043a049c281402983f204bc03a81c7099609d4132812b00ee081c5108167030a15f40af8a6f0312004402780610dfa1bfc4c787010dee029c01480f70112016c07185170bba14da0b3c075038e132c13a826500ee081c510816703d6279426a84d108ae06a20b3c0610e061c140db84490a461c7a097c075038e132c13a8265025601fc1038a210ea21d3c28e8763066604bc03a8207038e132c13a826502561d343ba874f03ae08fc26a84d3099a15f4083872501ee19bc1908572825f132c3a98767036e119c3b08413012a278c0b5407582ce01d4334870a80eb059c030870d02ce018439785470dc2298c2a481670cd22784030870714661bec37f811b04da01d40928719066627ea03ac061099a132c4fc80f3025e150c2df852500ea0c9c19983d90e311c36334870c8e5f19a438a46e182ce27842478483044213542a3827d044919a639786e109aa134c02789f300ee19a2397c0ab1432261a38bc0a301a1151e0b385470e5d198e0088077009d151e0b387170a8d195600b82b88a8f151c0b380610e2a195438f806114c61124382465580c21bfc08881c514c6133426586550cc6104c233817300fe0054078470b80c21c2a2a3c1670a8e1cbe03087170e19151e0b389e1091e120c11085470e2f26a4370c03109aa134c2668a588cd304244fc454793c2018426684cb0e061c5437f86fb037a04440fd85230e3e112438281c3030e00544c3830f024a1b8427387188a4701840e487170f360ca403a85230b9a151c334816b026a04e40c387048cd3072403084cb0826119c1a2871d08321c4a0b3c6690ef6059c53187370caa1de419887770ede06e43be877f05be1da4088809513211c9e09d815c82b704ec0ad46d980ee01ec1ec46699472273452b8167038a132c1a3865508ce104c33487fb0f261ff43c787f910020a2c16f85548cd3059c32a8a63022e19a43e588150f2a202c40c81b906560b7c4c8466982ce195453184cb038a295c1a384670826045c331822f013a298c3e6831d0f31198e03087050f361c5c389871d03720ca414582df145519561a2872e8a6300cc028416782ce28e228fc52500e9060e01789f282cf140c0b387770ef6060c39b857d0e4e0c743be41838eda06f43bd810b00fe01f426584670efa104c19481830afa061c393813502f1060e3bd877d065201f403f84cb08ce104c3b680610dfa042c28f808b03061c9a28fc1bd0a6105e6045824282cf27340b387fb0ffa147c0bc831d0e71147e0b387fb0ffa0ca4281807d00fe132c23384130f621d1c085878d0f1e090a22bc0331351060e01789a882cf27343348503021601fc03e848f0906132c233841302ce1edc40c81bd08ae08843af80a703f6060c09c8a1102d5060e3e5818303ca1b643514457902a0af4085807f02521e5422b80750a3e17742c2834905aa0bac533880482cf140c03e807700c21354269848f09061e1411087310afa060c0c381e50022041c0b38655009e1c0a32ac1fb0e9e1c9407b82410ca9059e0b380e10cc51cc62818731045e01dc03089e50e091cc611787cd063a1cc23c2c5030252295a334c50300fe1e12331c4cb0cd20914331457f8022013a281c9cd0f0e140c269857f07c11e5640a80950f291e3e3fe80950f1d1e6e03086ff012a1c5a3ccc9e50e611e363c681b9036e1ec23c6c78d0f8d14ae2df852a8f2f29d44ff8275043914be29780748f270c9c198872f0ff114be29185cd0a5e15ec06847678f261d9a2a4caa30a921f023c9c4490ea51e360de87aa832b27f42864167832a059a3c4c34707c11e1e1a38a568f0b140c4e6416982d201d23c0c1b713b91dae1de898c8ecb070c0414457899a0cb419484568ebb01d428f85dd0a1a012c00182428e87079c04147398e7215f43e3406194ae133426580610e860f623adc21104d11d6604d87328eab133418c474394ae0d1c4e64733838a020a281c48b0906132c281472f83a61cba280c5010099140e0e485028e5707ec4f646ef868e0f622bec1c31509149e03a85270b42170422c453986520a2c290c2e105850a0e14180748a0710dc23342838a4628f4025406195360184536807f00fa133414185030ef2219439787428a071d541418061021601fc03e84cd0e5604ac094857d0eba1bbc3b588650a061ccc29c85df0a421e1403a473381c6029c117875a8a0701f403f8061050604ac2be8a630216140c39980748ddf03cc377875d05061cac09584cd0eb21d94432822f08921fea377c75d00fa01fc03082830e5604ac2be8a630a061bba3aec07d00fe0184395872f0ed51cae39589cc8eb308bc401472b80c20a0c395810b00fe01f43ae87590b1a049c2b8857d0a5314a403a47758ec60e6c3af47558506018403f807d099a1d54095857d0eea1e043b588650e5e1e161178a4a8ed704ac141806114c61daa3c0ca630f921cbc281457d8afa06e40dd87f90e5e200a2beca630f8e1f24397857c8eeb042c03a875501c21ccc28f85dd0a7e04ac085822f02621e3a399c5230b9a14bc28f85dd0a7e04ac0308a630f8e1ccc3c3476b8f921d9611787f88a07140c19a87d28ddf0184531810b00ea148c2e6852f0a3e177429f828314721f1c28187870fa61bbc50a879e8eab1d544e6875994720184536812d140e0a0c03f807d0e5e) (q (ReplayFast.packedGroup 6 0x28362268812940f05ec4bb4a058ac607da501c4a30981270e4e184be93ff0f2c1ef42e585ca0b9c170897293f706dc512496d8bda17524b4c10f026500a6014852486df0ecc1b7415f82be1dc2488c91105ee0be44b6491192d20bec4b542d985b2216a21cc3ef081510d621c848508692286450891101f2229a450c0fb01ea22824e2ca0f01a11e5624d8794908709144e248318aba07c2413c8251062208c07b882e904b209441380f91085209607d80f5104906560058003032927e6226840893eb08dc0f2828093e7114427149ef8ee214340b0854a8ab7156c0f849e98ffe07c24f2c5770be1278e27183c9056527861f784368e9b136c3a649df809e00440b845078a0e05924eec12101ad273e1e18108935304dc4d2c1bf02c925fe017897e934300d44ef475b83a21d6a4cdc07b00f213c423344f5896e13d24cbc3a501e1264e08e8a50931f0e9c432498d836e05aa4c3c03f056a0ae41ba830892ff0264028491386820a74189459d8b7a1672467c5ff01761902462c5d10b4e0ffa454c4af098d211e22d84b509e520ae25084bc904300c4029481f87d60ffa40ec4770ef1206e1e383e0903312dc12a84f6902f0a8422083fe902b137c26e81070e031c04082481387de10223c3c40b081201043c34811854e0ab400d4655801e1952034c03b00d1203e11f856f896a15ba406c4b1099111e623c880b8b2e0db2402c8cf118a03dc441480383e6158c2ed84c090030e4c1bb47ff8b5615823fec3350a4d1fee1f584008ff30c3c1ce436f869e0dba3fbc1f30fdf158c2cc474d8e9a06a22e3c5c70b560ffa28bc3310a2d1f9e3f389128ef31de42cf44cf899e0db23f3c8af01ee246a3f1c1cb028605ca35dc2f307fa1aea0a5c1c50fad05260a4814b092d1f660d78a508faf04ec0b947d58666152a3e9c1bd023e28ba3e8c12301d11f3e1a282d08bdb17b42e747cd931212fa3e5c3eb08051f2618e87c78636221a3e2ca5b12f11f0601e80c88f7f071c0f540bd805a02f23dec1cd01051eee05180a710ed1ee6020801a8f6f0fd43dac4b9092d1ece040807b02e6004402847b1824202bc06e4799867a1e623d6c123039a097a3d5c09b00c91ea61268979130613b22d8c1c704d116962d885a48f4f0f1427147a5878a0dda3d0c4b30991033605580e8818f033400780c68f3f1244204479d879e0c4a3cdc3950f091e6614a82cc8f2f11342394795889a138a3c9c499057708ec22784e285630ac400982ba8f1f122c271478d80761e1e14782b2899f165c267478587820d4c1bc477f86a60dea3bec2ab06f9164e2c9836c85231244205840900820a44159450b871a142a3bdc29f06ed1de62c9836e8eef127c260477587e60fc400d476f86a60ea23a1c1e10e851db623180828ed315d4138476794b612f22c1c5830b391d8e0f2846e8ec3296c260475f945228ba3a9c3350a951d4600781568e9f0a343dd45c38076018a28bc28b05ce065616181950095016e013808900b6170c507851680b703ec02d474d893605723a3c3c702111ce639c8847010e22a239cc08d011220aa39bc121015e03a2398c3a512fd1cbe08d81fb01a103b607480ed016a0ea2392c03b00c91c7e23484e28e3b13c41324423884610a424b471989be11aa14cc3c909c50a5e14c8297092d045e0fd811713de058a38bc29305651c5623084f28e2704dc3b889e902c51c4609380828e1b09dc271470780921c1628a87038b1a0d22380c03700c91bfe0e481ea8dfb0fa420146fb813600e453046e182561b8237cc04105651bde0b2800b05851b860ea8996833f0d0c165419d833e0674271452b851a0aca1b4c4df08e502f61b480bc801b14ac006466f851a0b4a334c55703bd156e282855a8bdf0a1416145eb805e018a0d2c345010506860d284df034117a611c81048bcf13c40ea82668a77049c06d451b80b614ec28d45e582be011a149c2930522125a2f1c04713d615f22efc0a901ad087e2cf89b903e1085e10b8489043d177619d8a968b9b043c50645cb865a0d222e2c1b31531170e08787168a430cac29045c1807a055a2dfc079139d16d617b89a08b4717942e545798b9a16d22a5c5dd0a9513ee2ee84fa8aef15e42bb45638af2158a2cbc5a30b2d16f62e285bc8b6717142d945838b8a160a2d5c5c50b5514162f785048b6317bc2d845718ae2170a2dcc5710b7116362b8858c8b4316842e045b78b4216da2a1c5bf0a8513fe2ef84fe899f17ac26745cb8bc6133a2e3c5e9099d167e2f384ce88f3172c23c45058b8e11e2006c505001913fe27f800c89f713ec006457d814e280a2b7c4cb0b3d102e24d840a89f3132c27c44f5899613d2279c4cb09e513de26584f686f312741bc43ab899a0eaa1d6c4cd07590ebe26683ae875313341d4440989361022208c49b0821103624d840c881f126c207437d893a0df21bbc49d06ed0dee24e837a899312642644029861a00a22a4c4b1098d151e14a899a8a6f00cc4c9406180c21c62292c0610e29148e03087128a3b0184388450f80c21c1a281c0610e091406030870289ab018437f448380c21bea190c0610df1081e03086fc82cf018438e410385ee1402080c10309c2040208bc11703f629da0afc50f0b9a1504098412f943a16842b7402980ea123c241802913c21e5a014c02909a601d40e384cb04d2) (ReplayFast.packedGroup 6 0x67411c826b12fe113424d803915020f1c58281dd09aa1c2c2818a0d005a03fc103810d04521f0400a815703120794287827d035e28cc5048251143507763c68239089a126c271870b144601d2016ca81007208e4135844d0936138c266851d0e16140c190802d15e2055c0c481e50ec6143c03a8525035e282c1438501020a28cc4f881dd014213fc2a84af184720414539c019002a133407889f100fe1d563aa80748f571234271435b83a205ca0cec7ab033a11341ad803902ae0fcc20449c783aa119a373c2410dcd1eae0ce8a0d089a126c11d87ab078e2c1424584cd081e0c5c0cc89c708dd0d6e0ce8ada81cf0f0c1ad80e70f3a0f0c1d580e700351eae22683f10812067601d844d09361eac21c83c7163208ec02e815303320674578846d14e60aa422f801b010602fc0724af18f1a126c11d819d135601d44f88af0963712e458684968db7091436d4b1988e629f453d4b17849a1a8e12286a2962b0874589c0b3092d2c463618a250d91278e03c807704c91eae01d89e30f561e5a429c2df05f2214a372c6e50ec12c360f68b10938f271c2714abf80f201ec23349e393c606645868abf15a52c460f7801a961b278c0cc823b089a126c586484190820e1c4334b0f83a605ca586cb0508da271e4e38074930b127c4c244e9893e13a236dc24d0db5278e01d89e281cb039408249e38476113424d840b09160fc44f14631960218c2585c3c906ae006c05f8378961300fc0644b0787860ea256ac22d15a92c161e384e296070dac3144b01871a18aa1acc35906250e2e1c58644869712941a54aff871a186a1c5c38b0c752bf61848a97009d205e1f58816958f0544563479d8f3a0eba57dc3eb089526761e5899c93d30f2c40d45098a1225e2112c225099126fe1cb83e48f9712cc555477b89622aaa2f6c3d509f115864db82808ab727a420043f787ea0fda201c49f0bd90d2e0a8855b0696054425281f10ac2158c2d585db08061dec260458388b611aa1b2c4a5137d07de0fb836506ce1f2a192c58306492be60a886a08ff705444f487fa8b3b16742254af788e62bd622b830695e70a5c1694af1820a041c577c03701912bb62048aeb8082055a4c2c98509812ab622983cb15592ba619f831495cf204420449c9808227241594ae5827610da571c33f06252b86230846a95bf113421c4add853e2b6e22684108f6b004400c82b28bb3126c1f787b48b2f165c2ec4ad9894a128436f4ad7859610d2372c49f094a12843724ad581ae085a569c28f06252b361a58acc95a305b4567c43708660d141654acd95220dea565c3ef08192b261478316958f2a0c2ea4ac5838a11b2561c151043d1abe22086ae9583054434d4989931212f2551c44d15452afe1a08470943f113450f4abd889a11aa3b1c44d062a0c5c1a08763143d2aee2cf89b903e207cc0a888ce9017142425f47cd8f9a207a2d6c81f101616b2529ca5308d52ae6227846a956f12843b049bf8b9226fa53aca7506292ad61c3889095671fdc1b84ab181761f2e50287ca895b12b42824a6f87da11545374a7d94fa11ca545ca8b08e52abe25c821c86d72a0c4bc41f7898217442d3855d0f960dac0fb4aad895e13ca551ca1f15452aae1cb84c6953f128454f4aa988a62a9e0eb8470954b10e421a847105ca2952551caa30625287e00c8013143d2a8e040807b1545299e0c081c314cd2a8e0f58a74943f0a741478a1e8cdb0ef43364a05940a16ba4e0c9c109792a86147801a953f10ec25f4a9d896e13da3bcc0bb0ef1133e15184ce95370a5454cc33d06252a5e182803506111dee1c4877a8ad709043b442358ad608d254ac12304c92a4e00b801301912a4605c81f2895308b43d14249895209242754a8587da12842e48a84951f09142ea8a8d937608c2542c5d1097d29de1f784b1086116d605d860485c70b8c2da450b869a142a53ac34108dd159e11a856703e117b62f684c094df0b04210450b8176128c2854a6d8ac607ca3b4c76912f129ae2d185d10ba928d61228a3494cf073c23645bb895e13da2c9c34d0b2616ea530c49f0ec1296e52d84c28fd3128c3b047a9844e1fa22f2c08d0bc9146e25487a88113022428d41038122040a2f5c0910bd5231621d88c48e9b135c3a64117837a045a16cc2e705b1172e04a85ca8b8b024c2e24519803e1462400c3c5100128860928a208eb7049c3ad49dd815e27724cec2491339179e09585e68b7f026c2df40b5824a02d2398c1250e61296618a831306a60a3c1bd4a5389ba0f82527c3430e9d29361c983dc94970d4c3d24a4984aa13d2523c1c502e920ae00a800f02b917662ec882a8a0f125410e4195832a141a4c6c1391319032e01e80ca948b0a8c3e54997878a0de237ac4ab0946129c37a43b7877218fc1db85fc92230b844ad42e589720fbc21842e385ca0b8a2dac2e510de16d443842e585ca244205ac0b5132d17ae17b8348813302642f54a37877e0d4c1d543f787ee006a4d8c14313610aee1e382ba9457004c16548c589420fa446284be934b10744d24a2785aa0e62512c3b3069e0db2511c27508e513a62748983098128861d380ea943f055c2074a1188b209d45084a198e16138a50ac11d01a1256e4ad82ed05e625aa27fc13909fd2846272826692bb12441bd486385d6218a16cc2df05b1256e4ad82f912b9)))) (q (q (ReplayFast.packedGroup 6 0x7e43fa81bb1425045e05b80a90eae02ac3b9849b10561e8c403801509b211fc0f080e502561fb41d5878b011a0adc3ef8117050e143409b8a0f0f5e15f40fc8a5e856f126c24e8654850f201c05b80a9093620ac3d1878b011a1d5c01180a1022e143427d8387050e1f8443287e4822f0ac410540e58eae11ec240821b0fb605c43d78137022d02de00a84d908f6120426d849908fe079c0f081e5045a2de449980b70eae0adc04180e50246086c3ed81710bee07ec3d742b7900e079424c822d093620ac3d18017001e12745bd82b70fbe1aec3f84933893207941168b79015e1dcc3c5893301ea17ca5bdc807008a005c007849b093a113c5bd82b9060d2dee1a2846a8f5312643d44b79893208b43a24b778c1e02ec2f94807801e079c0f2870e8e370d1416947098932089c384470f809e2dca158c71b0e1e0b5424d849d0562201a38dc49903ca08b438d82f30fe12dd619d85cc8e37079438d8b73893208b4384474d8032004c3a64809845a1e2a38dc2d516d51c3e16a870f05d60bb45b5871a8e1f0b5424d849d05620b5440482f916d61c3a5b8c2e711452dbe080823c96db0b8416b885e96d7027402a4b4f807e02a406449bb81762d3a4bbc979137625da5b4c39307c91e7e155879f10011df61e283930ef92d9e1c989968b3b0c3c2ce839c92b7122424984309147007c22388ef0b7316e428a48a185ce256a434c41910d103e607c88a281ef228407b4b6590f60ff44434b63877e0eba5b0ca2905852d7e1e48239164129b61de85a28b5f207c53685ae9313262440f4b5d8996138a5adc2a3103d17de24e8621017617da518c4a514612d6622f846c96af12e41104b559676291c2364b4f8776157a14cc49d04760a6258ac25d01ad0a6e14d83a3063125c610c821d024e2c5406b496782a2156a15ac2b907260ad249ac4dd09be041a498c49d099a0f04271489f849a08c23fcc3510ff120be498882f113d02b605580ad075524ce26d84d9020924c607d889e913b03ec07a889c921f24fc20c892e91df021c02548cd839e061a1ffc2a107fd230e1ca84c6918323044998965083a25c2460c8c11262105449a48c18832105c4b340f781ee2222452c8a510f903de46880f7118d229646180f71199227e45280f5113d20be07c890e8417008c024418182ea05cc105814480af015c1ba86ce829308e408340fd8292060202bc0fd00ae286c2f946cf878a0f92190c8c111fa0e1c47740fd969e0f1424e83e507260e541ba80fd064220bc22780590d9d20be24e83c5169e0f941c9839506ea03f419083e1149e03ec07b80f3105e04945aa845116992d561e283e5072a03f45a9432181f60c844d18b5380b2187207ec3c507ca0e2407e4b4d81d223260078b4c81fb03f43f4482f918e2324170882e96a3155c2e24b4f878a00d41f2839300a52d3600b82b4969706bc0ef4b49806605740ab845108112d1e0a181cb02e12d164e9803300f2013a5a1c03101912d0619e829505a51d7e3af82c30016090a59fc28f15c52cf61df83d107552cee0e9817496730f3c1ee455b946211d42ad4b3787de2b7c50689cb166b0104567816d02ad29361e28a4c966712441d583af053a2b8a598c4e107c1092e11b824a965f0ef452d408f811e012a401c4a310050b6e16d896093670f244d9437187760dc2596c55d0a0a168c1d88acc965712e42808493044125764ae840e96531134593c2ab10252c960e78149030d2c8e2168b0e9643132c3ca415388a2054a2eec1c10bb9057e046815e963f0bb40128048963b0ed42cf4a8b877e2a2a062c03f1356031258cc9ab16112c1e1ef83c5078e031a578c44d0b052bb605d81f295af137c2374aa3807e0aca3b6c4610ed91c561ea871484af096412b808295170f441f04a81951611aa539c03b007e0402520c487091202da519c3f105521022511c493090a086a50fc42b092d286e11c8746943304ac1324501897210da0a9c3f302a6102a103c45f030d00b6280822d040e08ec016844d09360f1c50d815500a62862378c1ef01e11b9e37386f0943711344fb8a0987e6143a4fbc1a9035607840c349f1878e0f92103c20713930f1c3dfc38907c913fe3ce8a36840f11344f88439029a283402083ef078e140455189c902ae0aa409d8acf090e12e41038b07075e0f2c1e780df15ae114c27f84e91605081e28089f1141a113424d802d078e081c38c845d0f7d081e1038b0493e314044f1c44d08d6147423947bf889a11cc2b387be92ff0f2c51b47bf87b20f823c6c24504651d4601980528dff287c18945038102140a2e0c44d141a272421c45bf806a014a2b3c07d13ed15464f187be8a3b2afc37f450f889a102a281c07b03d51406016844d093608e41e38b05020e04242808a430495140624d823909c6122c103840f0472041c0848a730b8104fe249813f15d913fe30e817b0acd135600a875084a301042044207820e042453980ab148600fc550807483bb0c5c1f8828f081d06760f281aa81ff08a44fa402d833a08e44bf844d093600b41e484e30916133407f840f00761d8c03a81dd04ea290428741dd93ea16fc03240ff833a126c2268239005a0f2427180ff040e16fc0ee4207833a09d43cb41dd807227d403240ff8936113411c83c909c613343b18074805b11340168adb00760acc1f8840a805b) (ReplayFast.packedGroup 6 0x15f443b40a790460234442810b00fa22040d9826d014e07e43348a1c814f208c442826d036602344e9887b03b206240c5898b10fd01ae411808d110a042c03e806b014e21dc092889109ce15ec440812f0b8a07e42a989d3147a1dc443d457b904602340538877024a01ac448833b0bba07e452a857a8bbb2214448833b011a042c50e85a10bba104c0a5857b8b9a21ea097c08d04da04bc127442f80fa10b43eb40a780d6042c41180a71112105419c82e71459029e06780df025a01ac03f88230e461c840538019027621ec169842f0b9a051419a829b1115029e0358741014e042c03e852e80d701f4411806b037607040da887f110a22040a18127024621d443b818510f6008c2bd85e28f231ef443f84490f172a6c4454091864e223417c8091069118ce095887916ea2242105c14310fe04ec43d820b085a17ac31988888417050c43f813b10f6006438d8889070e2244370820b013d1e0e0a1887f027621ec00c81bb112a1d743708891070e22243b9c42d0e351d760dd8895035e22042f5820a860b2d1c43f402f813a07140b9804f10ea21e43828013006a220c1028885110e02740e28055005e0c04444805b15c62ad2017c88d10f2224c4478305085a0b1c44a808307c60cbc092802f10ed15c60b8801501b1116616a82f3059a0a3444341cb839621fc0e2888103a622540d6808100fa025c19785290ae2116422484e509ce222c44883d9074e1d5e11788768e0b043c088870390ea084444245eb885a2224042807b00ee01e42f588230e5a223443c8881065606bc0c5870313ad17ae21688891126021401182e70096143444685eb06560cbc444842d112917ae43c888d010a01dc50789fd0046104c39187210bd6222417085210c52002428885430e0a01bc0dc81bb110a2254212842b01ba21d41c380d1112207e451d85e681bb084406e871381622c4a382c5cd0a9621d4086811110ee221410887b08bd7223403d802311260be43148413029a144c28a85b70b1a224c17c84450bd62d943a7888e841722343ab8085013a208c44688790e2621f403c820b11121d740b9420b813a208c446808505c21c14105475d803201ec169475786520cac4458b4111111c4e08781b70e26173415f81f9065a0cbc4418885112222543a6c2750bcd1d2e1c386ba8e93075c39d809e8e8b0cb44c84741865e223239fcb6307b11cf64418a0b10f51cee04e83010e6b11cc26e83e48e5b0274041472b874e276a394c1b9145d1c3e14987b88e13220c10488748e07043c086887513ba21da373c2d7110e00d416a80528db7106444942dd823a046416e88748d77037443a46a3865e22520d0c13b10f615fc0a3c147028621fc0a6807b013a22040d0818b0d460bfc449840d16ca1a72351c019059518ce3708ab48c530244025461b812e0d222fbc18b03b517d610488828b1308144414559910a171443c45558126044c26d43a186562232109c09310f103f607e887f0892263c44540fd868604ac3918721039a1ef405a8879021e21d44ed87370f620e84109805d01f91466089887889f7043443c44db882e13660d8824313ae04d409c818902fe21fa072c41701c912a643c809f02221b84442447f8e5621d223dc00b11250ff63f1887e82b709b4442400b882a0b7c04b832b0aaa025c16f832b0016161c1a4400b850a221c0058005036a025c1fe81db0312105416f8a3d147e15e40258165088a208c43e83f9006a056c43d818b136221fa1fec2df012e0cac3818558863f0ce4489889485bb1ec443b405d8476017408442b9905e2012158c2b1048218ca158c6a30c51081e36d86e6833316d432340cb8c3602ec2fa40b78f9223aa02dc05b11e20c7c446405b86460c6c445402f812a0bd41a485870b0a162450b854b0a8615f41238968804f12640f2822d0f16032c05b849d03ca00bc0fc87091686079424c802f03f2089c3a2818900b61cd405b802705621d5a013c0fb004e043c044405b83ca00bc0fc80cb033100be06581e516e6016c15c81e50196136c0f381e1089e1c3c008802f02e606a4103846a857300cc15c42b7868a0ada15cc49b0e4d0ade591842d00320b4a02dc05b016e0ac626c8a8907c1064e19582dd0691016e0c9849903ca08b402d428780260b3202dc0cb016e11ec240849d03ca062410e87090e6a1d5c02d8b430e89064e065847b090207940c9821d0333060c38441938932079411640cb8932079411680ca822f004403140cb89b20f9424e80b7022e2bbc0f284990f162de406584d903ce0f845448757021e289c046849b093a082c2888543026203cc46785c30fbe0ff43f8411783ca045c15881e5031214640798499093a08b40638b7901f61e2a08bc499045a1cd2065c1e103ca032c04680870f06299439440cb8562045c05b849d03ca06240cc8193050e1e4439d851901e603ec0658748850f063c3a6849b093a010415c4117822e06660f2819903271264254411783ca045c01281930e7e1cb4176818f0e9a012428a858d0b961d04571831b0e79064e05b81e503120ac424c84a9093a146407980fb01960c8c3a5411789322022072c1bf0eb902de24c81e5045a201c05b808d0f1502de08b8743064e02dc054875701561dcc08a849b10561e8c050801509b2136c24e81e103ca0394063810703261f0c132825f08c2)) (q (ReplayFast.packedGroup 6 0x1194442820b10fa02bc43b80b3005e005c169841302321cfc44841df81622254105887d083a0ff2058c1df01c6119444280b30162005c3918721138e104c211888907fa0c4c44543fd800e038c041808508ca2214105887d015e21dc0178331073713ec0b481f90a75046608c8169070b07e413441df800e038c041808508ca2214105887d015e21dc0178017002a13c444881190626222c19987d514a2153c4f3818710fe1e040fc825f04d626dc0ef888081c70ff443f80e311120cf41a2888b08922252071c88d041621f42b683fd10fe04e419380af10ee00bc0508521112a0d1c1a08891111604641cd851f048614f420d841f01c60e143b5452182720c9c0578877005e003c4d2841d0a9a13f42c081190a422244145833f11151486193807b0586148441182d500a115c6196888c8adb093c44644a9830e21fa232c0af10ee10a600a8187042b08bc43f420b8bea082a06dc00701b5084600b8772841700540b8402f885206b400a8171085200bc44a81c1041500be2548345068e222444885dd002a10a40d6846502ee1c8c39080b3042a08444428b25005d151e17086e7104511962548465068e22441a28889085206b400a818710fe06e4442875b0bb912a621481ad002a001c041818710fe06e444281730bd61cf2222c425143d10a643e81b710fe06b41fec015030d06f606b887482d7044c3a24091882e06fc0b2854d0b1a0242067c015000e1aec2098019019e21f40a1887f08922a6444540cf809206fc197824f026a001c5178a51147e16840b581fb110622140e38a108093043c43c402f837221fa004c11b147a093c394887f0a1a27f406780090a9606f40d9887d110200bc41187e3082610b42908888805f050c0178b46800b046c1278001000a143451e89fd141e03440048429112a0adc444832b0a421ca420983fc800b093c02482f91125000608d824f000a000401180d110f614d450b814b0b02104c2908889085a2254214c32f038228ba1d1c00701ad0a164448285082a224a142c889050a0cac16a831b858628a42c385ca859b221c444828506560b541278007067e0b3444a8879060e027439687330eca071c43e887f110a10740888b610e510b3619f800703920afe396830682b7093c0ad81931111056e16a81030b962242081c29505aa0e2439187210616186c19788951226219408183a310f61c6c21481411691040e0eb815b0952040a0adc893029a0b5417f888716ca056c44287490dc1056e2e285530af2111420982be8207075c411809f0dc2056c081429b868a001c0d0c1c90e59067e0d88093026e05944f3819f11220cb44c9419f8a8e293c0b040a78316275a035c19f052a0a3418d4055800e06b40da872d1101001e0358823000e0b5402a888900fe01dc2bf406b800e223402a888900fe0bdc176829b111d001e446800700aa2224194878a800f001c4428127025621d4448806b0702223a035c1a1104601543348888800f223412780a700d621f408581bd000e21d409487451121001e035887d111a093c08581bd145e28fc0fd816b000e284a0d0c879111a093c0d08891009a14542c685ca849f025443c40a78826015444480a71046093c17f888700aa222415fcb4100b5093e02a888900fe0b42053c41300aa2224446807f014e093c1668799051a05863e4888a814f01ac43e81bd02c2221415f80a6849f15b4447824f112515b602a888902160bf4443802505050156446806b10fa042c2b68875024e04a4442889110f206f404a805510460b843a2405580aa22342b68875021601ac43e8879012a049c44281bd0252224416a87448adb2234195806b10fa042c43c8095070e22440958125110a1eec0de81fb1425015603b8054885f023443c42bf93d6013214dc74f110d093e035887d0342224417d804d147a1f4c4428127070221d20d0c06b10fa042c094812b10ea04be15f8884814f049c091812f10e901ae035807d0ae2220a035c0a700d60a6c444406b8afa01ac03e81a102e600bc25c84271102220c44a81b510f2024c0fc810b0e461c841028201110a125c13685c50a9e15b43a9824f1116139c44883a310c90a6e2be81f910f201ac44a88750cc600bc44080930536082e2c4888480d701ac03b8011009e029e43c8875085e2254035820b014d10be411808d02161d0421787a30002008c509887b036a06ec44087af830a21fa3d1c10b011a10bc2f189d510ee070409188848cd301fc03b83010aff28ac028457d80ee01f44ef406b80fa05cc4498b23111205c403b857d0afe01ac319c8910bea17761c3887480d704a4095887500d621e22bfc893009e26840198acb16ca184a2becb231112223c2be889102520e0c43a457d96460dfc444457b878a0dea2b8c2090ae110be0fc807700fa05c45a3813b10fe21ec0dd842f0c6615fc411442f83f201f40b8801100ee013c053429b8216070419c8387112204943dd8a12814f224c035c0a700d62254411808d110a042c03f807d0e461c8421781f914aa21ec0118b3b02e22d1c0238413085610b443f8a3d028a22243948517066e222c14d8890885f01ac44a8823011a01fc217887b0046178c43b812511220e1c1c08889111e10b43a78b410637221c445831b111910be035889510460234217888905ce0e1c02688910a1a04940ecca0f025f) (q (ReplayFast.packedGroup 6 0xcbc127841710fa1f8c43f81bb000e03f416a82ff110e0d2402d858b067a155c39985f7110103f602887b3050d015644680fd1112224c005888116d6015444780fd1112224c005888110f20c0c443828511220b3402d405581fa222444982df049e0ce40c985870b1a28a4161828b06fe0e0c445889110ea058419f80550a5103f622980fd0686294a07ec00701fa21f45548881013a1cca07ec05510f203f44488113021a22140e188810426072c2e241c381fa224443c811306760154003809d0eca21fc2b684fc821b0cec4498879000e155444081c70e5903f643c81c30222043444280fd10ed070e449805510f2070c440821303961714442874109b5072e00185530a9e28fc3a981651352222c09a887b052a00cc00d41c3800e02743b2872d10fe071c4428003000e08bc43b80f1074e112444541a190f2000c2e2888501aa220a081c1b106560b7c20c861b0b0e28a451f86f680d721e408781b11126084c17a8745112201ac39d82ff03420cbc194889511161b84081888516a2162a0d0c1b11321058e1a081a082c321e40038113021a2244395887682670cac16b85ee82370cac373861a822b222443e81b1049e0c9c23d8895068e22442a385190db61d7a053c895068e224412783270276050c43d887f035e029c08a82dc82330d1419e8895111605cc0a1844910fd045608e811f0e05036e1a182d301a30a3414a8160800b291c446888303f208241028875000a2212058c213147a0132057c875023611fa050c42f1045011600183a2805f07140684003802e000c444804510ee00bc1938337066202c4448402f8ada02bc43a8049014221f406d81f9022a221400188890db6028443e804510ee00bc00a84fd048621fc09b817f0f5a21ec0c2818904d6276444040db8006222405080db10f904560018889015e21d4050887d03f6036e36d802f014205a443e40b18162222a050c0a1005e07144408213015e21d40e888850236152c29f887904da046c09940a1815e21d42b6802f01420054297811b110a005406840b1874e0c62022c003111202bc43a8ab502c6011405780df1482000c44480b10662222c18f84368163036c44a8119110a13c40588007070a011443e80af10ea04540e188810426058c209802f02d1070e06d8895008a21f40578875022a000c444802f014215b4446832b11060e1c509889103f207ec3a6888482c7046444280db112a02bc43a800311120e1c448815b93361b8208cc4290163036c058889481b7000c444815b01b6011443e80af10ea071c44281fb0ada046206dc56d0006222406d815b83be220206dc0af10ea011443e8119110607ec442800311120ce408a802f14a2168406d841d000e284208cc00311120ce40578875022a00bc0508a1281b7000c4448339015e21d408a802f014207e42b68a12808b005402281d101a316240b8406d89e21b62022c885045e298c43f4003815e21d4024806d10fa02bc43a800303f6221401780d10826011406d81f9000e220c08c888104ea097a08cc213008a034420980af10ea000c0fd80e389b2221206dc1c7039a220443f821309f901b6022800303f202bc43a801514be2d1c0b8888110fe0744109888502361f641208557169501160368045110901b603880d10826000c0fc80af10ea00540fd887d02e2072c4464045808a208c193800700da020c0ea80da80db1cec035888d065a2242022c04500da0c9c00b8118808b0114193800303f202bc43a850d14022234197832d112a2244071887d03f6056c44288830e9a027a0adc0d10826000c0578875000e07ec4fd88850f7a21fa068c01705a6223412780af10ea0c9c1a18891023a00bc2a5850d002e0e04167888f05fa0c044438b1f1045000e0578875002e000c1a1833d1122222c4468381111e034416782fd0f8d03460018343112202bc43a8327023a2234127802f0a52163403d800f058e0144411808f8a8a224a001c01705960b54068899f0a22056c411800310fa023c44082130099038e19782111129023e00a81c3038a038a001c15b104603444cf85110a66279c16a802f011e000c440806d0385056e06885350b1a0bfc1808879111a221c447805b02b622040e1829b0d45000e16a802f0006012a047c08f0007000c0b140d1815e21d402480af10ea0284068420b885a11c20e1c0af10ea028410581c9038a071c0e1889510fa221443f8893082e26344f385330e5d082e0578875005e02840038083010a21e40878a1281c71d0444a842d02e5036e3a088948163075444281cf042902be05880db112a073c43f81d5110a02bc3ab40db815e21dc05880db1102071c44281c30429036e071887d1106082406d41df88f6223208cc04d05aa0b2a071c74104260464058802f14a2155c4f38559010201e40e6887f027226940718888823302bc27d887681c7001c3c840b190f202c444a8741015e21dc0868119000e038c0418085041621f4017801509fa12a208cc1df1112046444584131681077e0588895000e038c041808508ca2214105887d015e21dc017841d06720e6a08cc0b1112a001c0718083010a1194442820b10fa02bc43b802f066a0464444841d0735046608c84e50162225400380e3010602140578877005e005c169841309f61ff208cc1df111202c444a8335061a001c0718083010a) (ReplayFast.packedGroup 6 0x13c41e380e3020608e408480ab0dc200c424e89b71686027a018c1d5025613c413486e103aa04ac27883c701c6040c11c81090156290c1a380b502b6138c25c8031092e07fc2b0410383aa04ac38e403187ee00c4234809e81c7052413240dd892607bc0f6881113f1036e07480ef024a0ea2068c10f0bc9033e30080bb0c8500de08380370209002e11b800a81630a5c16740af889e2052053c29d062d028622781e508e502464a38939045e2452047c44f08e5004e00b80130185021611c827a80e70ed418783250ff101c60db84fc80df0d4c24f878506f60e2414f898880bb0eec05d8ab280ab12444fc404d8126275a022c38d004900be11f8984804b0d3415183b906d9002e22789308013115c23940078926121410c4005847209f2001c13b029605645758a0c800300040fc808f10fa011443a800b000a000c52a887b0eba0c12001c05500490006047887d008a21d402a8823001600140428003000e000444081af036601c443f88851112224c0a182e7009a01740ec850c8003023c43e800b008a21d40028001110a002443f875d10f604ec017400980022214047887d008a21d402a8823000a021400180070286017443b85e3003a008c43d818f02ad0006002888d011e21f4022887500aa208c005807300de02140e08001112a011c2868009138901763e8817f01e20f0c02e408f80aa208c0028085012221ec3b885150b1a002c4468073011d024600581b1110206dc3d74071801606cc44281af10fe06d444a81b110fa16244ba400b80aa002c012c09f0009002e048800b00e2011443a8005010a01544118741111a22541968025112221f4441874d025d02460058071008a21d4002808500aa208c0fc809113da21f2048c88d004b0e84444832d065e224444a842d01b5002e0228875000a21e4087888d010a01ec02a88230a9627542868025009a002c44382e1111e1d3c444404982761c3a005c2f7009900160028045009221d2002c88d014e0014005887d0362015441182130122221c01282ed0505024605380a111120014005887d0362084c1468a2f015e029c0508889000a002c43e8213059e104c04880e2815f0154411800505aa02c2048c0a7000a002c43e81b10426000c003809102d1029e446857111220014005887d0362084c02a8823008a02bc442832f0dc22252050c88d000a002c43e81b100aa208c10982e106561b6c0ca409183f606f2005c00b03a62a9c002400b911a001400388930106024408c88890016225405383470c6605da048c893000a075c048820b11110246209832700aa208c17c8005001622541a0888b0a7228a42c3861a800b2204002889280d72d1c52a81a8800b0154411806b082600140358007082e106444a888903920692035c0d1112a0154411800700d6033c43e843501221d94041887f0142071c4fd8885147e2804286804d00aa208c17982fb110e223c52787410fa62242067c06b01a222540038733019e22244ad888d00aa208c17380030e461c8412780dd10f6295409d84b90e1e221c09980250b02145431440cf864e000c164888d0206007400d816d019d040e02a8823111a0be4127870680d70154411806b000b001443e40fd828a05ca06ec0551046008c00180070a2e222c19f8891070e1c243a5406b81a2225402a8823000e06fc048876510fe02844fd8a010a1a01ac444833901b901ae02a882308b201aa048c0551046024409c887f030a04dc43d40dd85ce0652068c0070392020c446805510460d044458345111214e42c0851505f2093c035c055009a208a02ac00700aa225406880dd00d622040e4845d010501ae44680dd01a2104c035888900aa2254449800706560b7c07e81d301060d0408d888b0b0e0a2c5b040dd81a2015444a810310fa10ac2128893013a2204446806b11120b7c1958879000e1c8c390810d10ea186c2c585570b8a0374442410d820621f4449809d11022234035888905be0cac04280d1082621e4001810f0c36161c2c585851452155c16181330b8a0a2c44388850a96222c01a87831541040e03588890206224a068c06b1112224c068887d021a040e04e888102062232086c06b1112224c068887d0832015444a8879000e03f444081c902c62234041888b06560b7c1a3828b0636224207ec87d00d6001c07e8083022a223207ec89300d6222420c8055112a21e40e781d510fe221408689fa81a3015444a887903a62cec3f18b0f0fae1c1443f801110f6013c0358889010a0274440888d035e062c19589d680d701ac02a889501fa0d1439d82d080d7015444a829b110222340018413085a21f40d8806b0aa628fc0b28135026e21ec01980d080d7044443f8055112a0a6c440842d10fa06c420980fd111a084c43c81a103b621d40c48749028e21ec0cf806b111d051e0198a7e8223015444a829b110210b443e81b1082603f410989fb147e154c2fb887b00661cec02940fd80aa225414d8881068a21e40038083035a074c0e781d510fa21fc442813901fa104c0b2810d947e154c2e240fd90f2015444a81d5110a044414d8881035a084c44685c50a9e152c194888b052a1c6a02ac8930006015420b841510fa222444680fd10f600cc09d80d181a2006a07ec89300aa1054444841710fa104c07e8079028e05ca07ec89300aa104c20a8889111a))))) (q (q (q (ReplayFast.packedGroup 6 0x186204fc043014200cc0c7809f03de0f8c36c872514360edc0e8827d95762bfa04fc043031e00cc05083891342027c13e86d90e4a0a4e50d83b703a109f602180331342027c1c4818f03ff206c1f083b103a3298436181d10d91027e25c84cd05060f4c1e789b708e20a741b4827d05021b840ff809f052600ec15a4283877e0f8205ac20d056d00de1b48b2b04f2080415b403386e20a1c25c804304fe063c1b7849f078a0dec248835505060df456783cb071205b4274803308a6069c05a8719006d0a0e021818f06de127c40d838105050dc61b983710086028413f818f078a1b643928a1b07ca010c0c7836f093e0e061c481a686e70a0c1b983e0834f1d840d3832c86e3010c050827f031e0dbc25c835307821e141c483710796293c27484530e3211c421881e907ea23243928ae3021206da1b8c3c107c105be25c8219043605bc069808286731d0c047404386b209fc02142d1893a0d5c58d42b7856e11c2162c987060d0ade51c8445053b135c239410589a60b1421180b304d1011615b8b5680870d64021845b0946114c08282b7008a0f2c14e838909d2191c19c864c853b0c2454b804f0db207be1df83e4820b12ec116804308be116c08281ef008a286410b812915a901161f1804308b6114c1c4860b008a09144c24105897608b4021845f08ba116c22984b9043208744ee81270e22035c00b80b3020a01b41df879c820b08fc1f18389130a01163268a030ba21b0c2c8804480870d64235844f08e2140c2b381d709ba1c6425c84bb045a04140b787590e5a0f941f083890796010c218830707ea19544c380d70e8e288c11f840304d60b0c1db85730c5a17e4168862a84d7191c0e4860480870d6423584dd04d6273422784710ace04140b783e50712140c396875902b21c6425c82c5084e0bf414e8b0d00860b3e05c8802853b159c14e84bb045a075c24b821b047e154416189950e8e0edc2b9862f0c5618b425182ce820b11ac22784bb045a11c428184dd097210d41058433000e08740828a9b0922277438883e5075e026c1c4893506db0db450143598c1a069e22086128073068c01c81a682330d6408c436f8d7e1104365436d8ba2174c124836594da2c7433f426f84de075c39a435988820e44360403d807a0dea1a7ca6d0bf90d2e1c6864686931174163843486730d341c68a030672174219ec3cd10850ce62ae81f107f6172219bc819068e292219ac38d0c8107261dd850a820b12e40e381c902090cc61de866a865b0ef41da867884930ee42d14235852e02142d8812b103507f605782348127093424f824912f215ac2e885cf0bb6146c08985690aca15dc19d889f03fa29c404980708047008c0684329895e230a193c255049508d624e89b281c30c3c1a880e1046a0e7a099c3e9094204ca192c3eb06950c7e1eb84f684e30a7c138431b853e2b341b2431987ae0c1413e430d817617ea182c1e9136e1db42f6430389462972180c09b00cd0b76227858285b70f4459e835907590b5e1e8881a81db03b41d642d187660d3c3bc42cf87d60d3c15183b508f10b361a685ac85930c3c1da82a3069e22a41c48a250b2a163c2de859b15f62ab41ce42c387a213ca14ec71301ad0a6e1e28398853302e44e1429784720a0214ac3c516b90a2e12a8220850f0f043bf428591860e5424389968263044c0984283878a0f7213fc3c516d106d60da886f05b625aa0dac911036a219a138c3c906f909b61f9813b081509ae26b846a84d30efc1e2835c84cb016400041bd827202ec0de415d8d260f34345407987260f141be403386ae0dea004c033009e01e43eb8009027605742128b4882bb09945a28033009e01e40ae87d684cb00cc02780790fae002409d84271691002613284070011057609d82e502b909960198726807300e40ae404b908221ca010c04b003e0084000424992f2260c124424f95120882121c113023a2402119c3bd077219da10ac621071a189a090c1210201084e010808d008d04864e781208423023404388a683b711440ed81531021082e24484930865081626f8adf032e11ca0fdc9c103e507d612282710aea17520edc1db0811077e35786b083b71dd40aa841083b302ec31f41d18b6a1fdc1b741cf8c8a02ec30141cd892607bc57341cb845a03f20e1c913075106f63f781f48377091420141b781b60eba0dac2df16d9039e1df8b38802b00540734163878a058a058c47d0161007e00f88ee836712ec37a419d889e06720d8c3c10edd048609089da835f113c4fb40e7801e039a0cec237033906a608d838a807b00f44de403f8186031c01f8a4a834b121c283411f823e139c29341a1889a11741638aa481631214249848b0161067e06080bf07ed06562278298829705cc0a583f30815064e0f48796831f116c524418b896229dc4f0843903a6274a0bfc30b0cde0c220b4c23912610596253824514e227942764163872a0de20b0c49b13e503d6120823301ea1da20adc44f1345051e21e83e90b520ffa0a2c49d0f4d050e1eb83d5136e13c413f413981760dc2099c8c5053e2a7c2e88b2d0b9d04be25b8219162a087208dc38f02330e3431a40c9807e0dd44d580c881fb086c10e81d101f904562528a5c82230544418410d95061dda082c0070865040e4db800481c705640ae844f150d00c61a381d50256) (ReplayFast.packedGroup 6 0x110400d40b3818e0002018c35915be053401880b3071e1ae2059c003016500c61c6803106b22b7c0a68af1089a11ac2298003007b128c26085cf130200f458140b386d61a9a01ecb1709d500c6018803c81370efc0db403d8b820d62018c9f5000629e2014c17b12ed006e00186a88013183422080090d3a09340bd8a8d0eed002600186a508821aa2001c0b3000600c400482ab089a2bc42358adb14661c6c57b40098166000c25b84cb0062126c25d8029007a11440a9815514660024586801b06ae125c10e8405025a02a42bd400987de28cc2048acf02da002201ec029000600c422680b30976135409f809b089a12dc265849b16be0f24116803d009204ba04dc031000612dc059844d09aa04fc0868af1099604640a280d7047a09540ff40298166000c018849b097600a4226850f08d6069c248849307e61184587809b025a034c19c409b806202cc014850f07e6000c226846b161e11842498491034e132c24d84bb025a277405480d30eda051423989b701362dba0e1c9dd0de208820d0c49107a2070c161414189aa272c0ab835d028103761f789e1051a2b3a059c003006211342358461096e132c24d81cb034210140f580dd054e125c059825d06721354545835c8167126c26584b7080a037424b810d15e213dc0ff80b3151107fe3eb822083d7072c0d08041000600c43da815703631134235846102320ce20d0c003006211342358461021a2bc425b84cb093612ec4fc849307e62bcc10e81b103d6068412e82bf08e506860d089f8836300c400181cb089a11ac0d8820d09e207fa106c4bb07320f8a0ffc00300622bc44fc810d097606820d8caf1089a12dc265849b04aa20641488141043a07fc0d8824b139507fe249824f049613520e5c003097600c425b8af1021a143c22683f3043a124c57081eb034211ac278847304ba020c04d84910996126c40d81cb045a277406382b90be507ae08684b70326095440c8083025208820d0c22d03fd05be2af8ab7019d04b625b84cb0516072a086c25b08c613d2004c2a900110416512861081fb0ef432b409d890a124c2458491093603f405480d700fa049c0ff402987de12e42058acb09a20abc1548ad105a100261f782af05a1000e018844d0012000c0ed847303ce12ec050822d08d6005c01481c9071229f42298619130a08fc0ff850f029a0432014c031089a0024239800303ce02840ed846b08a603743cf849b0976204c25c8adf0342074419c822d02de1c2c11f812b05760f8c1c4898504d5000e018844d001211ac53e847301ba000c0f58503013a2afc226881309722b7c15682a709aa055c37f826d005227842ec82fd04d20f92001c031089a0024235800304fa0d1c1f1838907c20ec40fe409f889a11cc00782ad15ea086a028c3bf0465000e0c9844d08d611cc06e849b102612e456f81a1013e0a9c1298755000627845ab8219020a1c32004c031089a12ec00483c51466083c586820d02a60d5c050847308d6079c028822d05061c2c0a285d9161e11343a18197025a102a141c3c50f1108360188009089a11ac1e2820d0f1209f62268a8084670f4c1f0420f801e0abc0d3803d9466126c20484910916121401e420d889a28cc25c8a0d15be0fbc59a420384061c5a0cfc0f705ce0b7c4128838801308cc25d8031005a00240c0412d800e049c0a44009806211341488a0d07de26ac0d887870f2e00c4506828d05ca117456f84b913c2002424d81e7032e1d0c096820d0dc2295c3db412d8972278403a85d902c2083c1df80ef025a0b8c0cf412d87b604b2119c031097600b42e08233023607f2119c233087e0ef432e41c983922bf2137c34515f908760b98b0f1589086e2268411141220420ffc3f302e6001a0fec1b30ec100a6014879683a30bfc00489e083931c6c23541b1889a27e437c840a8293124c0a441a78822102c1578774833f17ec0e48634831f1d442df84108303183421f86148293121410e8149043505a60e28180829309b41ad4119896e097418f4107871a190a078c3bf09c502be2bb826e806300c4056c613008710ec30a4037946e0cfc05a4033850e2d3451b4031806e010c01980a1018e08e440d83c7006201dc09280658e020522018c043006600dc06389f10712206c1e5818f09762a4c032823f0062100c1b740319526031c40d818f015a26dc1ec8471002a2bbc01840ad80f60d0c4cc80ad015602ba032c9f1103600140818a6906860b141cc4037878a010c01b807704a60f9413f83e1071204941e98ae90946069c03a81fc806f010c0c78065047e09fc1b786cf071200dc05fc9e90805019602180a1078a00cc08c8239103602fc00280c1020607a403283cf01e2041a08cc3c504fe0f9401bc043031e0dbc24f8033071204640d383cf006d046600981a7062602d61a983c1036e02ac1d740ad96122d0c183403789720d4c1e080ad036228dc06b8a9b019a067c0b484310a0211a405a8036813f26dc5ac8082806700cc0e8804303fe27c41db818f013e0dbc08c8a60813f0744021818f03fe027c05080330616060c50d83b704fa0a0a149cb3104f507fe25d803307320e240e8809f0086063c0ff83db05060c1c16383d9024a17a41b6428383060a4a0ffc0330086063c1c481ff03a3010c0f78389031e0a0c1e583d3079e26dc238845309d2)) (q (ReplayFast.packedGroup 6 0x15740f9856901ea17fa021c04f007212940218760809f182c01c8009009e129425e85d10ad2281c34e404f897608ac11d844f015602b40a289a10e1500e6004804f0072183a055c3c90476113c055404f80121fa41d8804e815b1ea43f582ba81570514246870b06f62004410403992f2173c25280390ec1027e1b18a84812f292c311408f8996065200ac0170029022e0e2814a80e30ed42ce406b820e193a027c4c30ba215742d383eb0636207a01bc0b5062601fc0668036806701fc01940438772190201fc3bd0ce900e61f587cd06c2141200dc3931496039c00d82a5062500be1de812e804f0ee40c04011815600fa004c009004e00bc227801115c20ce41eb8a4c802300bc0088027089e11ac1418a8080330aac56d4011805e0284013844f00122c9c16e8413093a000c25d8227002208ec1e480af08be07dc13087dd0e3e00e2008c02f014212ec0018227004e113c0048b2705ba104c0fb82611286004400c845d08be00e40cb8a65126222bc18a804e8073250c227818906d224f407f8039012e24bc09a89a68033250c05082d508e2083c4a481e103ce299452a82c7065e020c457892f0216022c072885106460c7417f8a9b12b10046001802f01420b7413081f70976089c0218369033622bc4a1808b032224dc008845d0672042c2098019125e01c418e832b12822a6c49f4019800600bc05082dd04c207dc25d822700860da40cd88af1286004422f845d02e20064189804f863a2502021c003005e028416e8261004e113c0fb84bb044e1f740a24011800600bc05082dd04c207dc25d8227124e11c40088003005e028416e82610976089c00481f712862524197847103ce104c027809f00c61d0c49788af021606fc09b8178802307844a480110086297c4a08a9b0869010e008818700d5009e021802f089e002400180a1011e126c0ed8017002a0c5c013808100fe2b8413380750575023e08280ac804f00bc04780270086034c26582ba81a7034c082c043139200bc04781d7015e114c16e80a103ee261410d85090d6d023e047802e81ff2d1c0b8813b034502be55c802e813f11c401781e105ba02840018b4702e2006418981f704c225044a4806b889224da01cc8cd0071010e017804300ee01ec19c4043808601fc017844f00d60e244cc83e280d70024017800300860204027817500fe113c57080a104ce0b5430c84bb0006089c0d089850806246c4978943012a06fc0b5404f8102113c22e834908e21c640b8811700d5010e017844f001202bc2658583013e010c24d81db001e005c16983d7009e0f8c1838389053e03fc27183b1094613042e88591135a0d3a07fc3d71661010e017844f015e160c021802f089e160c07e8232815f00bc07f86190946113c0fb846b08a612ec4c284eb071218c405785f081ff000c018802e81a700bc2278a80813f113c3a1876d08d900be0a9816f089a00bc004846b15c2132c096800309762d540a180d313e2206c115838909de0f442f3809f15b60a7c33780ff121e182c50185d10b22090408286a6813f113424d813f02822bcc04f4143801200bc0b7844d02862b84096825302fe0e24545836c828700bc0b7844d15c2050a07cc8a5113a03e4486416f805e04b40b780d30006128c12e833504be13042e885690772096a12fc25d066a1fa212ec0030876041c3f483b904b9034e11c881b049a0f5c1ea80d284bb1b7c37580290da508c61dc823084b71b743688a070dd105be096816f0087010c19a416f81fa05ba129c47314fa159c3964143800612ec114814309be0a0423489b707ae294a0a1c47308d607a40a182570525093627883188467000c3b08477094a128456c84cf0dc500be096802f046608d6226846b15020d1c40d415384fe0022017c009046611343cf812d005e08342358a81068e0f8c1c48152805f04b411980030f2e11342358a81068e114c25d82290a3a0f8c1c483e109c200bc13d4233825a02b2118c3bd0d0106061de868282a7000c372412d800604b40c083b10f7e18640018153097608a411a81f7017e054a0e3c22904f106060018181025b116c2b78847025a0f5c23881c704bd06060a989c90301086e00186ac841f11c452a8434841b0ef41dc868483ff0ee4336411f8676047a0fbc003056206860018b16831f2b944be41538012054c5948adf029a087c001818f07621efc1b5418f87720ef433240fd877203f20a9c153031e0ef4328418f831e06840efc3bd0cb5068625283b102a20c940fb80fc831f000c1de865282a706841c48153031e1294328869d0b3e17841f589b903e626ec28280b90d321e141a8869a8343054c3e2818f80061a520c0c00314c21d8425286ac82a72b0c30940bb8176157a07fc6ab0d3e00a4359400980120602049c3bf090a068201ecb21005900c625d80fe803702d43c240098c1a00c400184bb00120b7422783c50036283456f8153041e05341ab818f045227d4235870b08a6051401e8375071e09844a28b171605006e00482dd08260284220801b06de077c1c78092807b13841bc8389007907ae45082d910c621620e5c85310aa0b9c4a7400980120e3c56f814d00060dac30441a784da055a097c3b50d0d04b625a871508b615bc12c80d3936e11c2004c38f01a6129426085d10ad2110434e800902f60dbc407823081a7) (q (ReplayFast.packedGroup 6 0x5ec01580e100261b12015c65b0a161b02002c0090009009e1c4827080370a8c5584005800a1862005c5d10b9e0a7c5964005804e00140054013878a0d4c00d801300660272005c027033a02640f2844f0baa174411b802b028a002c53a852514da0c3c32c402b81fa29aa014c229052d00160f28005047e27a44b64027804e00a4015800312ce1a82015c029004e00ac0018ac70baa17442d3827f102e1a5a015c0270006001c01b4029800e184a013c009000e00a425d82290056009a01bc5d50ba200dc56382490d3100de36083b914d500ae4f88085071208fc05f40298d42259c36540278baa174401381110c0d009e0ef8a6a803308ec055400795be00640148027006e12ec226846b096e046416b8715021a206c041806d045a001a014c2350033009c01b803d0032113424d8295036208f200cc029007a006402b8009007a0064014802b14d500a60148009165e1812014c03f091600f42268037004e12ec0148145045a010a01fc44d081e00a601e82a9006e00240d984bd0bae16cc00c8a6b014a0f140d984bd0bae16cc2e885690052037c0d9878d007d00f6013803d00ba01ae004830280bb025c1db403d836600dc004803d097e173c4c0805d07120efc1a58b0113fe210a01ec03d09c200dc0fe81ff041a27440dd403d95b600f42288a0900d6079c2e181ae80d706ac07a85c2807b002425d80a9071201ac25081ef007902a6226803709361fa41db8069847a039a02ec03d093e1284106869101761bca01ec4bf020a297201bcadf007a00640508037007a009c02e879704ea08e4226819315b628240348725102202a4090405d806e009c11c844d0a1e064c56d8a09043a124c242872504422d3c0904007889a143c504821d000d00de56f8037007a1134287819307e2045a01bc03d00321e5c0f28797004e002424d80cb04aa09cc2268adf15b6039c083829f006e0ec402e40cb81961e5c013849b089a2b7c2878adb08d62824085848b09261214489829f043a088410c89dd0e1a2d8c1db83db1032046a065c79706020024226850f08d626d4065403d807a0e2425d86cf0351015e1c7863c807b12ec02b8239007a1e5c0f2802700ae04243cb84b704aa08e42268adf141207a410e8adb0a1e1c9458c849302420882084c057097600b204fc3c901820422032c3c70472019202bcadf0f2e07943cb8115013e0c040048056813f09d413b809e8197031c49d892b117623ec0c680ca822b045456d411b801200dc02e4115822a1ed43cb802703c605cc08d8273000e143a08dc44d053e009c004849b04f6039c12a8037041a017208ac9ab0f6a0a7c3cb827504ee009c004849b089a039c3b181e300ea05cc01b87950762017408a84930a1d0176004805d0b2e2c4204ec013050d010e206809d0085041e24d878f0815027e22681451262077403a40698292102a02ec0cf013e1bca01bc49f020d00ae1de802a804f009c01b8239001900f61e48019007900de226849b160a122c2874027806e009c1c48069001900de01380370235009e56f8037004e2b6432b83bd0ec1009e1c6802715be002456e805c813f20740fd405d813e174425e84a100ba199a04fc5910272194a034cadf089a11cc287819314fa11ac242826f08ce095c0344027894a2b7c01b8009025a009c04f89c2825b0e3400484a5097a17442c88adb053e26b2034c31f060900de00c83c5001a00dc11b845102c2122c2054037806e0c040068009097608a402bc05715b500de0068009097608a401b806900af015c4584037878a003425d8229006e1c2c3ca80090086103425180b909220ddc1c481fa806f16fc41080430501004e0098036822f0e240e44115896e093c54e410b8922102a07fcb530cbd03a60ea80fe81370b0407440338066232404d41078ece12f4082c3b90ba2174c1b240ff952a28641d5404d8676013207acabf08dd03c63e7846a81db14dc23940db9442036a019cac9167e00cc52c40e987d210842d2840081cf133407840cd88aa186205bc2e30a56039c06682fb05de0bd442d405b80b602dc47440e7819a039c17882e910dd039e42f82f712c1033606680e705d60bb443840e790da0bcc4b940e58daa1b5a069c95512960c8c45840bd817a212c20a884c819b258c4af82f910b902f620b8868816b07ac0da40af8922121c0c7405780ae2472056c1cb10ae25541708950815713341e18160814b0cb425183b5077a1a345378688807f00fc19883bd14de19c204bc119096e0efc1e882c301da0d0418982db002e03a202ac35300520a3c1d7404f8f6e0fdc58d404389c2137c4ae402986a613fa006c0290976003410a8043001a00a41c4838f009e187a021c00d0052128c312838900121f3418183b5053e025a006c4a5001212fc2e8855d00520454006836703e50036307800d094a00a400484bf0ba2174c2ae8043071207cc05c8785071e2c7431b400d8052002425284bf0ba215742e98389001a07cc58e80b90f0a1922027c2ab00aa1e92006c4a5097e17442ae81f3146229b4006402b871e17ea006c02b097e17441f587cd029e17240528289001a02f2021ca910ef900a630480290012129425e85d114da17ca01cc953063a22c2014c0390976002411580430052182a021c49b0fe60aea014c0290c0d00e6004860b0072010c25284bd0ba2) (ReplayFast.packedGroup 6 0x213a023c057008e0b9c02c805b004603ec0ec88b70622014a02dc8ad01f60342029c10f05ce084c01185cd0a1a1444079819f01f6283c2a180eb024622cc02982470a59016644c80fb042628f44838541026101361878636808f015c0268059008e2dc447f405996e22482023c333070e047448b89d5008e06b42868513141e16dc029844303f227bc0bb8918809b22ac02688a680af08440468087115601361c38896807b012c190803d124a22f4485804d125900f6121803d070e22e44918929009b03ec011403d9136240448180fb02bd00860158009090a132401a89af0936122c2498717007600744d583f115460fbc0588ac90976003c01383f9007a00844b78965008b0e1c484403d80761ce406b89dd01aa036453985bb041200a446080cf11e6239402b88f480431ce4022802101e600f4173891f11da03ec45a4021809a0b9c01085b9088d013648f80d1120901164358861070e20fa01fc661009a196201ec0c700f200044518836807318640268610806b00ac004844d081226bc0538a0d01e21044007802708e6206c05a86fb018e01e402d402b804e002405f401f84a2102a007c009004e1134076840b15b60fc401a809d0565002601382d50f2e00ac40d827f07c60e5c0078301001202cc01382d50f2e00ac40d827f07c60e5c007830101fe0026003800908ae255442b891d1162007c4ab400f83ce003c00380090df600e456480d2801f031c0e788df03b6003c00b8063062e02cc18e88dc8057009c1f1839700560284116402b804e0f841d883e3072e206c3cb827f05aa0c040638229045a1d8c40c82750056000401e803f11ee0c74479403f82ba0164072403d800e00240c288d311fa23e446d88e7037200fa015c1cf00ba0662013c02b089a009c07a83d500c9009e01e802b15d20f2c226849b00ee01fc092812b02520f5c125807505761e5c0eb846b15022b7c506820502aa1bec01384e3028a12e41ed806703a200c40228308804f003411382070fce009a033c531018a02dc040403d8056113401e83d507ae01963a18472807b00ac574844d01ea01fc0958075007a00a455e403d889a126c56f8a0d0a9212c43bd880d0156055406e839504021c5a015c44d00ca00ac2c180e080570194226803d00ce2af423183d7115211cc53d8397072a0a44045849b07b62d7427884af099608940e1823d020203242ef802b0811019e04d80f5005211b201ec06b01960f2c03386c715e200f4327406781c6019655e806b068e0304377812500522ba436c86e100ea0194033809100de0262048c44d08e62b7c506804109360f143cf8b6b14661c34165806f09aa030c05682b90cf901ae04883b100d50246574844d01b6030407a8125025601d4226849b000e02ec00484730e1a024207ac6d91331030622680c108e5036e2268007097600340718af107ae043423587d709e2036a071c44d01c3026c23940db89aa2b52065c453157903061ea83d7136d02fe1f1829b07c1020603c81a9010102ee09e8a668107020c30940b3839e02ca03dc07f00f62662055c3ef08121d3c0c540a9902610e40c580410a5501be11184b115be01bc263844d15be28341f782ad05fa069c21b40a5800a000a00fc5cb0b0e28f400f40a384da25ea040c22d11c101e61868634807300e44aa406f93960fbc2588acf13a602040e982cb14ed01760048a6a80a7028c50a4043815a18ea015c485092600ac5114033889a11ac489834115a627e2013c69302ca19ca005c6cd146a1ad2002c00907f2009c11d8033001600140f2804101c606540c181668017009c00584bb045a08ec24e82bb091a1c2c02e8b6700a500ce013823b089e002c1e4849d0f560dea013c00b0ab6009c1da8ac100860b5c57c402780de009c52d400b80160a7c05c85ae8017002c1e483f9097600cc1bb848d00f200140ca815880f30f241bb8355091a030424e822d00f205b45854033871202e4019400b8016003204fc1510df901860308387090501e62438078813b0f141f0409b8ace140c1ec408b889a022a04cc61d018e073c03382650c05025e25c8b36812b183c0de85f2810b0a8c307408382a2181a02fc15100bd01e6248849512e101c65578217034a03a4105405f887a026a02ec05f013d00be2478481160900a603e807f08cd002e25d800b03ca00a4001400b87f2056400240038012000c0a6855a8007002c003808300e2000c03c8231005e0ef404b868f00ba1752041c007000a002c317405d8b9e26042e885690f1a0cf442180df12fe1a1a026c3cd006d002e038804d0006128c25f87cd07d6002a026c04d00e2017403cc08300e101360388003000a0134041807909461f32026c003010a020c4b3820d093e2a3c12281f502fa25b4131880b02260132042c1ff14d619d43768b5b0ffe2bb203cc29f0542021419684a3053201e2042ca4b050e0e24167408380060c0a038c005001901be52e84750b8d01b639880da80ab0f0402a40578382047a021c3c100dd00fe04a816a806307b40e6402b82d20882002c005001200ac0188255066e04640814031800a002401584bb006208e4126881a806300fc12c823910360f541148560805700ac0028327006200ae01587fb0c0d00fe27c83d507ae26dc56b81c6807b0fb401bc35100e100ce25181fa8057001c34e81df0cb6)))) (q (q (ReplayFast.packedGroup 5 0x1242a8856715a9002e0008019089a0efc1f083cf0dfe0f9424d800901ce08e4003846b15022b7c50680a3029a293c4f080af09622d8c06f800a801b0d4c148400995160002003c0011516126c226800101ce002411c800d099a005400384bb077e00b413f87970f821bec1f0807b02022a041d280310bb1002600083bf093611340738007001210245998093001e135403683e0801f113420483f3090a124c2488a0d046e065c10e800d0e6e11b407482208013001c24d844d0002039c00481970f2d00260038041097600041df844d02ae135409d846b0f2e0f84545805113322a241e789b7157e0034116807080030024013844d005600d456480010a1e007c01082bd003a003c1e2839507bd007640684b1004627845058074801f11340158001006a002401d849b1592007c014802f00420a7c0078027003a00dc02982e70d7900de16080368077126c004802b006a2b242268001003e00ec014c9ab01ae00a4093807480770084007802700c2008401e82c1001200ac01a844d0002007c01187b50a1e00ec067403d801200ac01a844d0002007c3da850f00f200ee1e3879302ad00de02686390c6e18d41f68415076a00dc225837f0b2500be01082bd089a000400f803515920a7c015800f0012009c24d8167004600741428029009600bc026804512dd00be16082e10c9601cc1878044805326ac06c87a10966080a011c44d093620342a484b1072a037438b8201015100862268001003e00ac28780351592002424d8021101a1524258839501ba0a4405489ab1416080403a804e8043009c1f1802b00121134078800f0a46007401a828500420a44000850f029a0a7c24d8389098a125c011802f0129008e0138b308043003c01a8ac900122534056804c803b00d4004802701922c1a000c035005612ec0078009004e126c1f3848b092612141f883f307de26bc058871709922a8c4d5803b003a035c4ee80d501b201f453981870b760824014800101ee008446388e3045e2362010c0cf0332115401f40018002008403c82c1019d008646588e7045e236a000c0210832033c0008047104e1972010c0f90042033c33d82e71065008620a80bd11ae0b9c03c401d804200d401589af0936122c2498009090a1c5c01d89ab07e22a8c1f780b1080a12ec0078027007a00740008023008e014e41d83871059011e1fc8b70804720d446888bf11aa013401180f301de067a00ec44d004e003c01583f307de00d42028009016212141f889af1546126c24584930e2e007401d8021007a26ac25d83f9009a011c02982c1061e192a029c829108a20f442480fb021e02240c4818d14ce) (ReplayFast.packedGroup 4 0x2e400086130016186426582850c1e2ddc01282c90b2a18442d583c3148a1e4c041400b894e00242af80b90002184c142860f004a0d342c785990a0a158c1fd81f080131fa430b40078002184c00385490c29001e194800707d2003c30c85f307f2126422a803900160efc30589a30026020c00d860e800f18642f984ab07d20fe422786070106115400d805f0072183c3068007072e0022008c3c70f260004041821e801f132c26680cd007100361fc83b107720ef41da860f0be618441a9839502c6292c26680b9053e1e4c3038083140a027a005c5f3077a051c2f0860d13020e5c3e583e3133a1822004c0551495001e3cd8395002100060038001077e00244df8616801300cc00083bf089a00341d483d1000211340068033077e00240058017036d002e00083bf089a003401983a9079e0b2c00583d3000e133453e847315021cb456f8a0d0082008c11480428017000400583bf093613340ad8097001d002e005800f09360004226820501cd003e00083bf089a0f841e78a80801711340048001093601a2004c49b089a0004073801904720024005800f012e278a007c00f00160024000849b089a039c11c8019099a11ac3cb80310bb21472007c00b0012113400084cd002a126c07382390032121c2488495001a2aac28789f90f2e)) (q (ReplayFast.packedGroup 2 0x185a002c55f0002184c00483890bc2000c307835f0a92131c30a84b307d212b430440038002184c00386170006001430a843b14d6186404780830ab5000e30b80010006184a003c0010c2600241c485490c2a0fa4007801100120e240034009801600242af80b90002184c142860f010a0b32005c0090abe) (q (ReplayFast.packedGroup 1 0x1852003c007000500160018005000f0ee430740058002184c30b800502661852002c6170002184c00280a50c1d00161dc80038012000c3078005071a) (ReplayFast.packedGroup 0 0x1400380030002184c1ca8549001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19044 : (runProg 6 (evenMask 217) (s19044,get4 s19044 0) p19044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u29 := (R (R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84) u93 93)
  have u38 := (R (R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84) u102 102)
  have u43 := (R (R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84) u107 107)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6596 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1369,(R (R Z2582 u54 54) u58 58),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u71 Z332 71),Z6890,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1658 u80 80) u128 128),(R u121 Z2953 121),Z5015⟩,⟨⟨(R Z699 u80 80),(R (R Z7200 u80 80) u116 116),(R Z699 u80 80),(R Z699 u80 80)⟩,Z1853,Z3321,Z5976⟩,⟨(R (R Z1072 u69 69) u117 117),(R u43 Z2196 43),Z3651,Z6292⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6708,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1393,Z2634,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z387,Z6925,Z387,Z387⟩,(R u38 Z1724 38),(R u57 Z3020 57),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z7471 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u38 Z1933 38),Z3384,Z6030⟩,⟨Z1123,Z2325,Z3756,Z6360⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6762 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1554 29),Z2680,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z484,(R Z7051 u116 116),Z484,Z484⟩,(R u43 Z1773 43),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z7735 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2019 71),Z3471,Z6090⟩,⟨(R u7 Z1149 7),(R u126 Z2380 126),Z3824,Z6452⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6863,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1601 u93 93),(R u120 Z2859 120),(R (R Z4920 u20 20) u84 84)⟩,⟨⟨(R u29 Z609 29),(R Z7133 u28 28),(R u29 Z609 29),(R u29 Z609 29)⟩,Z1825,(R u126 Z3209 126),Z5487⟩,⟨⟨Z935,(R (R Z7810 u104 104) u116 116),Z935,Z935⟩,Z2141,Z3568,(R Z6216 u104 104)⟩,⟨(R u120 Z1212 120),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z3873,(R Z6542 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6622 u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1375,(R Z2607 u116 116),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z336 7),Z6894,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u1 Z1668 1),(R u121 Z2957 121),Z5031⟩,⟨⟨(R Z704 u80 80),(R Z7281 u116 116),(R Z704 u80 80),(R Z704 u80 80)⟩,(R (R Z1869 u104 104) u116 116),Z3333,(R Z5990 u28 28)⟩,⟨Z1076,Z2242,Z3692,(R Z6308 u80 80)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6724,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2656,(R (R Z4812 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z6940 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1746,(R u57 Z3031 57),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z7550 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1981 7),Z3390,(R Z6042 u80 80)⟩,⟨Z1127,Z2342,Z3778,Z6400⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6799,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1560,(R u53 Z2735 53),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7063 u104 104),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1803,(R (R Z3119 u116 116) u128 128),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z7740 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2055 u48 48) u56 56),Z3503,Z6138⟩,⟨(R u71 Z1165 71),(R u126 Z2393 126),Z3835,Z6468⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6868,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R Z1605 u93 93),(R u120 Z2908 120),Z4965⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z7146,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1829,(R (R Z3232 u61 61) u64 64),Z5611⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z7823 u104 104),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z2151,Z3591,(R Z6236 u80 80)⟩,⟨(R u120 Z1228 120),(R u57 Z2509 57),Z3877,(R Z6554 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6648 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1384,(R Z2612 u116 116),(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z341 7),Z6898,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1694 65),(R u121 Z2961 121),Z5050⟩,⟨⟨(R u7 Z713 7),(R Z7300 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u53 Z1885 53),Z3355,Z6000⟩,⟨Z1104,Z2256,Z3708,(R Z6318 u80 80)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6733 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z2660 u116 116),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u65 Z427 65),(R (R Z6999 u28 28) u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1759 u102 102),(R u121 Z3046 121),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z7612,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R u7 Z1990 7),Z3427,Z6056⟩,⟨(R u7 Z1135 7),Z2348,Z3784,Z6416⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6839 u28 28),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1584,(R u126 Z2816 126),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z7075 u80 80),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R (R Z1816 u67 67) u107 107),(R u126 Z3197 126),Z5271⟩,⟨⟨(R u26 Z882 26),(R (R Z7752 u28 28) u116 116),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u57 (R u43 Z2095 43) 57),Z3546,Z6184⟩,⟨(R u71 Z1172 71),(R u112 Z2430 112),Z3859,(R Z6488 u116 116)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6879 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z4986⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z7158 u104 104),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1833,Z3257,Z5652⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7842 u116 116),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R Z2162 u58 58),Z3613,Z6252⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2541 121),Z3886,(R (R Z6562 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6668 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1389,Z2623,(R (R (R (R Z4767 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z361 71),Z6910,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1701 65),(R u126 (R u121 Z2992 121) 126),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z7416 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1923 u69 69) u117 117),Z3375,Z6020⟩,⟨Z1114,(R (R Z2292 u76 76) u107 107),Z3715,(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6743 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u126 Z1542 126),(R Z2664 u116 116),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨Z440,(R Z7020 u116 116),Z440,Z440⟩,(R Z1763 u102 102),(R u121 Z3059 121),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z7650 u28 28) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1996 7),Z3443,Z6068⟩,⟨(R u7 Z1143 7),(R u62 (R u38 Z2365 38) 62),Z3800,Z6436⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6856,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1589,(R Z2850 u56 56),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z7111,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1821,(R u126 Z3205 126),Z5435⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7770,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 Z2126 121),Z3551,(R Z6196 u28 28)⟩,⟨(R Z1203 u20 20),(R Z2453 u107 107),Z3863,Z6524⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6886 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1654 u128 128),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4994⟩,⟨⟨Z657,(R (R Z7165 u104 104) u116 116),Z657,Z657⟩,Z1837,(R Z3261 u128 128),Z5960⟩,⟨Z1023,Z2185,Z3620,Z6268⟩,⟨Z1341,Z2560,(R (R Z4738 u12 12) u76 76),Z6576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6600,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1370,(R (R Z2585 u54 54) u58 58),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6891 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1659,(R u121 Z2954 121),Z5016⟩,⟨⟨(R Z700 u80 80),(R Z7213 u116 116),(R Z700 u80 80),(R Z700 u80 80)⟩,Z1859,Z3322,Z5980⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u43 Z2198 43),Z3675,(R Z6294 u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6713,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1427,Z2651,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z6933 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u38 Z1729 38),(R u57 (R u43 Z3021 43) 57),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z7472 u80 80) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u38 Z1937 38),Z3385,Z6032⟩,⟨Z1124,Z2332,Z3763,(R Z6362 u28 28)⟩⟩,⟨⟨⟨Z87,(R Z6764 u80 80),Z87,Z87⟩,(R u29 Z1555 29),(R (R Z2688 u20 20) u56 56),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7055,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R Z1788 u3 3),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z7736 u28 28) u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2021 71),Z3472,Z6120⟩,⟨(R u71 Z1158 71),(R u126 Z2384 126),Z3825,(R Z6454 u28 28)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6864 u104 104),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R Z1602 u93 93),(R u120 Z2860 120),Z4953⟩,⟨⟨(R Z621 u5 5),Z7138,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1826,(R (R u126 Z3210 126) u128 128),Z5494⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z7813 u116 116),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z2143,Z3570,Z6224⟩,⟨(R u120 Z1217 120),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z3874,(R Z6544 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6632,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1376,(R Z2608 u116 116),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z338 7),Z6895,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1672 1),(R u121 Z2958 121),Z5034⟩,⟨⟨Z705,(R Z7290 u116 116),Z705,Z705⟩,(R (R Z1870 u104 104) u116 116),Z3337,(R Z5992 u28 28)⟩,⟨Z1077,(R u43 Z2244 43),Z3694,(R (R Z6310 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6725,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1445 u76 76) u84 84),Z2657,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z6943 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1752,(R u57 (R u43 Z3032 43) 57),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7562 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1984 7),Z3417,(R Z6044 u80 80)⟩,⟨Z1128,Z2344,Z3780,Z6404⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6811,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u29 Z1564 29),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R Z491 u90 90),(R Z7066 u116 116),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1813 u67 67) u107 107),(R u126 (R u121 Z3151 121) 126),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z7746 u28 28) u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2083,Z3505,(R Z6150 u104 104)⟩,⟨(R u71 Z1167 71),Z2401,Z3840,Z6472⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6871,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1606,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z4979⟩,⟨⟨(R Z647 u69 69),(R Z7147 u104 104),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1830,(R (R Z3233 u61 61) u64 64),Z5612⟩,⟨⟨(R Z943 u3 3),(R (R Z7825 u104 104) u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2154,Z3595,Z6240⟩,⟨(R Z1229 u84 84),(R u57 (R u53 Z2512 53) 57),Z3878,(R Z6556 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6652,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1386,Z2613,(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z342 7),(R Z6899 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1695 65),(R u121 Z2962 121),Z5056⟩,⟨⟨(R u7 Z714 7),(R Z7353 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),Z3357,Z6004⟩,⟨Z1105,(R u112 Z2279 112),Z3710,(R Z6324 u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6735,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z2661 u116 116),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R u65 Z428 65),Z7002,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1760 u102 102),(R u121 Z3048 121),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z7621 u116 116),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R u7 Z1992 7),Z3428,Z6060⟩,⟨(R u7 Z1137 7),(R u62 Z2354 62),Z3789,Z6420⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z6841 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1585,Z2825,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z531,(R (R Z7080 u80 80) u116 116),Z531,Z531⟩,(R (R Z1817 u67 67) u107 107),(R u126 Z3198 126),Z5272⟩,⟨⟨Z897,(R (R Z7757 u28 28) u116 116),Z897,Z897⟩,(R u121 Z2115 121),Z3547,Z6188⟩,⟨(R u71 Z1174 71),(R u112 Z2431 112),Z3860,Z6492⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6881 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1634,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z4989⟩,⟨⟨Z652,Z7160,Z652,Z652⟩,Z1834,(R Z3258 u128 128),Z5782⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z7844 u104 104) u116 116),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2173,Z3615,(R Z6254 u28 28)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2542 121),(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),(R (R Z6564 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6672,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1390,Z2629,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u71 Z363 71),(R Z6915 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1703 65),(R u126 (R u121 Z2996 121) 126),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z7444 u28 28) u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u38 Z1925 38),Z3376,(R Z6022 u116 116)⟩,⟨Z1116,Z2310,Z3733,(R Z6348 u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6745,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u126 Z1546 126),Z2668,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u26 Z459 26),(R Z7032 u116 116),(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1764 u102 102),Z3071,(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z7683 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1997 7),Z3445,Z6070⟩,⟨(R u7 Z1145 7),(R u62 Z2367 62),Z3805,Z6440⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6858 u104 104),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1597,(R u120 Z2856 120),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z7116 u116 116),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1822,(R u126 Z3206 126),Z5441⟩,⟨⟨(R Z913 u84 84),(R Z7798 u104 104),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 Z2128 121),Z3563,Z6200⟩,⟨(R (R Z1205 u20 20) u56 56),(R u112 Z2481 112),Z3864,(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6887,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1655 u80 80) u128 128),(R u121 Z2949 121),Z4997⟩,⟨⟨Z663,(R Z7168 u116 116),Z663,Z663⟩,Z1838,Z3317,Z5964⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2187,Z3642,Z6272⟩,⟨Z1358,Z2564,(R (R Z4739 u12 12) u76 76),Z6580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6608,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1372,Z2596,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z334,Z6892,Z334,Z334⟩,(R u1 Z1663 1),(R u121 Z2955 121),Z5020⟩,⟨⟨(R Z701 u80 80),Z7272,(R Z701 u80 80),(R Z701 u80 80)⟩,(R (R Z1865 u104 104) u116 116),Z3323,Z5984⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u43 Z2200 43),Z3689,(R Z6300 u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6715,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z2652,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u1 Z396 1),(R (R Z6936 u28 28) u80 80),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1740,(R u57 Z3022 57),(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z7486 u80 80) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R u38 Z1945 38) u54 54),Z3386,Z6036⟩,⟨Z1125,Z2334,Z3775,(R Z6364 u28 28)⟩⟩,⟨⟨⟨Z141,(R Z6786 u80 80),Z141,Z141⟩,(R u29 Z1557 29),(R (R Z2689 u20 20) u56 56),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),(R Z7058 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1794,Z3107,(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z7737 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2022 71),Z3498,(R Z6130 u28 28)⟩,⟨(R u71 Z1161 71),(R u126 (R u112 Z2386 112) 126),Z3830,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6865,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R Z1603 u93 93),Z2868,Z4956⟩,⟨⟨Z626,Z7139,Z626,Z626⟩,Z1827,Z3211,Z5502⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7821 u116 116),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2147,Z3572,(R Z6228 u116 116)⟩,⟨(R u120 Z1223 120),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z3875,(R Z6546 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6636 u104 104),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1378,(R Z2610 u116 116),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z339 7),(R Z6896 u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1689 65),(R u121 Z2959 121),Z5035⟩,⟨⟨(R u7 Z707 7),(R Z7294 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1871,Z3351,Z5996⟩,⟨Z1082,(R u43 Z2245 43),Z3696,(R (R Z6312 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6731,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2658,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),Z6952,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1754,(R u57 Z3033 57),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R Z754 u80 80),(R Z7564 u116 116),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u7 Z1986 7),Z3422,Z6046⟩,⟨Z1129,Z2345,Z3782,Z6408⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z6817,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,(R u29 Z1566 29),(R u126 (R u120 Z2809 120) 126),(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7069 u80 80),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R Z1814 u67 67),(R u126 (R u121 Z3156 121) 126),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨Z864,(R Z7748 u28 28),Z864,Z864⟩,(R u57 (R u43 Z2086 43) 57),Z3506,Z6172⟩,⟨(R u71 Z1169 71),(R u43 Z2413 43),Z3854,(R Z6476 u104 104)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6874 u104 104),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1614,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z4981⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z7152,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1831,(R (R Z3234 u61 61) u64 64),Z5616⟩,⟨⟨Z958,(R Z7828 u116 116),Z958,Z958⟩,(R Z2157 u58 58),Z3606,Z6244⟩,⟨(R u121 Z1276 121),(R u57 (R u53 Z2518 53) 57),Z3880,(R Z6558 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6656 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1387,Z2619,(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z343 7),Z6900,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1698 65),(R u121 Z2963 121),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z7360 u28 28) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),Z3359,Z6008⟩,⟨Z1108,(R u112 Z2280 112),Z3712,(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6741,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z2662 u116 116),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u65 Z431 65),Z7016,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1761 u102 102),(R u121 Z3055 121),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z811,Z7622,Z811,Z811⟩,(R u7 Z1993 7),Z3430,(R Z6062 u28 28)⟩,⟨(R u7 Z1139 7),(R u62 (R u38 Z2356 38) 62),Z3795,Z6424⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z6843 u28 28) u104 104),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1586,(R u53 Z2836 53),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z7088,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1818,(R u126 Z3199 126),Z5290⟩,⟨⟨Z909,(R (R (R Z7761 u28 28) u104 104) u116 116),Z909,Z909⟩,(R u121 Z2117 121),Z3548,Z6192⟩,⟨(R u71 Z1175 71),(R u112 Z2435 112),Z3861,Z6500⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6884,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1637,(R u57 Z2939 57),Z4990⟩,⟨⟨Z653,Z7162,Z653,Z653⟩,Z1835,(R Z3259 u128 128),Z5868⟩,⟨(R (R Z968 u67 67) u84 84),Z2177,Z3616,(R Z6256 u28 28)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u121 Z2547 121),(R (R Z4734 u12 12) u76 76),(R Z6566 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6684 u104 104) u116 116),Z35,Z35⟩,Z1391,Z2632,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u71 Z366 71),Z6919,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1704 65),(R u126 (R u121 Z2997 121) 126),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u38 Z1928 38),Z3378,(R Z6024 u116 116)⟩,⟨Z1119,(R Z2316 u61 61),Z3738,Z6352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6757,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1547 u90 90) u93 93),Z2669,(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),(R Z7034 u116 116),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1765,(R (R Z3092 u58 58) u64 64),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z7688 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2016 71),Z3446,Z6078⟩,⟨(R u7 Z1146 7),(R u62 (R u38 Z2368 38) 62),Z3806,(R Z6444 u116 116)⟩⟩,⟨⟨⟨Z287,Z6859,Z287,Z287⟩,Z1598,(R u120 Z2857 120),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z7131 u28 28),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1823,(R u126 Z3207 126),Z5467⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7801 u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2131 u107 107),Z3564,Z6208⟩,⟨(R Z1206 u56 56),(R (R u112 (R Z2501 u104 104) 112) u128 128),Z3866,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6888,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1656 u80 80) u128 128),(R u121 Z2951 121),Z5000⟩,⟨⟨Z667,(R Z7170 u116 116),Z667,Z667⟩,Z1846,Z3318,Z5968⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2188,Z3645,(R Z6276 u104 104)⟩,⟨(R (R Z1363 u25 25) u28 28),Z2576,(R (R Z4741 u12 12) u76 76),(R Z6584 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6610 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1373,Z2605,(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z335 7),Z6893,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u1 Z1666 1),(R u121 Z2956 121),Z5030⟩,⟨⟨(R Z702 u80 80),Z7275,(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R Z1867 u104 104) u116 116),Z3326,Z5988⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u43 Z2207 43),Z3691,(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6716 u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1442 u84 84) u90 90),Z2655,(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z6939 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1741,(R u57 (R u43 Z3030 43) 57),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z7522 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1977,Z3388,Z6040⟩,⟨Z1126,Z2336,Z3776,Z6368⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z6787 u80 80),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,Z1558,(R (R Z2692 u20 20) u56 56),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z7061,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1797,(R (R Z3118 u116 116) u128 128),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z7739 u28 28) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2023 71),Z3501,Z6136⟩,⟨(R u71 Z1163 71),(R u126 (R u112 Z2390 112) 126),Z3833,Z6460⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6867 u116 116),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1604,(R Z2877 u117 117),Z4961⟩,⟨⟨Z632,(R Z7143 u116 116),Z632,Z632⟩,Z1828,Z3231,Z5508⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z7822,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,Z2149,Z3589,Z6232⟩,⟨(R u120 Z1224 120),Z2507,Z3876,(R Z6548 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6644,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1381,Z2611,(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z340 7),Z6897,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1692 65),(R u121 Z2960 121),Z5046⟩,⟨⟨(R u7 Z710 7),(R (R Z7297 u28 28) u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u53 (R u38 Z1879 38) 53),Z3353,Z5998⟩,⟨Z1103,(R u43 Z2250 43),Z3707,(R Z6316 u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6732,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 Z1461 29),Z2659,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z6992 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1758,(R u121 Z3045 121),(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R Z779 u12 12),(R Z7588 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1987 7),Z3425,Z6052⟩,⟨(R u7 Z1132 7),Z2346,Z3783,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6822,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1578,(R u126 (R u120 Z2813 120) 126),(R (R Z4896 u12 12) u76 76)⟩,⟨⟨Z493,(R (R Z7072 u28 28) u80 80),Z493,Z493⟩,(R (R Z1815 u67 67) u107 107),(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z5256⟩,⟨⟨(R u26 Z873 26),(R (R Z7749 u28 28) u104 104),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u57 Z2089 57),Z3545,(R Z6176 u80 80)⟩,⟨(R u71 Z1171 71),(R u112 Z2429 112),Z3858,Z6484⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z6876 u104 104) u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u120 (R Z2928 u104 104) 120) u128 128),Z4983⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z7156 u116 116),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,Z1832,Z3254,Z5631⟩,⟨⟨Z961,(R Z7840 u116 116),Z961,Z961⟩,(R Z2159 u58 58),Z3611,Z6248⟩,⟨(R u121 Z1277 121),(R u121 Z2535 121),Z3881,(R Z6560 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6664,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1388,Z2620,(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z344 7),(R Z6902 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1700 65),(R u121 Z2964 121),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z7404 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3372,(R Z6012 u104 104)⟩,⟨Z1113,(R u112 Z2285 112),Z3713,(R (R Z6332 u80 80) u104 104)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6742,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u126 Z1541 126),(R Z2663 u116 116),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨Z436,Z7019,Z436,Z436⟩,Z1762,(R u121 Z3057 121),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z7643 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1995 7),Z3441,(R Z6064 u28 28)⟩,⟨(R u7 Z1141 7),(R u62 Z2358 62),Z3799,Z6428⟩⟩,⟨⟨⟨Z247,(R (R Z6846 u28 28) u116 116),Z247,Z247⟩,Z1588,(R u53 Z2837 53),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7106,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1819,(R u126 Z3204 126),Z5312⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7766 u28 28) u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2119 121),Z3550,(R Z6194 u28 28)⟩,⟨Z1182,(R u112 Z2437 112),Z3862,Z6508⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6885,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1643,(R u57 Z2940 57),Z4992⟩,⟨⟨Z654,(R Z7164 u104 104),Z654,Z654⟩,Z1836,(R Z3260 u128 128),Z5956⟩,⟨(R Z969 u67 67),Z2183,Z3619,Z6260⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2548 121),(R (R Z4736 u12 12) u76 76),Z6572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6704 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1392,Z2633,(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z6922 u28 28),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,Z1712,(R u57 Z3019 57),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z7468 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u38 Z1931 38),Z3382,Z6028⟩,⟨Z1121,(R Z2320 u61 61),Z3739,Z6356⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6758,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1553,Z2674,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z473,Z7046,Z473,Z473⟩,(R u43 Z1770 43),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z7734 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2018 71),Z3469,(R Z6082 u104 104)⟩,⟨(R u7 Z1148 7),(R u126 (R u112 Z2377 112) 126),Z3823,Z6448⟩⟩,⟨⟨⟨Z290,(R Z6861 u116 116),Z290,Z290⟩,(R Z1600 u93 93),(R u120 Z2858 120),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z599,(R (R Z7132 u28 28) u104 104),Z599,Z599⟩,Z1824,(R u126 Z3208 126),Z5468⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7808 u104 104),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2140,Z3566,Z6212⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R u112 (R Z2503 u80 80) 112) u128 128),Z3868,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6889,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1657 u80 80) u128 128),(R u121 Z2952 121),Z5013⟩,⟨⟨Z683,(R Z7195 u80 80),Z683,Z683⟩,Z1848,Z3319,(R Z5972 u80 80)⟩,⟨(R (R Z1070 u69 69) u93 93),(R u43 Z2194 43),Z3649,(R Z6288 u116 116)⟩,⟨Z1368,(R (R Z2581 u54 54) u58 58),(R (R Z4745 u12 12) u76 76),Z6592⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19044 ok19044)
