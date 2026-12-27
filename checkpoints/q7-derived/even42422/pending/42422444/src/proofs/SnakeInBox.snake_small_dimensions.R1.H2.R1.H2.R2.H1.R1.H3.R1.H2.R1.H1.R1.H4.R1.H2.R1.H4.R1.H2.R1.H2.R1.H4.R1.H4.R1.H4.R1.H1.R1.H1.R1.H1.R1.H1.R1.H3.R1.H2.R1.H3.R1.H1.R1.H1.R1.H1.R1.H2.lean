import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16383 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123159530176596) (lf 90117) (lf 90117)) (lf 12953559197) (lf 57731273269289) (lf 105557411659787)) (node (node (lf 2214731785) (lf 828759097586614280) (lf 2214731785) (lf 2214731785)) (lf 57730333745223) (lf 7986798647) (lf 85769021210652)) (node (node (lf 1279039888305586188) (lf 909818395200405542) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 12544308436063486509076) (lf 3178785) (lf 9150404810258172526636)) (node (lf 1351139265060642828) (lf 15034212570) (lf 3359067) (lf 868404))) (node (node (node (lf 106663500726404) (lf 125351439925334) (lf 106663500726404) (lf 106663500726404)) (lf 4765294659) (lf 892973) (lf 12885426187)) (node (node (lf 14161207443) (lf 999873891047030792) (lf 14161207443) (lf 14161207443)) (lf 119310502125705) (lf 1007675) (lf 1026915279751708712)) (node (node (lf 4228112411) (lf 855785095410728998) (lf 4228112411) (lf 4228112411)) (lf 1777753) (lf 3457325) (lf 1026915280154820652)) (node (lf 35737416605737) (lf 15101313244) (lf 3228009) (lf 9150593966940080570422))) (node (node (node (lf 73735) (lf 1026943867457142880) (lf 73735) (lf 73735)) (lf 6778593349) (lf 974899) (lf 15033171979)) (node (node (lf 10256777031044682629126) (lf 666609717644263436) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 5436383245) (lf 3260675) (lf 12214255656)) (node (node (lf 15235113123) (lf 1071965575314260038) (lf 15235113123) (lf 15235113123)) (lf 136903762026697) (lf 3522875) (lf 1116998268757737524)) (node (lf 1387172460461703188) (lf 13134604257418583777378) (lf 3408249) (lf 119859653066816))) (node (node (node (lf 80999653353768227677749252) (lf 1130494776270176282) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 98530627489893313900199942) (lf 2056403) (lf 94568469331996)) (node (node (lf 85231410240267290920763402) (lf 101164465651724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12396644407632502259728) (lf 3293455) (lf 15033172008)) (node (lf 26940786663433) (lf 121510733373595) (lf 3490125) (lf 125351037157428)) (node (lf 16711622839) (lf 131407143526599) (lf 1008892084880637963) (lf 123158724870216)))) (node (node (node (node (lf 286731) (lf 1117009263874359380) (lf 286731) (lf 286731)) (lf 1432179320012849182) (lf 66527500509225) (lf 119852807651339)) (node (node (lf 5436219409) (lf 101164197412872) (lf 5436219409) (lf 5436219409)) (lf 57729796874309) (lf 16577781943) (lf 1026906484061798428)) (node (node (lf 121506572181645) (lf 909823892758544432) (lf 121506572181645) (lf 121506572181645)) (lf 9003002018649834406084) (lf 3326241) (lf 8412616112101741101100)) (node (lf 8707709976289488486540) (lf 1843297) (lf 3539291) (lf 8412616117599299239990))) (node (node (node (lf 1409392645) (lf 15435874390) (lf 1409392645) (lf 1409392645)) (lf 5033746499) (lf 1957999) (lf 116554004594699)) (node (node (lf 1220629) (lf 738671712144621580) (lf 1220629) (lf 1220629)) (lf 118760746287240) (lf 208915397509228) (lf 109955995041832)) (node (node (lf 53330676293661) (lf 101166210482214) (lf 53330676293661) (lf 53330676293661)) (lf 53332287348809) (lf 3244337) (lf 1116987273641803820)) (node (lf 1581233) (lf 7181475939) (lf 3506539) (lf 126456051843126))) (node (node (node (lf 9740061023700435124228) (lf 15033253984) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125907571876035) (lf 811091) (lf 15301640203)) (node (node (lf 10134659209) (lf 7305604284502109274124) (lf 10134659209) (lf 10134659209)) (lf 1495254455284170764) (lf 3449251) (lf 1026930672914726952)) (node (node (lf 125355869642914) (lf 999906875724660804) (lf 125355869642914) (lf 125355869642914)) (lf 15101272265) (lf 3408193) (lf 1008916274136809524)) (node (lf 34638307581975) (lf 1099008066820260036) (lf 3539321) (lf 12885770304))) (node (node (node (lf 11543879812) (lf 1130534358689366042) (lf 11543879812) (lf 11543879812)) (lf 13423403202) (lf 9224480056518695862450) (lf 10469408796)) (node (node (lf 120409073868947) (lf 909817294615035924) (lf 120409073868947) (lf 120409073868947)) (lf 6107619411) (lf 3227927) (lf 868392)) (node (lf 1333122667527872550) (lf 9224371956933029675210) (lf 3293521) (lf 119853881704500)) (node (lf 34638576115739) (lf 135805189808295) (lf 125351036780555) (lf 126457259802696)))) (node (node (node (node (lf 548899) (lf 1117012562409111638) (lf 548899) (lf 548899)) (lf 1581121) (lf 109412288176133265261609002) (lf 136347495333899)) (node (node (lf 3422724115) (lf 882780300735184904) (lf 3422724115) (lf 3422724115)) (lf 57729259970569) (lf 1693419988264583256) (lf 10469851164)) (node (node (lf 990895282651873420) (lf 12349374568) (lf 990895282651873420) (lf 990895282651873420)) (lf 9003002018649834291348) (lf 3260711) (lf 94565114232876)) (node (lf 1958065) (lf 53332287299617) (lf 3514795) (lf 954863183674900534))) (node (node (node (lf 11074084997) (lf 1008926170412744794) (lf 11074084997) (lf 11074084997)) (lf 15235326147) (lf 1949932) (lf 14227767307)) (node (node (lf 10182836931262867980292) (lf 828743704692031500) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1663170) (lf 1941693) (lf 125351036878888)) (node (node (lf 10625756967207516225552) (lf 1071957877524906022) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 66526963769429) (lf 3424565) (lf 100061329932340)) (node (lf 3959857203) (lf 6913024035) (lf 3285391) (lf 116560715481146))) (node (node (node (lf 13490004101) (lf 15301689444) (lf 13490004101) (lf 13490004101)) (lf 125907571875973) (lf 2007267) (lf 16643981319)) (node (node (lf 14564139159) (lf 765702106002046988) (lf 14564139159) (lf 14564139159)) (lf 7449747535) (lf 3260681) (lf 1026937269984591912)) (node (node (lf 125355869642884) (lf 972886377069412422) (lf 125355869642884) (lf 125355869642884)) (lf 1794139) (lf 3162439) (lf 981901273039798324)) (node (lf 101717107859607) (lf 1892455) (lf 3391869) (lf 9150539933640156676168))) (node (node (node (lf 647185) (lf 134702523793446) (lf 647185) (lf 647185)) (lf 15436669122) (lf 958517) (lf 819740901202378780)) (node (node (lf 1286173) (lf 101165136740374) (lf 1286173) (lf 1286173)) (lf 14295916691) (lf 3162395) (lf 981879282806980652)) (node (lf 10994736881380117200906) (lf 14832853205) (lf 3424597) (lf 123152416636980)) (node (lf 9224227824150620029098) (lf 1108012517094375590) (lf 864785690750451723) (lf 1035944469373567060)))) (node (node (node (node (lf 1597573) (lf 123152416637014) (lf 1597573) (lf 1597573)) (lf 175926222913568) (lf 893035) (lf 1008906378532012043)) (node (node (lf 12013707411) (lf 972852292208951304) (lf 12013707411) (lf 12013707411)) (lf 57730333745161) (lf 1121531563521802424) (lf 900814488306286632)) (node (node (lf 2214846487) (lf 122056797306960) (lf 2214846487) (lf 2214846487)) (lf 47834326425623) (lf 3522857) (lf 8412724198492798189612)) (node (lf 1564839) (lf 1585320401054597152) (lf 3506533) (lf 8412697182392592056374))) (node (node (node (lf 13221601413) (lf 1117012562409242714) (lf 13221601413) (lf 13221601413)) (lf 14161633475) (lf 1933488) (lf 119853881704459)) (node (node (lf 14295474325) (lf 7453151215494289850380) (lf 14295474325) (lf 14295474325)) (lf 5436432397) (lf 3187075) (lf 900819985864507432)) (node (node (lf 11476967587) (lf 891820490707484740) (lf 11476967587) (lf 11476967587)) (lf 12691900407449987498056) (lf 3359031) (lf 100062672109620)) (node (lf 12282388627) (lf 15504007363) (lf 3359091) (lf 9150485886046581620800))) (node (node (node (lf 352267) (lf 16643981418) (lf 352267) (lf 352267)) (lf 1026930679425286276) (lf 2023651) (lf 819740897712603164)) (node (node (lf 118759605059720) (lf 828753600296828940) (lf 118759605059720) (lf 118759605059720)) (lf 7449731143) (lf 3162383) (lf 125351037157416)) (node (node (lf 10847144912192706764806) (lf 122052770775120) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12765696389844702937114) (lf 3490121) (lf 1117009263874179124)) (node (lf 9076653869361651925158) (lf 61029808365639) (lf 3506557) (lf 13422477384))) (node (node (node (lf 9961593097067841011718) (lf 5460866824533992112136) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 40136939708425) (lf 8121147495) (lf 8412670146501176623132)) (node (node (lf 18143888187405) (lf 111061680865312) (lf 18143888187405) (lf 18143888187405)) (lf 48933972254741) (lf 3375389) (lf 1116987273641361452)) (node (lf 59926672416781) (lf 14832803997) (lf 3424599) (lf 1117018059967332404)) (node (lf 12953559227) (lf 57731273498697) (lf 1008900880973791243) (lf 119860995244116))))) (node (node (node (node (node (lf 155653) (lf 1026937270387376212) (lf 155653) (lf 155653)) (lf 12684992669) (lf 66527500738633) (lf 109955995041803)) (node (node (lf 5435957257) (lf 882806691161735176) (lf 5435957257) (lf 5435957257)) (lf 48933166964745) (lf 7986667575) (lf 1116978477548617756)) (node (node (lf 86322065875085) (lf 101166479605802) (lf 86322065875085) (lf 86322065875085)) (lf 117112149942421) (lf 3211553) (lf 100067101294636)) (node (lf 97318390292645) (lf 15034212570) (lf 3391835) (lf 16643981364))) (node (node (node (lf 872488965) (lf 1117018059967332438) (lf 872488965) (lf 872488965)) (lf 5033730115) (lf 1941733) (lf 1008916274136809483)) (node (node (lf 12013756563) (lf 5534689831825006821388) (lf 12013756563) (lf 12013756563)) (lf 119310502109321) (lf 2056411) (lf 94565113888808)) (node (node (lf 4228112407) (lf 882806693175001126) (lf 4228112407) (lf 4228112407)) (lf 53332287348821) (lf 3506477) (lf 9150611975841031946284)) (node (lf 1369121227708629008) (lf 15101313240) (lf 3359083) (lf 123157516910646))) (node (node (node (lf 188423) (lf 9150612004428334268512) (lf 188423) (lf 188423)) (lf 55531042054213) (lf 1007715) (lf 125351439925259)) (node (node (lf 84023517546408279781031942) (lf 8781316788803793485836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1495254455284219972) (lf 3285391) (lf 102261695397928)) (node (node (lf 125905692565667) (lf 111063023091786) (lf 125905692565667) (lf 125905692565667)) (lf 14564368585) (lf 3244351) (lf 12885426228)) (node (lf 169332575739924) (lf 13134604255219359170628) (lf 3424633) (lf 8412724209487914467392))) (node (node (node (lf 95118293049477) (lf 1130496975293464602) (lf 95118293049477) (lf 95118293049477)) (lf 98531217785703672605851654) (lf 1859795) (lf 819740897712701468)) (node (node (lf 85232590831888008332066826) (lf 8191264172823892541452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1728595) (lf 3326223) (lf 125351439925288)) (node (lf 57727649128487) (lf 122610245066955) (lf 3178833) (lf 136347495612468)) (node (lf 16711688377) (lf 127008828350631) (lf 1116978477548142603) (lf 1026930673317609544)))) (node (node (node (node (lf 548875) (lf 14227947604) (lf 548875) (lf 548875)) (lf 106115691405495) (lf 13282128667113555558440) (lf 123151745187851)) (node (node (lf 1204243) (lf 882780299124572168) (lf 1204243) (lf 1204243)) (lf 44535120437257) (lf 2039929) (lf 9150611967044938924060)) (node (node (lf 846763051944411276) (lf 104465954013246) (lf 846763051944411276) (lf 846763051944411276)) (lf 9003002018649834406036) (lf 3162407) (lf 900814490588217388)) (node (lf 1450155) (lf 53332690018385) (lf 3318163) (lf 109963377180726))) (node (node (node (lf 4630683653) (lf 868438) (lf 4630683653) (lf 4630683653)) (lf 13356277955) (lf 1648378493627318350) (lf 116555346771979)) (node (node (lf 46732801122323) (lf 6124985642184786214924) (lf 46732801122323) (lf 46732801122323)) (lf 1663051) (lf 2056429) (lf 116553870114856)) (node (node (lf 53330676293649) (lf 972878685722574886) (lf 53330676293649) (lf 53330676293649)) (lf 66526963769431) (lf 3309873) (lf 11543593004)) (node (lf 12953460909) (lf 6778806307) (lf 3539307) (lf 1116992771199942710))) (node (node (node (lf 9740205138888510980100) (lf 136354475212896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 125908377182403) (lf 811059) (lf 15435874315)) (node (node (lf 14563860629) (lf 8191048000041778364428) (lf 14563860629) (lf 14563860629)) (lf 5436465227) (lf 3178761) (lf 13422362664)) (node (node (lf 1026915284114751620) (lf 107759119499332) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16711950553) (lf 3440961) (lf 1026930672914726964)) (node (lf 11437512784544503578662) (lf 1099008066820260004) (lf 3187075) (lf 136352327729216))) (node (node (node (lf 11544002701) (lf 12349374587) (lf 11544002701) (lf 11544002701)) (lf 126457260597442) (lf 991349) (lf 7822239228152575868956)) (node (node (lf 119857237680274) (lf 828753600833699860) (lf 119857237680274) (lf 119857237680274)) (lf 5839151123) (lf 3277079) (lf 16643981352)) (node (lf 1333122667058085896) (lf 9224371956933029675162) (lf 3342673) (lf 1117012562409111604)) (node (lf 34638576050203) (lf 1108016365720846534) (lf 327691) (lf 13422641224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469718) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35738356162593) (lf 109412288167125515646877738) (lf 425995)) (node (node (lf 5570207763) (lf 891787498379329544) (lf 5570207763) (lf 5570207763)) (lf 57730333810761) (lf 1693419988130267224) (lf 136349911810076)) (node (node (lf 8117414155484147122316) (lf 909831589339938878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 52232775721031) (lf 3309863) (lf 11543429164)) (node (lf 1400999) (lf 1585320401457315920) (lf 3391845) (lf 9150539923744552026166))) (node (node (node (lf 13221568645) (lf 123159932829786) (lf 13221568645) (lf 13221568645)) (lf 13624729795) (lf 15973843120) (lf 123151745466379)) (node (node (lf 10182981046450943836164) (lf 7010429357724455305228) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1786059) (lf 1810621) (lf 7113965608)) (node (node (lf 1335331) (lf 891803992664358950) (lf 1335331) (lf 1335331)) (lf 66526426865737) (lf 3473717) (lf 981884780365135924)) (node (lf 3959873587) (lf 15504023779) (lf 3309935) (lf 125356808634426))) (node (node (node (lf 13422895236) (lf 136354743648356) (lf 13422895236) (lf 13422895236)) (lf 125908377182341) (lf 2007251) (lf 16643981323)) (node (node (lf 12416360585) (lf 101166076755980) (lf 12416360585) (lf 12416360585)) (lf 5302214727) (lf 3293449) (lf 116555346772008)) (node (node (lf 56628540153895) (lf 108858631127110) (lf 56628540153895) (lf 56628540153895)) (lf 52232909840411) (lf 3227975) (lf 1008922871206674484)) (node (lf 135802102669463) (lf 61029942616135) (lf 3416479) (lf 116561655005256))) (node (node (node (lf 253963) (lf 101166210834470) (lf 253963) (lf 253963)) (lf 1646665) (lf 2040053) (lf 9150404801462079504412)) (node (node (lf 18143888236565) (lf 855768595756744730) (lf 18143888236565) (lf 18143888236565)) (lf 14698569875) (lf 3195163) (lf 1008900880973856812)) (node (lf 102266125508770) (lf 14832853149) (lf 3473749) (lf 1117015860944044084)) (node (lf 9224227824150620029082) (lf 1108016365720617126) (lf 954857684640038923) (lf 1117009263874195540)))) (node (node (node (node (lf 1335443) (lf 1117015860944044118) (lf 1335443) (lf 1335443)) (lf 106115624304816) (lf 7315742765) (lf 1116994970222805003)) (node (node (lf 14161191059) (lf 999873890375827464) (lf 14161191059) (lf 14161191059)) (lf 99135754527527676485877828) (lf 136905573990584) (lf 954857684640038952)) (node (node (lf 4228128799) (lf 999917875538673752) (lf 4228128799) (lf 4228128799)) (lf 52232641372183) (lf 3195179) (lf 1008900881645305900)) (node (lf 1958055) (lf 123710025212121) (lf 3539301) (lf 981884781439172662))) (node (node (node (lf 11074183301) (lf 14630600794) (lf 11074183301) (lf 11074183301)) (lf 15235375299) (lf 1007735) (lf 1117012562409111563)) (node (node (lf 14295408773) (lf 666609716033650700) (lf 14295408773) (lf 14295408773)) (lf 7315480645) (lf 3195139) (lf 954863182198259752)) (node (node (lf 12013838499) (lf 909834889216999492) (lf 12013838499) (lf 12013838499)) (lf 123709622493385) (lf 3359035) (lf 12214255668)) (node (lf 12550824099) (lf 15504007331) (lf 3424627) (lf 109964048269376))) (node (node (node (lf 614411) (lf 1103463281961631756) (lf 614411) (lf 614411)) (lf 1026937276495052932) (lf 2023635) (lf 1026906483658653724)) (node (node (lf 118759605043336) (lf 7453250294686092181516) (lf 118759605043336) (lf 118759605043336)) (lf 7449862223) (lf 3211535) (lf 704552)) (node (lf 10847144912192639614982) (lf 12765696388194831515674) (lf 3195211) (lf 14227767348)) (node (lf 9076653868811560468630) (lf 61029808136231) (lf 3539325) (lf 8265123239698251857992))) (node (node (node (lf 1140957193) (lf 101166076723208) (lf 1140957193) (lf 1140957193)) (lf 48933703852103) (lf 8121147479) (lf 9150539909450900865052)) (node (node (lf 1279039888305635348) (lf 101166210138144) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 12544308436063486623812) (lf 3440925) (lf 11543150636)) (node (lf 1351106279510458380) (lf 1826911) (lf 3490135) (lf 15301640244)) (node (lf 12685107373) (lf 57731273498665) (lf 1026915279751708683) (lf 8412724220483030745172))))) (node (node (node (node (node (lf 286725) (lf 125358553464916) (lf 286725) (lf 286725)) (lf 1564735) (lf 66527500738601) (lf 116553870114827)) (node (node (lf 3288604689) (lf 891813890416492552) (lf 3288604689) (lf 3288604689)) (lf 57729259986953) (lf 16712130791) (lf 119857237147676)) (node (node (lf 121506572230797) (lf 909820594223661098) (lf 121506572230797) (lf 121506572230797)) (lf 119311307415701) (lf 3244321) (lf 8412580083304722071596)) (node (lf 97318390243469) (lf 1835231) (lf 3440987) (lf 8412553067204515938358))) (node (node (node (lf 1409359877) (lf 15301640278) (lf 1409359877) (lf 1409359877)) (lf 5570601027) (lf 1941677) (lf 109958276907019)) (node (node (lf 14161240211) (lf 5682263784414951669772) (lf 14161240211) (lf 14161240211)) (lf 118760746303684) (lf 2056379) (lf 11543085096)) (node (node (lf 6375596055) (lf 891813892429758502) (lf 6375596055) (lf 6375596055)) (lf 48934106603593) (lf 3522861) (lf 125355869110316)) (node (lf 1369129474381381648) (lf 15101296856) (lf 3441003) (lf 1026920777712959542))) (node (node (node (lf 319495) (lf 125359358771296) (lf 319495) (lf 319495)) (lf 6778691653) (lf 1007699) (lf 1117018059967332363)) (node (node (lf 12282159251) (lf 6125012663782550487052) (lf 12282159251) (lf 12282159251)) (lf 1495254455284219916) (lf 3318163) (lf 12482723880)) (node (node (lf 125905692565637) (lf 999917876880851032) (lf 125905692565637) (lf 125905692565637)) (lf 16711885013) (lf 3277119) (lf 954873077803057204)) (node (lf 1499191) (lf 13134604257418382426180) (lf 3449251) (lf 9150611986836148224064))) (node (node (node (lf 94568470126724) (lf 1130512368456482842) (lf 94568470126724) (lf 94568470126724)) (lf 98531217821735768226848774) (lf 1859763) (lf 85769020932124)) (node (node (lf 85232590957989897410068490) (lf 7010456383720266088468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5839167571) (lf 3195157) (lf 15301640232)) (node (lf 57727112241161) (lf 122610245001371) (lf 3244369) (lf 704564)) (node (lf 136352328261814) (lf 135805726941383) (lf 10469212171) (lf 9150611991234194735176)))) (node (node (node (node (lf 286739) (lf 136353669906516) (lf 286739) (lf 286739)) (lf 12819325111) (lf 61030076604459) (lf 125351036878859)) (node (node (lf 1543675923) (lf 7969876220142187741192) (lf 1543675923) (lf 1543675923)) (lf 57730333745221) (lf 13872496543863466164312) (lf 125354795368476)) (node (node (lf 990878240020267148) (lf 107764488896580) (lf 990878240020267148) (lf 990878240020267148)) (lf 9002984002601856041108) (lf 3211559) (lf 954857686116761644)) (node (lf 1450151) (lf 53332690018337) (lf 3408225) (lf 8265096208204882935862))) (node (node (node (lf 9463472261) (lf 16643981398) (lf 9463472261) (lf 9463472261)) (lf 13624713411) (lf 201218077802574) (lf 1117009263874179083)) (node (node (lf 46732801187861) (lf 6272559594774731063308) (lf 46732801187861) (lf 46732801187861)) (lf 7181393995) (lf 2007277) (lf 5771788328)) (node (node (lf 10625612834976808796176) (lf 999900283486847014) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 66526426882121) (lf 3375413) (lf 136350985551916)) (node (lf 1466419) (lf 7181492323) (lf 3162479) (lf 12214681654))) (node (node (node (lf 79791760605864921497911300) (lf 126459138850916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125908377215173) (lf 679987) (lf 136347495776267)) (node (node (lf 12416376969) (lf 8781343810401557757964) (lf 12416376969) (lf 12416376969)) (lf 5436465223) (lf 3211529) (lf 116554004594728)) (node (node (lf 125355399856260) (lf 972885278631592004) (lf 125355399856260) (lf 125355399856260)) (lf 16711885001) (lf 3522881) (lf 13422362676)) (node (lf 11437512780695877238806) (lf 9003074083391570215076) (lf 3219847) (lf 954873077937373256))) (node (node (node (lf 94568470126724) (lf 11006861416) (lf 94568470126724) (lf 94568470126724)) (lf 126457260597442) (lf 958565) (lf 819740899860201500)) (node (node (lf 119859250954395) (lf 101165002522644) (lf 119859250954395) (lf 119859250954395)) (lf 14698586323) (lf 3293463) (lf 864785690750517292)) (node (lf 1400875) (lf 9224362949183415074970) (lf 3375445) (lf 14630469684)) (node (lf 11585104749883086422042) (lf 1108016365720846502) (lf 94561490010123) (lf 136352864600136)))) (node (node (node (node (lf 1204357) (lf 1026943867054456918) (lf 1204357) (lf 1204357)) (lf 175926223028272) (lf 1941613) (lf 864791188308672523)) (node (node (lf 1812127763) (lf 7969885227341442498568) (lf 1812127763) (lf 1812127763)) (lf 48933703852041) (lf 136905708437720) (lf 94561490010152)) (node (node (lf 990895282651824268) (lf 999907979934023750) (lf 990895282651824268) (lf 990895282651824268)) (lf 52232775720983) (lf 3326247) (lf 981879283881033772)) (node (lf 1564843) (lf 1585320401457315872) (lf 3424613) (lf 116560447045686))) (node (node (node (lf 10000375941) (lf 125358956118106) (lf 10000375941) (lf 10000375941)) (lf 14161600707) (lf 15973843120) (lf 7114244107)) (node (node (lf 14295408787) (lf 7231790286609372577804) (lf 14295408787) (lf 14295408787)) (lf 14631395522) (lf 1126034063100707004) (lf 426024)) (node (node (lf 2886000675) (lf 972868785957175334) (lf 2886000675) (lf 2886000675)) (lf 66526963769417) (lf 3506485) (lf 1008906378532012084)) (node (lf 12550856883) (lf 15369789635) (lf 3342703) (lf 12483117114))) (node (node (node (lf 106507) (lf 15435907174) (lf 106507) (lf 106507)) (lf 1026937276696404162) (lf 2007219) (lf 774704900767809564)) (node (node (lf 14563844233) (lf 909817294078165004) (lf 14563844233) (lf 14563844233)) (lf 7449731147) (lf 3326217) (lf 14227767336)) (node (node (lf 10846928731713944436742) (lf 972886378143219782) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 12765696389844703002698) (lf 3260743) (lf 1026937269984591924)) (node (lf 105015642841239) (lf 61029942616103) (lf 3441021) (lf 1008916274136924232))) (node (node (node (lf 647179) (lf 138001058676774) (lf 647179) (lf 647179)) (lf 44535120453701) (lf 2007269) (lf 9150422815860589019164)) (node (node (lf 18143888236557) (lf 765702106941571098) (lf 18143888236557) (lf 18143888236557)) (lf 1744981) (lf 3244315) (lf 1026915279751774252)) (node (lf 1417261) (lf 15101305045) (lf 3490133) (lf 15033172020)) (node (lf 9224227824150619963546) (lf 9076870067985174806694) (lf 94563771711499) (lf 14227783764)))) (node (node (node (node (lf 1597587) (lf 15033172054) (lf 1597587) (lf 1597587)) (lf 106115490054320) (lf 893029) (lf 12482723851)) (node (node (lf 10403111059) (lf 74773770665992) (lf 10403111059) (lf 10403111059)) (lf 119310502125765) (lf 1007723) (lf 94563771711528)) (node (node (lf 6375612447) (lf 828755801064947750) (lf 6375612447) (lf 6375612447)) (lf 103367511432038939215151174) (lf 3375405) (lf 9150593961442522431532)) (node (lf 1958079) (lf 123709958095064) (lf 3408231) (lf 119858981978166))) (node (node (node (lf 13221666949) (lf 136354072559706) (lf 13221666949) (lf 13221666949)) (lf 1613893) (lf 974947) (lf 14630469643)) (node (node (lf 954848892909928580) (lf 7969660049559096819724) (lf 954848892909928580) (lf 954848892909928580)) (lf 5033730061) (lf 3227907) (lf 1026920777309929512)) (node (node (lf 15235063971) (lf 107764488208452) (lf 15235063971) (lf 15235063971)) (lf 136904298930389) (lf 3440955) (lf 12482723892)) (node (lf 12550824083) (lf 1876069) (lf 3506547) (lf 116561118134336))) (node (node (node (lf 1155085) (lf 1130484879725854732) (lf 1155085) (lf 1155085)) (lf 1026937276696404100) (lf 2023603) (lf 85769020833820)) (node (node (lf 1269787) (lf 882806691430170636) (lf 1269787) (lf 1269787)) (lf 6510223439) (lf 3244303) (lf 14630469672)) (node (lf 15503646887) (lf 104576584825607806998102042) (lf 3342667) (lf 119852807929908)) (node (lf 12953526455) (lf 108203214782563847118798886) (lf 3383707) (lf 119860189937736))) (node (node (node (lf 2214731789) (lf 909817293809729544) (lf 2214731789) (lf 2214731789)) (lf 57729796874311) (lf 8121147447) (lf 116558702215196)) (node (node (lf 1279039888305635340) (lf 12348686368) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 12544308436063486623764) (lf 3490077) (lf 8412535047308448284716)) (node (lf 1351139265060642858) (lf 53332690034775) (lf 3227993) (lf 15435874356)) (node (lf 12685107357) (lf 66527500755017) (lf 94565113888779) (lf 8486511196778003169364))))) (node (node (node (node (node (lf 548869) (lf 126458065109076) (lf 548869) (lf 548869)) (lf 35738356244535) (lf 57731139051561) (lf 5771788299)) (node (node (lf 5436088337) (lf 101164197216264) (lf 5436088337) (lf 5436088337)) (lf 48933703852101) (lf 16712130743) (lf 8412724189696705167388)) (node (node (lf 103914386137229) (lf 101166882258992) (lf 103914386137229) (lf 103914386137229)) (lf 121510330671253) (lf 3277089) (lf 9150449846254446313516)) (node (lf 8707709976289488486564) (lf 1827034) (lf 3490139) (lf 9150422830154240180278))) (node (node (node (lf 4630585349) (lf 126450951569494) (lf 4630585349) (lf 4630585349)) (lf 6644342851) (lf 15906676909) (lf 13422362635)) (node (node (lf 7748434236364146507923) (lf 666609712812425228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 118760746303624) (lf 1007725) (lf 100059182432296)) (node (node (lf 53330676293663) (lf 909828290939273254) (lf 53330676293663) (lf 53330676293663)) (lf 66526426882133) (lf 3178801) (lf 126455380754476)) (node (lf 1450157) (lf 6913040483) (lf 3457387) (lf 125356540198966))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (lf 117111478853827) (lf 1007667) (lf 15301640199)) (node (node (lf 12215050386) (lf 7010456379322219577356) (lf 12215050386) (lf 12215050386)) (lf 1495254454881517580) (lf 3416479) (lf 12885426216)) (node (node (lf 94569074278532) (lf 972885277557784644) (lf 94569074278532) (lf 94569074278532)) (lf 136904298930377) (lf 3350935) (lf 109956934729780)) (node (lf 34638307680279) (lf 13134604257418583777348) (lf 3506553) (lf 125357211287616))) (node (node (node (lf 10470137988) (lf 1130514567479771162) (lf 10470137988) (lf 10470137988)) (lf 98531217821735768159698950) (lf 1728691) (lf 1116978477548339228)) (node (node (lf 120409073885339) (lf 855765297221861396) (lf 120409073885339) (lf 120409073885339)) (lf 6107603027) (lf 3162391) (lf 15435874344)) (node (lf 57727649128457) (lf 120410684874907) (lf 3260753) (lf 1008926169741606964)) (node (lf 1531963) (lf 131407143297191) (lf 94560953106443) (lf 125357748158536)))) (node (node (node (node (lf 548883) (lf 1008926169741606998) (lf 548883) (lf 548883)) (lf 105565935583414) (lf 109412288176133265261609034) (lf 7113965579)) (node (node (lf 1812111379) (lf 8191237149027105013768) (lf 1812111379) (lf 1812111379)) (lf 48933166948361) (lf 1693419988264583272) (lf 126454307012636)) (node (node (lf 990895282651873428) (lf 12349374544) (lf 990895282651873428) (lf 990895282651873428)) (lf 9003002017000365523092) (lf 3227943) (lf 116559775957036)) (node (lf 1564849) (lf 53332689952801) (lf 3490145) (lf 8412670160794827784246))) (node (node (node (lf 10000343173) (lf 8412724223781565628506) (lf 10000343173) (lf 10000343173)) (lf 14161584323) (lf 1958119) (lf 14227767303)) (node (node (lf 46732801122309) (lf 6493920523659648335884) (lf 46732801122309) (lf 46732801122309)) (lf 99740291233317385788735498) (lf 1941725) (lf 123151745187880)) (node (node (lf 10625756950164884652048) (lf 101166210678822) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 53332287332425) (lf 3391797) (lf 954863182198259764)) (node (lf 3691421747) (lf 6913024067) (lf 3244399) (lf 136351656640566))) (node (node (node (lf 9740205152083120300038) (lf 1117018059967381604) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 117111478853765) (lf 111830139851395718072385586) (lf 868363)) (node (node (lf 14563860617) (lf 855760899175350284) (lf 14563860617) (lf 14563860617)) (lf 6376005711) (lf 3227913) (lf 1008922871206674472)) (node (node (lf 1026915284114751620) (lf 999906876395864132) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1117015867454554312) (lf 3547567) (lf 116554004594740)) (node (lf 101717107957911) (lf 1099008066820014244) (lf 3375485) (lf 8265096218100487585864))) (node (node (node (lf 139275) (lf 101166210785318) (lf 139275) (lf 139275)) (lf 15436677319) (lf 958549) (lf 8412535038512355262492)) (node (node (lf 119859250946194) (lf 828753600967917590) (lf 119859250946194) (lf 119859250946194)) (lf 14295916739) (lf 3326231) (lf 94563771777068)) (node (lf 58827831877675) (lf 15101305051) (lf 3391829) (lf 1026943867054456884)) (node (lf 105015911276699) (lf 1071983720075411622) (lf 819749693805658123) (lf 1008922871206690900)))) (node (node (node (node (lf 1335429) (lf 1035951066443415638) (lf 1335429) (lf 1335429)) (lf 175926223028256) (lf 7315742821) (lf 954863182198259723)) (node (node (lf 10134659219) (lf 891787499989942280) (lf 10134659219) (lf 10134659219)) (lf 57729796874249) (lf 136905708437688) (lf 819749693805658152)) (node (node (lf 2214846491) (lf 999910178957279306) (lf 2214846491) (lf 2214846491)) (lf 48934106488855) (lf 3457321) (lf 119858310889516)) (node (lf 1958059) (lf 1585320401457250336) (lf 3457381) (lf 12214517814))) (node (node (node (lf 11074117765) (lf 126458467762266) (lf 11074117765) (lf 11074117765)) (lf 15235342531) (lf 1949872) (lf 704523)) (node (node (lf 10537312389) (lf 7305577262904345001996) (lf 10537312389) (lf 10537312389)) (lf 5436432453) (lf 3162371) (lf 837769590141796392)) (node (node (lf 11208532131) (lf 101166881767472) (lf 11208532131) (lf 11208532131)) (lf 12691792317210438565960) (lf 3522869) (lf 1026920777309929524)) (node (lf 12282388643) (lf 15369789603) (lf 3482023) (lf 136351925076026))) (node (node (node (lf 221195) (lf 136354877866086) (lf 221195) (lf 221195)) (lf 954873085387358340) (lf 2056439) (lf 85765396955164)) (node (node (lf 14564139145) (lf 972867688861466636) (lf 14564139145) (lf 14564139145)) (lf 6375989319) (lf 3178765) (lf 123151745466408)) (node (node (lf 10847144904496058220550) (lf 118754235842640) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 12765696389844703002650) (lf 3293511) (lf 116555346772020)) (node (lf 135802505322647) (lf 57731273252903) (lf 3473789) (lf 1117002666804428872))) (node (node (node (lf 647199) (lf 118755511042136) (lf 647199) (lf 647199)) (lf 48933166964805) (lf 2007253) (lf 9150485866255372320796)) (node (node (lf 15944730714125) (lf 828753601236353050) (lf 15944730714125) (lf 15944730714125)) (lf 46734814781461) (lf 3293467) (lf 94565113954348)) (node (lf 26941055131661) (lf 15101304989) (lf 3539285) (lf 125351439925300)) (node (lf 9224218816401005428890) (lf 66527500755045) (lf 981879282806915083) (lf 8265123246295321624660)))) (node (node (node (node (lf 1597603) (lf 1035953265466703958) (lf 1597603) (lf 1597603)) (lf 1597507) (lf 7315693613) (lf 954868679756480523)) (node (node (lf 12013723795) (lf 972852293282758664) (lf 12013723795) (lf 12013723795)) (lf 110514274869385) (lf 1007707) (lf 981879282806915112)) (node (node (lf 2080595991) (lf 828759099599880230) (lf 2080595991) (lf 2080595991)) (lf 103367511432038939215151126) (lf 3440941) (lf 123156845821996)) (node (lf 1450033) (lf 123709958095064) (lf 3457383) (lf 8412724203990356328502))) (node (node (node (lf 13221798021) (lf 8486529217773582450784) (lf 13221798021) (lf 13221798021)) (lf 5704851525) (lf 974931) (lf 123152416636939)) (node (node (lf 10256632915856606773254) (lf 8191020978444014092300) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7315529797) (lf 3252619) (lf 100062672109608)) (node (node (lf 12013887651) (lf 108863999836230) (lf 12013887651) (lf 12013887651)) (lf 15101272277) (lf 3506491) (lf 105560230330420)) (node (lf 169332575739954) (lf 107598678076773038304280644) (lf 3252619) (lf 12885606464))) (node (node (node (lf 3020136461) (lf 76974068596748) (lf 3020136461) (lf 3020136461)) (lf 56630687899719) (lf 2056419) (lf 10469310492)) (node (node (lf 50031738724379) (lf 909828289194442764) (lf 50031738724379) (lf 50031738724379)) (lf 6510223433) (lf 3260687) (lf 1026943867054456872)) (node (lf 126456052375714) (lf 122610379350171) (lf 3457357) (lf 123151745466420)) (node (lf 136902151184567) (lf 108203214755541699262988326) (lf 864776894657298443) (lf 9150593976835685220424))) (node (node (node (lf 5435957261) (lf 828753600028393480) (lf 5435957261) (lf 5435957261)) (lf 44535120453641) (lf 7986798679) (lf 1026906483659030556)) (node (node (lf 1279038238836817932) (lf 101166211170342) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12544308434414017740820) (lf 3522845) (lf 819749697295401004)) (node (lf 1351139264859291660) (lf 15034212570) (lf 3277145) (lf 136347495776308)) (node (lf 12953559213) (lf 66527500754985) (lf 1116987273641295883) (lf 9150593983432754987092))))))
set_option maxRecDepth 524288 in
private def p16383 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25d41e2431d863a15362bd844e842f12a42a68216846308c411784688b97072c2e2c5390a5916fe2ea858f0725054602281508973011c25c450f808a143a0aac2cf02a90abe02d82ae8aa7016c2a940b1811e02c22ddc4a5112916de08c89dc8b6b00ec0a345b3852a225a026c0410099012e020804a809f01040274413893a104a208c49d0821103e24e840e86bb127c1ae4359893e0d621aac49f06a90f0e23683c2878b11b41e240e380ae038a072c05701c9098e023826280c301540304261808e0982133c04704cd0996023826482b701140ad4157808a055a0acc04502b1030e02180c28183010c06040bf808602fa0e0c4710381070e23881c2860311bc18042ff88de0bfa17ec46f05f906fe23881be82e301640b8448f88d6123a1adc49f06b50d5e24f835683db12840f6449388d6124a17dc46f05f50f1e23683c6877f11b41df43c188da0f022d8c5c50b7515e62e285788b2b17142ca45ad8ba6174225ec5bf097916862df85a08afb16fc2be45918b9626f225bc5cb096d153e2e585ac8a9b153c2a645418a9e150229bc54f0a6d14962a785248a33153c28c44ff8a9e13fa2c7c5910b1d161e2c885868af716442bd45758b2215d22b0c5910ac115662c8855889fb164427e45a78b6e169a2cfc5b70b3d157e2db855e8b2f16dc2cb44c18bba13022d1c5dd0b45151e2a385b48ad7151c2b5458b8b1616ca2bfc5b10afd141e2d885068977173425d44a98bb612a22eac5d9095117462e884a88b7b175c25445b98baa12a2227c5bd089d13062dc844e8027130400944bd897a004a25dc4bb002512de25b80128093020402080489377025402189ba93b70de44c640e1822e03824dbc471136d276624f89d8879711d41e541f3894a07ca185c47706150dae251836a86db128c1b6436989460da21e4c47507910f3e23a83ce879b11d41e6431188ee0c42186c47706190c2623b8308861f11dc187449788e6125a24cc473093107d625281f483e312940f849a7890a26022a1c23304d101264ed804881c3015c04780f301c114860bf85138a66133e2db8520821b133c2df85290a89042e08684b30215139627285128a1f04840f589a70412143c2df85428abb151c2ae44f18b9613c20a5c1370295146e28d817093cb00c402949a186920e922adc2e912e513762a884ca89571374255455384520aba26fc5cd0ab513760c889a080f301e426f80c089b301e426c84dd0b9616fc26585530096001c13049df8082277a006c1c90019138603c84e113c7162c2d9842c93c301e426e89bf0099277e003804a89c7138c03c49dd80820302157c40d055d12fe02084be937b136403c415182a2055a4d7c1ab0435151610981a482ab0e3c170400d808215142c5851302aa003400289ae8a8b010426984ed137913de2d8854489cb162c27b44db89b601e2058c02500820204079804b09ca02c24edc9c502592766174837d06ad275e0d0821893ab13a4282439f86420e7a4e9c02d00cd01960c2806493a3123c4e7c4a90b82174c2e849cd8a66145e2db85168b07174c2c145c38b8a170a4e5c4e100f115be2e9856e939311c40d881c0936f06c40df44c7898e12a2272c4e50b9a1332255c4ab0871146e03c89b70a35271e2df850e938b14144dfc5bf099d268e021807909be030a29dc5dd0a7525b622784a912da16e2032c03700c9142e2e6851a898b01144df44b98a16144c25c84c50996155c4d149c389ba01e225fc07909b2137425c84bf0996154c4d1c9a3009927062df8552937f04d40ab49bd8092000c05f44c3898601e2274c5bf09d1137e27485bf09b9130e26184de8a57131429549a3800e098a273c5cb09cd13ae03c89a30995130e26184eb017d26b64d6850a9377047c05f49b98b96142a279c5cd09e515462e58550936f173426d49b58a0204ba4d9c4a5094603b24d8c4eb0b6214424d7c0bf0092139c4d6c5cb099526ae28185cd09c926a6262851282a3144c03c84c509c105260a4801702a1269e09a8154934b027407749a38b9613624d0c4ab0861267e115826c933b006400f81468b9f173c254498b931614ea4cdc34508e6078c24c449588e60d0424a49998b8214be2e9852e932f121c4cac47303c2125a4c9c47f04be0c724c7c48708e6078424c439789520e5c4c785d08a73177429c4991869a26024c7c5d30b19263605c810e93171774296495f838214c6254895f0a6112462358490931306bc0a981ca8b7716ec227498789f615c62e285708b0316042ee84f8930b15b44c1c5dd0b012606239849492ff113c2c285c50b7525f62e28530827711bc19282e505f504e609d813912f522560f9819512f5224e11982b485030a0444c827d11290a0644b889d0502224a0fbc4a503f607da4bdc4a503ed25e60ff84b4912f0a4c13d889692ef16c42754975895216544afc5c50ba904f609d813d08d1132621881910871126e239849a842b12a410a85d10ba61522263c5d5099214c42e884c70b82257a4b9c49f055a10644b8c35512df12a42c0896d8bba173a4b5c46b091e0f044b4c5c10b27174c2c9496782fa259625485210b6e175a4b1c49f055a0d6a052c0a501d50bc6235847d09210bbe17782f100412586235895f892211040df495d893e0df4174835485370ca416f829a92b7054c0b4448d88d6123214dc25f0535) (q (ReplayFast.packedGroup 6 0xb1c11e8245048218ac31283590c7e0d0c18482ed0c69147e02b8059142d0d66257860c829f180c257841500ae016c02a805906f6053c2fe84230c8605fc28f851d0a4625f44c1856106b20b1c31c823d048a18ac176860e829f180c1bd8471082a016c02a8059093a10940a785e911b6181c01b806d0952287c2fb460780b6016448245e9884a053c21185e90292015402d88d48bd3064c211841500d200b401b818b00b6015402c8901118a17a430385e6918b21f40b08908829f108c21284b100ae016415882b3003e006411d823306ca053c47a805700aa064c0b98195032e01a40f988cd1192231422e83f587b60fd432545f7895e105402b805b00aa109421185fb142a16a42b08587058e0d6411e82450bee17cc1768ac781720c3a2fec4250bf903f625484ff01f9286e24f863c8c6b016c31a895d0c71183e18780a90385183619d839c8c17039c56b460988e2286a162c5bd0abe0b12303c17f13922852302c1b503b1180e257841500b60154211860f0c1a28542d485610b0e0b1c120860315ba182c302860912ba181a302c4af082a183c211860d142a16a42b0805b00aa0b1c1208603048a181411e85a50b860bb4184832106821844563860695bb015c02d823d048a181419d830905c60bb41ad860895b70fec20f8a5689b31364000800b13f112e609b815e809300940244097812e036a002c00509712b6609a815a817b00ec05e4955848a29a24a8c37506150a064a882808b67254444e85b3113d25464aa895095af0bb41b54ad5877600821c1c365070509761bb825c92db06bc4b64ad387b6055a2c7c2e705f50e662c7839895a30d940754acf828e0f32566c12506360302565c423153d2b2629b81c2958f11ec2484999891e26640e04ac5826a0542561ca81078d2556141828504fe255a4a9c441038125464a88295052e25524a8c9510532254a560c36515512afe1d4841707810fce1d983ca87df0fcc22c83ee957b09e449e48859562170226ec93911090016008800509b92aee21183c8927309fc14589389573109c25a49fb844227ea55bca81037d2ad61b984b4956706bc0df4ab18a5e06fa557c3b307e1277e268855504fe277c13044b98972055a556c1b503f607ca555c22104ee0982554c22d05692a9e1b28892954b08ec158440f8b7a169c2074a5b83f2296a2c0c58101f92a8e25281f909692a8623c848c94df107455043bf87520efa21fc43f088229ba1d0c37707412a861208403077d0bde22482f7078927ae25884af022227ac0874a9f87660f2254ec5610b310946210805f0b7a157c1644249849209440104a9b807201b253dc47114f52a6648e8927081a24c254bc5b912fa06fa54ac345093126b64d6804c952724a4548c2b712452a3e24083ad12d92436122890c892f121424b4a8d8b1e0e52545c34b0931113e2278a898aea0bea543c2ad12b92a162488a6d0b812a0e1e08a818b2e14ca53fc1af0381044e05c811294fb0b542704a4d949a12a253dc531136d29e61d483c094ef0ab41aa4a7585ce0bf2537c2fd11e70704473c5370aed233e50d8410918f231c53788e701ee233a463c8c711e5239629b88e494e728ac2dc4a71947e0bea472c5c9091d231e47280f9118d29be07980f5116529b629781c2828304fc0a0846894d701644e54a6987520f12533c2b9056e22d2532c46b14c7273c17849f993f209822c7c58f0ba902ce01580b28147028c0774079808601e2530c3b9091211a252fc2d907a6098a52ec09d018d152e4be854a94b7082c0da81f094b30d2c24d4a57874e0f0252ac2e506460bf2529c375096929462438496949f0bb4184433d867a28f2526c4ff01fd292e2ca85a49493108c21c4a47884612d2522c47304bb080c21284b484ab095400c825c948700fc12e4a41835e14dc0df4a3f8aea175251ec37105da0c2a51dc417142928e62b78593077e112417d4a378662124251ac5bd0b4e104a117c46307960f2401f822f04ad27262d1851c8a7b14f44be89c88b8f0c9c2e382fc945f0dcc5174a3389fa1752518c58d072528be073836a945b06b40e045c78aea171c2484a2b8ae20bf2514c2ed06d1289e0fd84b4944b0cfc1ce4a23864202e41854a21815a03fa50fc52502fd28761938a129437169c2de4a19895210ec2484a17836207b250ac05b00b22822509c9cf0921282e50584fa9423015c02a8a0f825203f2506c9d90b0a282e2e1849094130ea42094a0785ce0d6a502c0450aae27044d489c30012055a501c05b05aa164200ac015028d2806115829d04d127fe01c806689bb098c26e804c80c303e403049fd86ee04524fdc02704f2098c4fcc4dd009527de1a483a28093084c08d804893eb048c0e480be813700e40344099803a026404d827107c30f841f2846893e712c421849f186f212d211ac237046a11a228dc05903d6146a4d6c9ad02ad27be167859093db0a5402584d50ad60b824f5c03500d127a601a8066830b00dc0c2412d89e6140c0964185830a01a24f3c22104c1025e04b80c693bb0f4413549d587aa10aa4dec5bd136b157c1634897872204ba009c9770025225611582688bbb007c12c45db88e612d22ecc4b108710c561c68315025e275406040c38636030a2ebc591136902ce17c80b2827304e40a345d3845609c22e8c03700cd1736260852c8af7) (ReplayFast.packedGroup 6 0x3740b6897a945b0b9c41049bd8b82091451c44b1888206fa11dc37d1049040602f8100822325f40e14019856608ec4058019084a044411d84b10cf918fe21484368bef11c454b44b1896208ec00c849d08e2108c20a82ab100a17dc207c05f0b7a103c26789bc8bef109438744b184761d6a1cec16d141108ee00c84250556044425886910846109420a885104761cac056839c8477183411d44b1893a17dc25845e9869a126a258c01908461094088868d145a28fc00c84b1095e105402f849d08de16f431f84cf01ba17a40b6817e947f006451f84150d0d077e0da8a5b0416121c0ef819303b128fe21184250e490d9e24e85f682831224252882314b60d9c2fe814114c20082088c4af022128b600c8423093a17dc3bd44c1835e12042604a1f882e106c37a4a17880a1b52442c4650b750f361e68a548fab0c9c19987d4904311bc53842f1910a0bc233fc1930c0912ce1638a9d07890e7602f84b286c30d1c4c0423988f219fa00cc82106c208e433e8239101600640c1823900320aac1ce8471142d0e763aa846d0739285e24e841909521494387880500be103c4dec181118b10a443ec19f086d08e6410836104721a4400c818310420d8411c849d0bee1a32303c2f907e917de20c860686c30dcc0fe85f6847300640c1801904720d8439080ad05561cac02f8851096711bc1228577058e07042af84470b790d86155860d030608ea11cc019030623144108019083202b424e846f095214dc11c84b306c228b44bd423990fa127420c805f0c7e03741b58239056121f6155887d0e49261619383311029231600c8183055611bc1ce877a90fb11bc1ce4687893a181e23786868223181c0fe80e70221218e52084a8904707e40da820b03e51c8620e84210e4120860c5886288a7017c4b2817e847711bc37b87770842091402f89bc830717f4158801f047608b456740fd8dee108402f80fc803307ec22981830031207e094821690330fdc5504019834e0ac40c4801900cd1f360d584388d1312a40568ac88d0f16f4122859707e90e7620784290861060e1ce843903062a941e5443f815a10fc54242f3845a0ac2074c2f301d20daa33fc3f7091d15de29a85370aea12a422282fe873b05b4155839d100a21a4405439f88e2284a1cec87d08e205b422981fb094a0aac1ce85db06de0e7c19089a70aee21a44158323109115de2bb867f10420c8c420467f88321f322bbc83f0646207a1cfc16d073e21a43488471015a091420e83010ae615d42cb85d508860f121cfc85102da1a3424e8471015a1064462439d90fa11c40b6845305560e7c434857710b20c8440c836f073915de4348691015a15dc42c4639947e0c022bbc43f09221704297886115bd0e7e43e845305561a1c1b7839f0aee12742388689015a1a2c33f84190c711a2624e8471130a208c20c82e514e51a1e2bb847102da1a1c40c8a1f108515de42788210aee1a22343c16d0d0e02b450b8985893a11c457146878d0e10644c24ae3887e10645094a61894a06d4530487d855605b4571887c8d671ddc20286b295c711bc3c086430ef52b8611982b090330cc419388190c86205250bca1710b12b7e2b7847105fa0bec0568add048a1a2256ec49d083216b2229c37301ce114a56bc49d0752105c534c975078122160d78884886b067421a440f893a0ea420b840e949b11dc513c4a5144d28de116834506111de6235846d0ef128d623d860a9463007415a45838b0628c2515c2e50b61282620b8a08943f0c8c4114a1788e2190c4294a15880a1ba2505c5750b31277e0d785cd14fd03ae04e80ea9317282c43348c5918a16e42248a2a930b127423886430b5a231434585c1087a28da4a9c5ad0b7217044be8953091d24261d9890892ab04a40804913947e0bfa484c48507d5241629681be8f9b0eb4462474786560cd43e645b38e8e0c943af4281850216ca480c2e7140e261417d48f9880a25aa2bbc2e50aed23d600c814c812f025c06c48e9942e236e4c589b691ab02b452a48d1848604ea2e3c321093115de056857688a70dac22984a3144d15de23d85c6879b15dc29b8a7e828b05141e648cd92fa0702464c46b08de1d62462c49d146921f63aa875710d311b43214867825203ea432c2e512d91d1e19783230e8d218e0cb84328faf0cbc19883230fad190e24e84170c85218622681c08c870ea451a463f88de02b4526463988f6284a31ac779082e1dfa315c12901f9189619883230ec5183e178873a8c1b12743c0460b8656284a1ccc12907310c5608e83148a37048428d46098106277a0d2c0890349180e040812e80c3105c4aa4029805201820aac08702a9151604285448aa70b4c2a9445786e2182a1fac41714d10d6602b84a300b6219c449886500b2218c0c98861032e21a422f845707e901ae0168052806f00dc035805500b61094211814911a9053e15982b105da08b4187406b80d600dc02a8059084a108c0a488d080d7180c0a7819306b2065c1588233093a105402d805907de192c30483ad082501261ed8004806f18342128069006e016c02c890500d200d401b802d00d6064c0ca818b01e2016c484887d11d224044898161009223e2306c4250c0f01a42fec019056117de07385e986d6119c4bd4359895e105402d805500b217f4211864302fe147429189830ac2))) (q (q (ReplayFast.packedGroup 6 0x11c441886ff0baa1c042c387ad055a25743cb4831902a06d4173849f08e217542c3883101ba27644b1882a948f11ec50e4a378e3628dc238849f0b7225f455987a2947f1c043d14a37836a127c238871b0baa161c42482e712c603744184a2d88460fca418c1fd0b75053e238814e8faf25f455947338e661ee43ff849f08e2202c1568a848e671ee4400455f94c61cca161c2e70fae08fc16f82fb0586157c2b946ff85e21bfa1e7c423079d1bfe21084190dfd1ffe21084190e191f7e0fe87df01ba16ea3f9c41908421bda3efca070faf0ab43c047d585ce258a3e8c49f093a20c2383c49d0e0d11062e48537037e111c2208a128e2b106438a471b8832108438d47cf85ca20823a3c7cf0fae1d1c3e847cf8f9e1f543ef47cf8fde1ffc19687ce8fbf1f7c192881a8fa31fcc19487d088f311f423c87a8944b1dac195875c81fb0de419080fc9433127c24e8768936b0df43b1498d8eda0df43b2498b8ece258c3b8495f88e2257a4b0c49f093a20e2466c37d12e517262e48a189087173c4c18962904f11d425281bb076e11a240ac41908421caa3f2c49f0b9e260c1bc89d90f8b03744c6458386fa160c4ae47bb8832108439447b986f21dde0fe8475094a291a188c37901720d0c18846059046296c06e819313b2181424488268e2b108438a47418846176a39fc20b15111c7644283c887e309a41f84667840a199a305c47d0c15199e24381b503fa199a383c49f10751c16054810e8e0311f41cf46f9893e28b2376c5490431199e0f881930ccd19fe52d820b0cfd199623d839e88af25ac2e0844b15610dae2208ab680330064159414f893e218a07ec0b90621006600c8371144a00640a780fd068a060e0f1849a81fb006423b8371029e18d4176836b01ba115c07481830dda1cfc33287710eee1834094846d01f91bb61b882ed06d6037439088490d2211c43e484b30dda219a259c0a9068a28f20a7c01906e20bb41b580dd08ae03a423b82ab029e2a8c20a8425084612cc33286f70ef2183457244b388ae1a441b882ed06d6037423b83711546108c212841505da0aac238872b10a2017c37c80a9061e08f416384b30abe110c2de46f988e21bb407f414f81d2053c3c04635884a289a0c1c4230305053e074801910b20dc4176836b08ae053c19082f30611053e34888490f9203741b886350152053a31ac867131618d427d46f588e21bb627d84ff12fa12a422381c08d17107c56440e981d20aca339c2e906a903a600c82ed06e203a451b82b08ccf0784302440f831a10ca1ccc95d10590b1624483bb08d108e62358a1281d30acc24e801908ee0aac176837108ae0dac06e839915461054212842301d208e43bc866715ca1be211cc0e900320bb41b8839908ee2a8c211841508ae1274155847104721a2c1d485b910d20b140b681af14b619ca11cc47101d200641768371073211dc5518425082a127415582390752103c2dc886902da296c38081af0589103e00c839901d20dc423b8aa3082a08e423882ab081d18ae2dc82c592fa16540e08ae3078908e623882ed06e211dc5518423084a105424e82ab0e46017c11c8343061216f411e89b484730aac31587e5067e210c16f82c4828311ac56b40e987320064074837108ee2a8c21184570d1a11ac51f84050cbd03a61cc801908d60bb41b8836b08ee2a8c2118425082a0374074849d05561bb411c8141075211ac155840f0e0611f447c86a4847311dc5518425082a11ac24e85b90b86103c11c8726881f127420746ed95ca1c92315c37105da0c2451e822d007a09621ccc01906e218ac1cc4183944e108c0c1467780be283a31ac441119918ae2118183084629321ccc62b082e006422b8adf05da0dc41b586ed0c6a11c424e83990b7216541fa823d04820c241a186768733006417683710c560ea420b8adf0dda0aac1cc870700be12cc11e824106120d0c3dc439980320bb41b8845706d6289431583a9082e2b7c376863505560e6438e805f096608f4120830906861f7a1ccc2ed06e20dac06e83988c57006422b8adf05da0dc41b586ed0c6a11c424e872308361f1434580dd144a18ac4214635893a1de431a86f90cce1d0406e8a250ee618ae02f862a8de70cb440a46ed8032115c37686f508d6106424e85b90b2a170c4be86f30d191bd656f86ed0556006424e82ed06e20dac06e8419144a1bd438283a908d616e42ca896108d616e42ca834314de1eea382c46b0e0a2b962ea805f09fa158457246f5883211ac00c849d0b7217544be85c30b2a13f42b086f50de71bcc50fc37105da258657483088deb0bb41b8836b01ba0aac37a8ae70e311bd6176837106d6037443380a906161bce19089608ddb1bb400c84570cd11bb656f801905da0dc41b58a1f08d6037424e82ab144a16e42ea859509fa158437986ed141e219c37a80a9061e2ba611e83f48ddb2b9c37646f38de62b9e02f8ae5858e03fc571c23d01520c3a37ac05f0de92b7e212801906e229321ccc419093a11c42ea84fd10ce02a4185832107320b7c1a187ec959f02a451e4ac988e2218a550c47115ae201254ec42308612a260ee8604950b17542c3895d0fe929ce17487f292eb2a242cc43bf92ea0efa263c46f10761e0439588591092127c20f8331098d29c629b84b094c31074520c245104128fe56b868c9473) (ReplayFast.packedGroup 6 0x18963c085a3024e07f420b846d0fca1d92095c3790dde1f1409543f388da18941f987308c4b105c24f846d14c5181619586250e9d168e09381410e2a168c02e870710260cac33245a3824e05043b6455f956e0fd2117ca250abd06f623685b9022716544be81c3037e02a42258733061d017609681bd093e1d24394805d01ba04b424f872908da173c4c189d9105901761bc846d03fa25ec396816d095214940bf805d0225082e096846d0efe0fcc3b141bd8e9204b441e814185da1bfa095c32b0379049e3a4846b0272049c0958331098e050438385a3041608bc41d85ad0b9e17044c1881903ba1812117c331045e10140fe839d0db9168e38385a30f5a2b243c045a388d62b5c38385a2828304e4263874902560cc4093846b01ce208c0a087ad0e821e020a0c749093a050407388230272131c3a485a3880a1ad456486c0898f105c390412b8e9204e4405875b142e2a82093c74908d604b40fe81270e0e04ac19884c7082e12a42de85370b2e0e7438b86070ed9104623584170b7a165c25485370b5a170430787010c0e1c0a095c46b1016285c56b41278e9211ac09c8127066204ac39082fd88821e02095c749024e0cc40fe80e712f605b41b9846b093a105c2dc86430ae20aac1b682e305f9049e0fe80e712f605b40f982050f7a18c4317880b0cce12742358ad710d2173c10b83f70b4604ac0938a7d08211d2609681390e92214a39fc1930e7d1d26096874910b11d4e23386fe8e9304b439486870e911ca620f84170e511d26096880c8c0f11b420f81c30c0e11022afc41f08da110450c855e8d77101435d422f845e124a3a0c1af0b9306fc29b85c88e3311b453187348e270fd417c81c28e0b0d9c3bf4667883e105c3864393893a218a117c96914f1077e241881c829f239c17f412d827204b41c988410e32127420d814f03be1e7c564876e829f04b409c839310821c6420d849d0f86053c3b784710dbe06843338214829f0e4c09681390e32210420d879f045e20bc0a7876e845f0e4c09681390f3e1c143fd8379045d1c161c9812d02721c64420841b093a11bc2dc897d15661dba1c9c12d10921c1409681fd072606d42e6c417093a11b4419881d05d2173c15689830b990e4e0968705072620ca2e6c35b1472190a1c9c3a9093a11b43d1881d0eea06bc17484830b9a2aca117c2ed0e3904b638981df027203c40f38393045e1c1c1088825106a2144392877b0f4e0ba41be841b08e206bc2e78a8f130621344ec8485025a266c40243938ab61c4c09c822f07260de43a043938e0e11b40ef821101e2079c19785cf13060e4c23685b907521d241b38752872720ec415880b13b20df4096c5b90ae216b42c6832314aa2a341c980e1022e021c09647538fea1e5417485b1835e120c2d8474990261e743fc81af090628aa117c71308e608ba2adc46d0eca1e043a4876d131a156a3a4c7650f02105c30686ff05c60bb43ad8323148115662ac85988e83266c22d871c8e271c1409c8713106a2144412877b05d20df423889728e2704e43828749065e07f43a0846d0e0e173c4c187530e562a1c389475388da1c1c2de85970b9e260c25485370a4a1d4c3c0882b13b22acc06e87ad036a25ec374816d034205f23a9c2ad06ce25743fa876515660fd43cb8241090e12543ec4751890a26523a0c46d0e811d2609c832f0e0a11b4383883b0eda12a42de85370b2e2acc03083f50f3a1fe41208487092a1f723a0c7bf0f820fcc3e44733847a0f1238ec0b9068a0c2a208c3a908211c1607381fd0dfe119c2dd46ff870a28ba1dfc49d077d182e5598a8114f10f760a983dc8ae70b7c2df439d855a09142c789010ae603742d3839d12f516ce12287ce87e70ba4466432f88321c82161c23504e109262368ad6827307f409c8373094a1d04124422f86e6039c4f58aa2837b11ec5064139827208bc3c04139827208bc3b6413985861ee409c822f03fa1d4c23782e703790b0e11787b90eb608bc23782e7131a25ca09cc22f0f7207f416187490ea61d9c11f85b30ee20ab409c890085871fcc3b6874d0eb60cbc161413981ba04e2117c24903fa129411783730e8108be12487b90846182c24289a715960fcc1a6803f045e209c0a3460b83fa092438287070c1611c43dc89970832175437f858701ba1c7441b87f90f3a204c1d6848110c91c764ec87d50fe91c1638e860a85fb1c1417e471d83fa1c1c23888150baa1bfc2c380dd107627644154139910a108c38e83cb007e04e2305c1fd0c161c6c424849d0dff11c42dd81ad152d182e07387d101ba11c43dc871b0baa161c424860b0faa20ca305c7f712c60ba43f743998eae1cbc3a7849d0c1509261cc8248873f127442c439986e61dda09dc23f027509263dc839911921fcc124876b0f721d4450c8a470eb909263dc839904921d643b988c905ce1dfc4da897284930e643dc88c904921fcc3ad8331073e119437c823d15750e7e3dc839911921fcc3ad8a190baa161c3ef42498f721d4c3f98a19148e1d7a0dec7f3143217542c3898b01ba108c2dd871d037606f41244399873e0e6441e44b1835e257a1ccc47112c21eec2ea858710b2212c1568398873f1bfc38a8733101e1c5419884710e0e16e44be84b10e0e0e7a407c7b90ff11cce3e887b90fee11c4523880e8dff1ccc51b8331093e)) (q (ReplayFast.packedGroup 6 0x6960a88135029706544564009800200244d64033809e21e2006c00d1145001e13e800714be004610f82290561001e2a78007034a229c0b188ab033222cc08d8089059a011c4e089c300b21e6a003c00702c622ac0cc88a7042622ca003c3d304fa0b34003855704c5001e1e982cd000e16bc2164007844222d400880070112153c0d1817507a609f44df89c70b4201340ab840b10f222ac1de8033029622a23cdc1931159153e1e982cd0a4e153c21642b1856222e2141c0cd01a221e414188bc8f270334458478d8f4e1f1c10387b28eff0b0415b88b88ef30b341c8827b05c11dde21284c8859f0b3c1c587728aaf278c2ab425b807e096a3b9c08313d90fce007826086bf244447f816510f50bf617e83f281db0d7c07647718f2a1ec410387bc8ed710840bf47698066014a1b5c41906d5082e23d820a8ecf0ddc4d0476386de0e923afc0ad12bd1d76156886886770cec1d24759890a26423abc45d08ca0faa164c05f0591182e174835681eb03d40974253882e182a0a0c4050281051621382530289112e558844b07851d4e23e88e515651d3e20e81408e93112c0df4609810618221dfc417077d07b60d8816f03d90f7624083dc881f066c2074169939a05a231cc49d075218e23a0c477040627c22eec0170bb912d623b84a306e212d239cc02d00d11cd61748a7680930b6402441b38902054c0d9473384820f0a390c167009d1c7e04a80c0866f0c5c19b40238046012a38ec3750ab5051e018814d028e109c1e44457810e225a0e5c23304e1002e005801102a1004e0e681cb0086004a0a0c457087a050222bc457091d0e561be83948b8b171455941cb8396073409180c08def128c37b41ff83fe26ba1a9c35311ed1c6620e884e8e2f01044f043cb804a023c079808101c60f2c025471585ae2aaa389c08f022e038a382c38d023a180a37fc09d15a1030e09280c28def0dcc2ed431f91ce2952175c08d05d60c7a378c0e70ddf07f40f940df81be2762376c0ad14fd1ace1268aba836706cc10381ca8d3b108c1268a9e8d0f0de438e402980fa00a20a1c4270285199e1b88a4e8ccb11c43bc4643890e0784545463988e225b2261c043098518261458027009516de304827f12ee16dc007800313f105e60bc8a6d0dd918be2378638807b00f412b433f867e25421dac45b08ba029a125c3b504960f221e5c4f30999050e1db8143079505f60b7817c888311ac22041bd894a07f40de462b894212743da4625840e1cea1fec40907fa1b9a307ca4903222a7200ac01b0029181623888c88b9b1d34178878a8b93009402545bb884206022d9c7e907fe1b2a2c7c6c10d8a081c36341b9837207622adc33f074913662358479142506e60db81b90041131e1ff86e887e7222449b8161125d0e7602384d885fb0bf448f816511010bf60b1816710fd082e2358a1c837b0ddc25a412d825a01741bb83a4825b017419f83f305fa06d40d6812d073a1c840de820b093e163c37b43f386ce16ca1cec4a500ba0ddc22a81fd0ab612d217ec12d073a131c17e439d8b6607f41ce812d07e6105c23684410ed916ce20b812d08da11043ad43a186f60e822c7c46d083e298c2208738837b06f43b442fd88da0bf209cc49d101504b6096858f094a01741bb845503fa12d439481b5073e156c2d987050d0e04e22d9c75915921e4a09cc8390f56091409c458f80ba0d2c22e89808ab7039c4f543998696269a09ccab311ce163a096c32f07320e7c0fe880d07e604b407e839f073a04e21f9c1fd01ce16ea1ccc05d06c30ddc1a583a485c7121c1b0422f890a0d8209cca41101104b62d9881081fb0b9c539405d80ba04e4422813900ba214402e8139045e03f424e805d027204b4412422f88361c92096c46b146904ae195876081fb04e402e812d10a5017607e884900ba119c117837914461734095812d01fa17343b9422f85c608bc07e805d036a105c24e85a315921e32171c74901fa01740da873508fa0b8a117c74901fa01740da822f082e127451f422f8e9204ae20b849d01fa01740da871881fb0174233812b06f2288c07e41bd85e21e6a07ec05d01fa156c0de81ad02721c84105c46d0b9106f62ad812b06f20174233812d0e520e7c0de412b81fa1d240958331101504ae02e81b501fa04ac105872b0e0e107c56487ac8257017407e87570e9206d437b841f02721acc4de860e824f0ba434e40fd87320de41d48417093a01740d6846701fa11b431540fd8732082c09381fd01fa04ac37840fd8732082c093805d036a04b411780fd07e50e661cc85cd80ba06b420b849d082311b454b4399824e105c24e805d036a11b4096860508220e62105c75300b9049e093805d08ce1d240d68379037e14cc2cb83f5047a2b1a093c05d08ce04b410586ff0ed5017602e812710910dae24e884282830dac1e04127824e050402e81fd0b99181e1dc8ad4824f017409388488b47105c24e846d0b7225f42ca8712824f01740938749082e127423688010e3e16e44be85950c0d0b8e31786ae824f1dd402ec12700ba1894195882a824f105c31283210b4611b40938379093e07f405c89db0616037417188428c4b190c31285a300ba04e424f86670e221c84332466788da107c22046438c4a017420b846d088118be1d4841711f103f61d48417093e11b407e823d0af5) (ReplayFast.packedGroup 6 0xf541e988ab011622da003c8bb0816001c3258049116e230413e87b105b2011c45387790aca15ac4e0826304ca08a418b88b91146010c2714007809222dc4608007115e10a40c683ee80932304005804900ee22bc0b188ab011722a40188137004208ac11b814680ef229c0c5818d115a063c4558059026a1e4c45980451146046c0e488bb02b61ec44e383628093012445588c5019901264538049117e047403b88b3014222bc042808b0a89028602488bf114e047416d818b115a11a4216407785b6230445382b1031e22ba024c8a7009201dc08d81171166069445240499182229c02488af010a022c2a288b301b6052a045c045001614a429389c71406055c45c8133115208cc01880208093062c456818f116601240e485a08093131428884f70a1a137c005850f041222940f380ef06a20d9445c82d504460aba021c8a7023a045c45f88a501a20e0a00ec271045608cc3cd401182c202144df804e801b228c091800c8017007405f88b70022229400582d705a6029c45f400b88d202844518557001622ac05f88b7008622cc0c78195033a22bc45688c300b204d41ed804902a1010e05088a3001622ac0e480a11146022c06184c28017002c45f8193115a066c4618059031a22bc04280a11146010c0cc88b30246138c2ae80e50b2214044538213024604c41bf40e58022229405f88b706a20d942a988b88187002c45f8011114a007402d80a79172006e1b282b4801711a405f88b701160284451800b024a0c6c31b89a28017002c455818d115e02140e280a11146049400d83e702bd002e00588af017e22dc05388c307b602fc45b80a11146022c0c5818f115a22cc0e481210185029e0058079832222ba005c0a11146049405f88b70636022c042800b118601e402c81971159002e04280a11146049405f88b706360f6c0248a050016099a008c0111186029c45580a11146047c02b80bf116e022c23488bb059a130c0e4819d1165004605388ab017e22dc00880a711560284451818f1166072423480e48023004445740e5817e04f445b40a7814e0214066c18d115d029e0538167003603940664167817e22dc16c83e4827b0b64066c0a11146015c08f808b0985029e05080bf01ba066c1da875707d6118c05340bf82e20f4405f80a11146229c08c80cd027a22ca066c0a11146229c08c80cd117623043d8819d031e066446188af029622aa066c167019a22ca0b3c07702e20f4405f80a1114604f60e488ab058622ea066c19d019902fe00e826904e602fc4bb84d1027a21e40b388af010a06e209ec0bf09de15ac14f82a1114e22ec45a88bd0efe04f40b388ae817f028445185570142228c04580be82cf0284451808b032206340c7818b118622ac45988ad11820f5456c89a909da27d2090c9b115b104360c688aa81cb07140af40cd81b6230a050c01d01421f0407288c3032222bc0cd88ab0242067445980851162033443c8283009e0434453412182c21452050c0e51186066c4558197115a04d40c888af010a0674459809d114a028404f885d10b60f441f088b71182058c09084e502ad03960b388af0316063445688ab01ca14340e883d1039e13120e8c0e502ce22bc0c688ab008a027445287c500ae074c26d879310f202044534171803a09c2072c09d114a059c457818f1166062c45681eb031a22ac09a87c50116007428584f302e2039420687c282cf028404f801d10ba216c27088ab02ce22dc1f1827082cf138445580850f2621e416c81671162027445287c500ae006c0e8815f07a20a0c25f416782ce2302270c04909c1004600888ba89c3036c02280850f8a02744528057139614ac4d484e11166151445344e1832a22b409a8ad309c222da3e2c09d0f8a2292270c4e111811f2645c83d103951f1608b88a6839f073c28a41218242022c00e81eb085a039416987c386a20ad445c47c184e222da234c7b111750fa61ea88c083a70b6416a81d287c70f8c1f484688aaf046445343e58336230a1b1c2d1138504f63d8813d0ef222da09ec273027a055445f413d846609cc1c8832110ba216c154855705a2230c552889306c622a413883e5027a051a3dcc08100951ed615085428f63021c453479b94ce22e2390c27513cd151e2b282e08a2b1e4c43c4085810a229a270c195033222b4455813509c2055c28a854713aa103457088b88dff09cc148826b045622d2270c3d50f350f9e1e88193115a066c461804313c629aa161c193115a01640c688af0336230c021808905a21382098c3890261074e45c81cb116d06e639088c081b70b4445d40d18dfe0d944fe81fd134901c602c89c280a3014403880d11161014645d80cd059a0b2c16888b71172230c11981cb0a861eac24483e700a206e2038c87901b607444558071039f0594460407190f2071403888bd10ba216c06d81d3039e22ec1668295116e013c16184cb07a226e40ac47ab85a21e6e0ce88c28b5f158c0aa45a18f26228a041c3d711810136041804c8aaf022417042238452088c45b88b50a9f0a7c3b4442d80b22b12024c163118100461ed82d90112012443c88b101ae22f4453877904f615944e0801104c5102e45e80d711610126044816104fe0122158c085023a052a10fc365056506960ca88ad098a14542a3842b081a2a9c45c414b87aa058c0d280590295)))) (q (q (ReplayFast.packedGroup 6 0x2c1968789080a0eea14dc29b061d0cb63bb860f05060cb419982c306690cce201832d05260a34204846b0d421b8c32d849d04a10cb62018409065a1a8437186b1093a106c380432d88060f02002c05f015a0012141c28306661f4c204832c8667002c1e5428387a20ccc14143d180160f4420485cc87b70bc43a643d180161b0417886b487971d6c17887948787208431782e5015a1cc2196c32d0d99082e20d820a8783002c35e84090f110eee00586b908061af21dcc49d10a90ed624e86e8867f02d419f4355834e292210ec3b5043a0cac1aa43b586620c9c40b83ff0dad0d563fe83ff0d9d08763f883ff0d990836315881504710576244842f02ba0fb20f8c80106561fd20f3c71b06621ffa0c4c5d10311076e1be884683530ff42d9400b8c1e002a0c5ca9b0e720aa209ecadd0b81002e00580c5818a1b941ff884c818b0fdc20286e6814306a42ec821c8017021400580a1085e0d0c244815d031e0fb41aa83b4814310bc042800b02ba12241f681e708c6076c09e80c50c0d002e042800b070a0e1c1a48762801702144fb818b0c56002c1dd80a10471062e10681b5085e27cc21b818b03e1002e00583b906562002005c985064e0cc400543bf8d8e10143e343bb88f60ee641284050db50ac615885ac876b0eec23183b9016a0c2a042c0850812100c3724335866a100c3794365884202f21b1c32b0db10d6e24e885086ab12bc219433b82b20172158c41d05610c3e210870885b716041ad42d982de282216ac2d505b20ae415b88dc85b324ec16088de85ab23844a182bd12790b16238896e85870de42ad42b588f6043a123cadb0342166c28c8246856310643f142af874e06bc26089048537107c20b870a850b12743f5406d80da2a6c01a830e85070c9c3ec427d893e25c2138c2e5030109ae12e806884cf0b341304141883a0502132c11d025d093e1ba833a838305fc0e08447089a244a123c3fb12b500be0178052846f048405688f2846b07ec0f840bb88f602ea111c2d105c1086e0f084871529084e25087b683b311c43444193832606540ec41d1874e074200cc019031908263b283270eb507b60bf81c083d728cc43341e788ba11941f641d38e521c8c20d884e828f0fe40a341d187f60f0a0e7c8e714e9072623683be838b11ac4a941b98c4a1cf2063c1291519027e04f80c6817711f43cb40b5816a02ec01040f5822e03d20dbc117079502ce01380b2834b021c3bc417d883605f2096c3bd025904f61a1813c82c711440b1407983c201e20d1c2cd0e41008e03d802283330c4c38a419181e61c4a0c6c37114510606237844e82ff11bc2bb417788e216c20b8c41f02fd059e0db82c481eb01f407a411f823e1c7a0b2c4dd127d058e22c846508be022a0b0c6d3080a200a05fc5d50df2161c05f835482b7156414d4159884a1d020abc4070906097c1d3815307bd0546242890903362aba0a5c2a90ba60a9a0a3c3a70e6504f605d824f061904de1238308826b0e9c1ee413188ea2ae2092c47714a5048e2008153126504860568300817b017c4b28180802b005405e410f88d62742086c4710b7a12a42cb85370e920f02072c7ed0fc20cac3ec40db859a16da068c119025d03360bb8902818709143a240bf856e0aec2df40b3851e1c144e287b8814f115c4d580b28143107420c8850811708d413640858d9610143f340438086070a041c42513d501e61a684870931014621287cc809b110c4b540498406043a021ca81078500ce0d8841703da05bc0bf80f7038100762108452802305ec28981be801b093418684631575002e20286d68013080410d4007810e27ba002c005116e001c43c8033008622ac0b080090016228c09188b3032a22b4042800d0996134c4dc852b098a068c1e8817511522674138400b9176001445b8033008622ac003887902c2002c06381c5001a132c4dc815907a20072006c8bb000a22dc00388790066010c4558161010a012402788b504e62252004c8bb001a001445b8033008622ac003887902c2021400888b5004e0a2c38b800900b61f22008c04d115a003400288b70066010c455800710f205840428041045600444e1805b1172065c461805107a2002403bc2730a85014602188ab07d2192a008c005116e0044134404d9176003400288b70066010c455800710f20584042804100b210b44e183d1137e012445a822b04d6004600388790066010c455827300210126013828b0099003645d8033008622ac042800710f20584024800d0f5622ca024c00b00a2031a002c8bb0066010c455800710f20584042827f059a020c0024043833621f4019c8af1182043401983d50322230a019c00710f200cc0b2810c8067064400388790066063445583ef031622b423484c51372132c027800710f20a4414c88b5140222f2019c10d0322230c0038879031622b423484c51372132c01988b705b2010a019c00710f21bfc003803280870a14002400780ee001c4618079115623040b18043116e0f5c00388c3114e065c0ce88ad116601242624077800e0f92021c0071186064445788c1114e066c0cb819d115622b44598163026a010c1e881570093271c29485448087229c00388c3033a22cc08d8197115a01640c888af1182066c4558163008a021445d85450a4e164416581cb1171001e460800b000e) (q (ReplayFast.packedGroup 6 0xbc3078254805f0c4405c80d9007600ba05cc311125624a405c8295019221fa05cc311125624a401d8167124a0634496838b0172150c075418d912a199c1bf40eb924e24b40c687db01d60d4a0b3c311125624a413d803b11f60e443f04097872223ea01dc0b904e60c44495892905ea00ec49282a5054e0b344ff80c911b223ec477807f07220cdc2be8546807702e4188803b0552199c4e9889305a900ee05c831112520c0c18389ff053e236401d81cb055d00ee01d887110ea059c04b4311860a248c49480b9061f27a414d430d857208b4493409f82360464490809f11dd0bfe06488ee85ef0b5c46c42f18582248a177c0f5057223dc560892685af0b044944001808215942b189bf000e000402542af8572249a14dc2c111b10a6615b8926851f033c47741f185ce02b40f841c188de070208ac57502290a3604085d685070ccc4e741998626066213bc0250ee5066613b81990aaa15fc19c427f8a0613cc04a824d81c6092e1a88380821f12a4538810e83370ecc24283f1033609a44844169956606840b4417d834205f428989b684730d144d34223808e016c16989c2843b039c0b0845503ed07be1fd83a707bd028e0f780a2841f139c2a8831b05ae0fcc566416382c6267c1e4420d855a245a105c6eb07f6215a0adc1d1141623420a2c46d0289051e120815b028d05160a28443088a25d41e24207803e23d209ac42902690136002841d009907160e2843b088e266209ac3fb026907c623889de82ff11c4157404d809a05fc08741ed8e7e296a0f3c245078d0796100816083b30ccc087414f815a053c37641d58a5e2aca0d4c4190e31039621281a7032a0392091c25f02450626236857a82ff10f40a14165847e1f9a0b0c4a3156905162de862f1042165c17b414388da29a209ec84b107a0df4416413780be16ea090c13702420a641468293111504de0908137051e0a1c44e413791220a544a54121824204dc144828b113d04de44c829112ad0496092887e82570dd44bc4127824e0f541eb8940824f24941e98930824b249413f8928824325344a382971119036e0b280db157a221a06dc93904ea220a05dc0bb01b61eb2080c129020102ee20c800508d612742dc85c30176123a06dc0db0f0200143a9411588920bfa085c805064e209206dc005083211f424e810e818b11c456e40bd894a0cea05ac0890445013621d804c814b020406d409f83aa027a04dc49d119d0136253804c800f04740034085894229ea030c425024900ee1a1830b068604dc05a40338076042a002c77700090056250849d0d85001604280051342003625784c8800b00540428005001a0c840194005800a0312006c6b3049a00341db85b5079d005600a8033800a2054005847909b204f426383b8802b0874002c085000a1d9c0428015000a1a74030805d0016083c2458149006607944854061810a0054002820106f20c4405c809b0229005600280850ece002c002805d0c56029410481f1002a0182052c00b000a017405d820c80c30cc43d1403380161e3420283bf0066081c36040338d8a10143d94015956614dc23582f103ce12a2002c08500661a745658a2d047a2a6c00a800b000a1c0c37d846b00c21ffc1c9870c80c319840d786ed015a08dc193817f08321c42002c423014a00143f9860d0cd211ac21c819f017900162358ab305e214dc4be8121064e0014030868082431ffc09c84a8814b002c052872f0cc61cc43f9860d064e0f0a052c46b014a19ac338866d093a082a052c0050ffe1e4424e830e80c3127420d85b880670cbc0198061080a1c92030c06108fa195435086950d4618e40d7849d027a1d7c4af832101521a6c51e81270d3d018600586fd080a1a5a019c48b001600cc0f28149010a11ac03083210316048405284050ef62acc29b886b0951029600580330916079404280610642062c0a4812b014a196a095c00b0066122c0f2808500c20c840c58121029204ac0528656825721ac34541218292002c0908405014a19ba090c659014b017c46940618292018423e886b047101860428061028500ce04280a5006611ac0908405031216e44be8ab3028a093c095876e828b1d54193876082430214090824f028a062434583630dbd0516357832b0d59048609086e30f0219740b081af015a09140f6412188d612742dc897d02421aac34586d082430d9c32d86ed0d610296019818914c900ce042814300c2127423584a90a8214942dc859512fa002c1908121028a00cc20287370cde00740df81c3136e05b422681ad01521e1451e81f90f3225ec06e836a8067127432c86a70d7a0ea4019801d037e0f140e186b702da06b411e80a903f225ec18686670149048624e800b0242101439b81d90cdd048635385a30d79018624e846b0b7215c42ca8149001601840a28343031606a409086588353002c20284410e6d048602f88d680c3002c09080610cdd04860058121080a10fc39b41218d4e1af412281208313127450a835a828b002c35d878e8287002c3d284050d7d021604281a8827b11ac09e849081cb06240c3408585060cb414d80850016109c0a183b304960514177833f09161e2c07283da8537183c14d433388421064385430f817a067c524429b865a0a6c187828508d614c4199840515661d2a199c2850d921a6434586a8861f) (ReplayFast.packedGroup 6 0xc475829f10fe00ec010402784e600f446c801b1252047400089270452001c491803512560c4c13385550a0e00ec22b4025804e006a011c0cf1255008601287b9138a180a00dc001124e006c16589288037006c01e88d88037006c01180211251008e011892102360004493805b000623ac023887f0082009404084eb0f71011e00389230046248400d892b0a9e2494023892902360004493805b010e0e442eb803b81e227fa011c01b1256000c47589290722008c13b887e8047006c4958929033a24c40108391004624940008927045224bc52f89c10aca0692011c19d126200044938049031e247c05a8569056e162c491842b04560a7c4ee4021925609cc143827b12462254492401b803600ec010803d00460492024c001033a065454c402380d62362010c00311d6012443f80250102012c2658001124e006c49282d3008e016c01088ef02321642010c023007a236401c803b0fb2006c4928001124e0b4c114800311d6012443f80250102012c265855104c611fc023832100b621c4437887310ea013c08b809f023623dc490809d14ba06740eb893104620f640108133096e0244049854d05d5013e000892705a6011c02d85908093008c3b4803b804600d61398001124e006c492822905a6011c00188eb054624a443f892f010e0094025803b099615441318127033a248408d8071032e2472011c923000f0004003401b8002249c5008a928003000c47588fb0002006c46c4001800224a447d8023000623ac01a8049124a224c2a18aa706a20a8447b81b710fd012600080230006013c43f89d30e7201941cd821f00910196027887f0e72274c0008003070601241b982b2809f24a416682f312460884023803500020dec47d8087000623ac01582ab10de21cc30489fb0996154427881a308fe013c1c4838311ee015c047811701e602c407180e1096e19cc17481b1076225fa027c929059a011c00088fb000623ac027821f11ed013e02b811701e60a32000c8fb1252021c1798923125a04741c7804f025e03c44e9887f05160002027c2f31246008c28289bf0c1221fc02787b51249013e17989230a0a26fc304887f138224b401381a2806b0bcc491827304ea150c49240238bfa0bcc491804f11b2019c07888fb000623ac495802311ee023c08b80a71251008e011821f1259008e494892b071600d447d811d010e04bc284856b0046055201ac04f11b200d407889d2809f000c475801b11f500f600188eb003703e400d40359256000c475887f004a0b3c494402384f601dc492401b92520bc449482af003601dc011892b125223ec1c8804f10fe0a7c2a1401b804624ac49489250572249c11688fb0572249c03f8391034a159c283812f01ea047447b801b1259008e49482f100460a8c3b44023925201fc00188eb10fe0b0449180350046132c26a82b909e215ac493803d124a0b34170838900ca24b41c18aa911ee0d440c888fa80cb055447d403d853a150a01ac929024a01dc157402f91de0234566402786260c6c147892a801f0ae412b803911b1001e14c8928800724a40038925000624ac01382cd04f600bc2b28563137e27a446c802310fe032447788fb062e0464007402f800e2494001892b034a23ea003c929005e236415c8006805f009c4f44003800624a40178923060a00bc491802713fe00f418688d880070d24001402f861e009e43a88710006009c46c803504d5009e00180f107120b5c491802710fe23ec494802f009f01ec011806509a224b42838264805f0ddc1d28a010249009e47d892900060b5c491802701aa24ac07883890a9e249413d82cd05fe04640688317001e1402013c07d11f5001e5708926800724a40018007012e24aa001c0271246001c4958929005e09cc47d8003053e032449288ef062e0b3408c800f0ac60692007c55109ce098400780c0800724a447d804f125a009c491802f04e621fc00189e900ca2362001c87f125223ec027892d004e248c017827300ca000c46c40658046134428382ee800703c443f804f125a001c4958929005e09cc08188f7022e115c2828503137e13cc3dc80030499013e47d8929000e009c491802f009e23bc13980d9053e249410785ae809f24a40178273019221fc000c155010e0002013c007125624a4013892d11f6013c47780c910fe0194059404f810e013c47b809500ca0c52027c30f02060a6a013c8fb047a001c017802711de0324154402792520c3c08c8929000e24ac078845705822364081827f11ed001e494802f0642035406588fb10fe23bc0278925053a248c041892d004e001c47b40838c1213442838087071e0344032c0f1061d009e1c18298800f182426684cb09ce009c49281190082021c438886f10e621d402b8095023e26ec24180070b220b441658931124e067404c82331242071c03284bb0266008405b830e80cb0894113831c809f23ec06588ef0232035443f80411252021c0178273059a029418d892d009e23dc02b89c3007721fc4df803a809f21fc01782730706249c11189bf0046013c46c82fd06be040c032403b8046013c46c82fd030a0d7a017c02f007627a417b8922805f00bc01d892312520a6c43a81070206042404185da805f02e4017834e817324ac0178747070a24b4245892b0076248c47d838d0332269c13789248077))) (q (q (ReplayFast.packedGroup 6 0x214204bc8510e4a1ecc3e3817d0ef502561b4802e812710740f34091864a002a047c2df0015022e0bc8955022213ea043c2e7017d020e32f814f05ca1b6a040c241001501fe117882880b30164045407d80b2097203dc059037901e602c8a2680ef036c00540758482093c0054073883e1042038c243001501be02c863480b704a40638293072d016625684c88017002c02c81e100b2294400540598c1e1f9c3f584170e9a1e2c0d782850bed002e3f6805908d60a1402d82830015016e3f68005050a1e2c23e81d880b301641aa87e680b31fb405d800b0b820ef423582850561015e070860a80ab05fc253804a804b015446940139566152c4eb400b80160092004c009002500fe00484b68073002425e40378482030a01ac41f021900be017876d08e225f4383883b083216e2017c02f006a1e72017c037107a00bc03c87dc806f1db40028707007220ea017c6dd005e20f4204860f106a1d3c3b6403595661db2017c037007e0d143fc802f006a20d201fc9a7006f20dc01b883500ae1e743218833007e204a02bc6dd006e20d441b876d03aa16740ab8812806f20dc36e82730846265c207879d1026058c09140358eda1b7401a876d028220f201ac6dd006e1f7412180350f3a1d4441b815b102500d601a86dc806f00dc342881305ca1d9c03c8991069a20cc3ce8485064620dc1fd887702fd00de40980ad00ae00dc419405790260b94171879d048a053a02ac0cd120d00f641f86df02a61e7a01bc31f0385004623784a8801300443278009000a00dc2d285c3004900de01b864b0c92002405d83b302b900de02d8059075a1064209401180120014008864e804b003c2494011957e292c51d400980220024300807d0c2a00942f8805500b22acc29984cf0ed5004601280110bda01fc0128011006e17e450884fb0ae2194c01e85ef043617cc46a85f4807b0094008807f006e17e450887d709f500de00880250ca601bc03a80730c1e17ec321834b0bde269c0d785e70c962acc1fd815309020e9c299852d0b2e145c2cf853914ae07440b583df039a129c13c839d063205fa008c5eb034201f403f805700aa01640bd852309fa28443098a210022186438e8616802306bc02a805903420042012c037004a015c02d80550c7a179401e8631140e162427f807a807b00f438e8640807b00942f28009006e015c02d80550c7a188409482db05d218da01bc61300ee18740fd80090c4201fc01b86411422020427d86310ae202b452a8636806f01dc30e81fb0ca6009401e803700e1020601b84b480ff00942f24077804a01dc2f2407d932e194a03bc65300ee01fc320833d015201f203fc05700aa18c403f853f09fa01ee510861280ef01dc50884f90a7601fa03bc653004a002402b80550bbe180428f853f09fa288407f84b30c3d01c61b785da804b194c1b0802500ba187402b805911d2184a012c05b004a015403b80710102020c471402580f601c4012808100e201dc02b80551196020e31b864106fa18f2040c071070101ee252807a80fb01f4309407780ee0d6403dc203084a056437b8a1b00ae016c31e863108de281c4c1807b0b9d01fe28f861280ef04142558a44804b28c40774009804a00241a58182807b26cc1ac4009810200dc3268025147616ac2d4854100fe17fc03b80090c3618b4252803c801300242f1805700aa13f451086108013020c0048425035610d2041c5ff0c9a01fc040c60f0c8901fe02a8059147627240b840098c2207fc03f861b004a00240cf805700b6015402c85ff02f6004428e844d035a260c378863b07420d7203fc8db0a3d01de28f8610804b01dc32080250ca501f629e851e804b18f40c18345069a0c8402b805b00fa18a4012890080fb0df417481e303060d341a2807d0b0a15e419084970c96264c313407d80ae016c503895d0c5101de02b80550ca611cc0c180770eea0d341a286330c46200401b81e50bc228844c3813a80ef01dc239807d006e07942f2407d83f200dc25a86130c62060c190805700aa02b451084fb0ae20c0452a834d004901de03b861d0306015c02a86130bca147c29f84fd068a2884318407b8832193a03bc473040200dc0b0407186e6128c52240698502267c09040658d1e02b4403400f801e0014307882b04922092007c065064201a423d8005001e111c383860d159e2662034c419083a183c428406580ca0c9c09c8069083a003a034c065064e04e430788030832003a032c82b0c1e0014104810b0fea105c0e482f90389013e0d785cb14fd012e1d38ab307f62a0a021c0ad0386010c08a85348093164c2254047893e07c2020c1cf14fd00fe1fc8146807b11dc095403b88420b2201cc41908d6043a01ac241083a101c5618ab2805f2b2c0a8829d0456066a013c0ad0381009611f87d880471f2c42581290d25008606e82051559006e01f82590682096a007c0050569001e52b80038b3614dc0df84470219000647d800311d6006c08e8929007a021c1c788d9000e248c4ff80f1025e14142748001124a008c0174001925200f446c8007124627fc01c806904060084000892710ea08ac007825906f204c2011c929124a0094092827b004500960008927045226fc4e08929010e000c4758267004a172443f4021925200044938a91004e2494139803d11b2006c494838f023a) (ReplayFast.packedGroup 6 0x146002860f0dca020435a86e90752190c36081af0db6120c048404d86960012025c0050e3a1b54122834b131e020a024c60f108a012407e86e08093183c4228081000a012c40e87750c1e21141a2821b134e1b843d188470092077c07981530b3a07ba025c0050eea183c422880100e2024c2cc859b0aea14dc55981bf0f46113424381e10b8e0bea01dc2390009004e01387950eb6004c36a860f100a03f4129880a80270094002875b004e1e543de803b100204a41a686d5004a00143de80130e1e07542a4859d0432067c30789a7084a20144038135086500ee36a8005004a009c3ca87f50f7a1d6c01d87710c1e0e64402880700960154123841505d21c3c0518078807700143ca85c501360e64403402f87320012013c9970009001e20e8006804b00140f180a08047125c00240218042040c07c888e8043226c07a8948803b09b403b400b922a246c00589188033269c002401189360016307805b017601440538019000a107400880bf012a11b400e80c70042038c06085cf1306037c05a800f00460d0c18440238022006400e80c70042030402880a700b602ec05f800508da107407185cf1306037c2ea84fd0046025401280fb01520d0c0844025809a001420e8051014e016c05d801908da0074063802101c6175427e85610182004405f85cf1306037c05a800f047a0094011821701ee07a44af80b2804b283c01782c6803b014400c805b0046029c0ba805f004a05d4028801900b6008c05d80a7000a1074066804d08da175410b84fd0ac2009c33b803b05ba007202dc095049e0042028c10f0182001420e80850165013600c80c2803b11b42de859704a200741b2818907ea02241d5851a804f029c063805f0032030c002846d002201d4011802506ca068406440258022127c05a800f00da217a00cc0110e3a0044028860f0292009404e8019004e0e14106806e804f0e140744025804a183c332807b01c602cc0318a96804b183c02d804d00f6009c2448025033e07b404e80e30cca0d944b3816f01610096026860f002201440a4805b0132009c244834303ba062c012867f0221016e3078005013a041c03d8027016603044db81b102de14cc2af805b0b4e0af416c40998c1e025600280c901fa0204089407b80a20342026c60f009901be0078094809b0144078800501c20364077807a804f01440634011816e02cc307804d013201bc29b802709420042037c9b70c1e013404c80278182009c08780a6809b013405b405b8a4226da017c0dd055600ba019c1db1051008601980610186016c0104061814601ba010c0bb004202f41aa8005013a105c06c80b90165008606180bd014e0d54002809d082e03642368020806700cc03081b5019608d2030c0a501ba0d54002809d01b202f40598061021a105c23684a90a6e21841b5406181660d54002809d0752105c23681fb094a0184062805b0f7d029604e803306aa00140fd80a503e902e608680b88043043401040b9896202e2086c10d016d044e00281c9013904460c9813f02e502460488270821f041c002809d06ce0b0c05b4107817a0172062c49d05d20ab42dc827d02ee0df406240bd894a01f405e80db01ca0d5400281fd006607d40f9816d08ce027401782ab10d102f604e8355000a02f423680b705ce041c4b9410d816602b4053403f807e135a04ac0b50129042e30786e48213003c05a830a820f02ec1be80be801709ec00541058516002a081c297001503fe200800a81fb101c00540f98512002a07ac291001503ce12f800a81d70ca400540e786a20e1a017c36d005d0396073802e81b70dcc01740b586e200ba051c36f005d027e251802e813712044c4409988320272010c1eb0042207a041c6d50d82020c35a407b800a0e9c0a1406980d2002a031c1b1035e02d2019c03300f6014402d80c2806707ec212809b0066069c0c3403380a2081403d809d06aa036404c809f013607ec212821d0066028c06d403380a2081403d809d06aa036404c809f013607dc07280630065027e002860506ce027a072c3550376053206dc02f06aa026406c807b013607ec4bd80dd01d6036c1ab82c50165027e04f880081370d5404c809b033e02741028051093a199410a80c281970d54002809d014b05b43ae409f8f7a207c04f407b884a07ec03d80e4813705b404e8355000a0ea420b86650c7e026a02dc09d06aa001420b8665093a16e400c805b01961dd407982ed06e2044a02dc3550cca027424e8005082e02f410885bd0b2e00641d480a50016016c194857280330dec00c80ea814b02741aa8665000a105c24e85bd0b2e0d0c07a8a1f0139016e3df80cb014a016c39940f581d602fc079c02f013a12742ea85870e6902f604e8355000a105c05e80b3010a0302002c00510a5008e002802281e3001442b40ef800a082a075c0050279038e002821281c300140e940db800a03f206cc005073d034600287ba819b001432840cb800a206a064c0050dd5031e002872c818b00143d040c3800a1f2a060c0050f6d02fe002882c8177001442540b9800a1eba05bc005101902d60028786816700143c140b1800a19d2053c0050d2502960028682813f001433d409d800a216204cc00503510136002860f048a214a007c2ed005d0016307804d0ef60014007804d104a11ec24685c1018a)) (q (ReplayFast.packedGroup 5 0xafc15d85831049004e0008013003e02b4005801d000e183c01387a70902054c027806b005a21140308047075a2142016c0010026183c05683cd1049007600580070c1e1c94003801d0c1e007c013802d0f4e06843078ab30a661a342678136805b001c3078044803b009c0058007003e183c39280450f4e2acc0a981690a5a03fc4c1853900c61d9c04d882508ba2114102801d00d5001e00f800b07f6001a011c0110259007e005801f0c1e1dea00fc00100460ef400f8149006e1bec3be841f074e0fec4368142803f00dc212803b00da017c21883a300e6052c0ce801f005a019c1d2804b01da231c334403b8002109401b8775004e00c4207875b0e761d943be815306460fec49a403780b2018c000802381fa1e0401b81c88023027c0084021800201d2007c001105201941e6400d8042253c4ac81051141000601d8023007a003c000800c807b00f40078068807b01440a5402388b6003c02d401f803200040a5401d80aa1bba000c0d30001006e06b8000802f01c40b24001804e000200ac0491049004606d806e800b107c0a2400180460044018800b0002183c00282070022183c00d801c800b0004307835f02be007c2ee801c8003004400780050062183c12a801510022794029801702be0004486803c802b023c00a4075802619f2033c0e700c10036006830a805b00b43b38066809706e4025404986fa0122012c025012d001652c80048037006c002407386c20012037ca45000901b6171800480d700943c640639322001202fc3470009016e4c0800480b31214002405186820012025c0250e85011601287c6807f1d640024031869a0012015c07f000900a60098678802b00142f4860f000a00540008045121e00441a28a43040e052449e826902ea24fc03b8221019e0354035803111e223b447088fd029a02340158029026600fa00ac005121e125c00289970971003e1a280048017012c02d800b0cbe003c02e8014801f0014005865f00a21b5402c800f0d0d0166002800b0cbe014436a868708b6001402886d5092a001402886d5068a1b6c02586e106fa092c02d86a50d6a03ac4a281e10d8206bc039810a8017001402d80510daa1b6c02586e1068a003402f80a902120c2c125837d08b61184233860f134e26440a480590015017e01286c700961b8435a805b0d4a04a404586f50201016e00280510daa016c32f815908c21a1a02dc025000a1ba430786e5082e10941da80510daa1ad4238804b0dc21b1c006881f00f2086c2c7405581ba276407240518db6012c37082e50646183c1da8a610dc9012e1da860f0dca012c3b3860f0dca012c02882c30da9) (ReplayFast.packedGroup 4 0x401f80070c1e000c000801d109a211c00f806d00561ea41728245029e1d9c34740038012000c000860f000e00fc42640038002001c0018027006200643d44003800200fc003800508de007c001800e8013001419083230032001c41440058002001c01f801c800700740018727048a0012001c389003a004424f8033083a021a000c60f0012000c000800d00ba0094005400d805e0082000c0210032013400480110042000c00c80010036092c00a800c8007000c01080190642002400b801105ce004c53040178042006419080090026007c00580fd006a09243954013893e008c3154003803e004c005801701fa105c0018abe8043001c00e801f000e009c42687a900162acc07e85330b2e024a004c009004100060008254803b000440340178002202a009c00110090026009801f0012002a009c0010052009c34687a7002e001c00f81af029e08dc1728321003220a2004c07101fa010c1248690800f183c004800700890026307800900260074003868d095601f2004c013000e1a3400388450002001c402800906462092004c001000e2014013801f0016007423880110c8e1e9c24f8041035e02bc0558009005a08ec043400982a61204173849f05f606042b6856f075e0ec44c185390b1a00e400481b309ea0e541be8056805b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16383 : (runProg 6 (evenMask 217) (s16383,get4 s16383 0) p16383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h18 h28 h30 h38 h46 h63 h64 h76 h80 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s16383 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5773 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u126 Z1542 126),Z2676,(R Z4263 u90 90)⟩,⟨⟨(R u7 Z339 7),(R Z6829 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1826,(R u57 Z3033 57),(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z7495 u18 18),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R Z2162 u46 46),Z3469,Z5220⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R (R Z2450 u79 79) u107 107) u127 127),Z3733,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5803 u107 107) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u1 Z1663 1),(R u62 (R u38 Z2792 38) 62),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z6881 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1853,(R u62 (R u57 Z3131 57) 62),(R Z5067 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z7588 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2242,Z3531,(R Z5299 u117 117)⟩,⟨Z1193,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3795,Z5492⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5839 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u38 Z1724 38),(R u57 Z2941 57),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R Z515 u12 12),(R Z6899 u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u38 Z1937 38),Z3323,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z7753 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2282,Z3596,(R Z5350 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z2582 u18 18),Z3859,(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,Z6244,Z268,Z268⟩,Z1787,(R u121 Z2959 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z620,(R (R Z6996 u28 28) u104 104),Z620,Z620⟩,(R Z2055 u56 56),Z3388,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨Z976,Z2330,Z3677,(R (R Z5384 u90 90) u107 107)⟩,⟨(R u76 Z1430 76),Z2651,Z4095,(R (R Z5692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5784 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1579 u23 23) u63 63),Z2686,(R Z4283 u90 90)⟩,⟨⟨(R u7 Z344 7),(R (R Z6846 u28 28) u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1830,(R u121 Z3059 121),(R Z5043 u117 117)⟩,⟨⟨Z696,(R Z7516 u18 18),Z696,Z696⟩,Z2183,Z3475,Z5252⟩,⟨Z1126,Z2454,Z3741,Z5448⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z1672 1),Z2825,(R Z4555 u107 107)⟩,⟨⟨Z440,(R Z6887 u18 18),Z440,Z440⟩,(R (R Z1870 u104 104) u116 116),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z774,(R (R Z7592 u28 28) u104 104),Z774,Z774⟩,Z2247,Z3547,(R Z5308 u117 117)⟩,⟨(R u120 (R u87 Z1217 87) 120),(R u57 Z2512 57),Z3808,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1741,(R u57 Z2945 57),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u76 Z574 76),Z6925,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R u38 Z1950 38) u46 46),Z3333,(R Z5132 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7809 u104 104),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u76 Z2286 76),Z3615,(R Z5356 u90 90)⟩,⟨Z1358,(R Z2607 u116 116),Z3864,(R (R (R Z5649 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6292,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R (R (R Z1813 u67 67) u103 103) u107 107),(R u121 Z2964 121),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨Z644,(R Z7089 u18 18),Z644,Z644⟩,(R u57 Z2095 57),Z3425,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127)⟩,⟨(R (R Z992 u18 18) u28 28),Z2342,Z3694,(R (R Z5393 u90 90) u117 117)⟩,⟨Z1459,Z2659,(R Z4167 u84 84),(R (R Z5701 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5794 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1606,Z2741,(R Z4307 u90 90)⟩,⟨⟨(R u1 Z395 1),(R Z6861 u116 116),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1834,(R (R Z3094 u28 28) u64 64),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨(R Z702 u80 80),(R (R (R Z7529 u18 18) u28 28) u116 116),(R Z702 u80 80),(R Z702 u80 80)⟩,Z2188,Z3503,(R (R Z5281 u107 107) u117 117)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z2472,Z3763,(R Z5469 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5819 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z1695 65),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R Z461 u12 12),(R Z6891 u28 28),(R Z461 u12 12),(R Z461 u12 12)⟩,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R u126 Z3208 126),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R Z783 u12 12),(R Z7596 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2254,Z3566,(R (R Z5318 u90 90) u107 107)⟩,⟨(R u57 Z1242 57),(R u57 Z2522 57),Z3823,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1754,(R u121 Z2951 121),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R u76 Z582 76),(R Z6947 u18 18),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u7 Z1987 7),Z3355,(R Z5151 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7823 u104 104),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2295,Z3642,(R Z5374 u90 90)⟩,⟨Z1375,Z2613,Z3874,Z5670⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6410 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),(R u62 (R u57 Z2972 57) 62),(R Z4962 u117 117)⟩,⟨⟨Z652,(R (R Z7252 u28 28) u104 104),Z652,Z652⟩,(R u121 Z2119 121),Z3441,(R Z5200 u90 90)⟩,⟨(R Z1049 u23 23),(R u126 Z2380 126),Z3710,(R (R Z5399 u90 90) u117 117)⟩,⟨Z1495,(R Z2663 u116 116),Z4203,(R Z5756 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5798 u107 107) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u38 Z2780 38) 62),Z4343⟩,⟨⟨(R u65 Z421 65),(R Z6874 u104 104),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1838,(R Z3120 u128 128),(R Z5061 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z7558 u18 18) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2204,Z3515,Z5292⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z2480 u46 46) u64 64),Z3782,Z5482⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5833 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1703 65),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z4635 u117 117)⟩,⟨⟨(R u76 Z479 76),Z6895,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u38 Z1928 38),Z3318,(R Z5090 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z7741 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2267 u12 12),Z3572,(R (R Z5323 u90 90) u117 117)⟩,⟨(R u121 Z1277 121),(R u121 Z2547 121),Z3833,Z5596⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1761 u102 102),(R u121 Z2955 121),(R Z4906 u84 84)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z6961 u28 28),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R u7 Z1996 7),Z3382,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R Z942 u23 23),(R (R Z7846 u104 104) u116 116),(R Z942 u23 23),(R Z942 u23 23)⟩,(R Z2319 u46 46),Z3658,(R Z5380 u90 90)⟩,⟨Z1389,Z2625,Z3878,(R (R (R Z5679 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z6713,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1822,(R u57 Z3020 57),Z5015⟩,⟨⟨Z663,(R (R Z7405 u18 18) u80 80),Z663,Z663⟩,Z2151,Z3451,(R Z5206 u90 90)⟩,⟨Z1092,(R u126 Z2393 126),Z3719,(R Z5406 u90 90)⟩,⟨(R u126 Z1530 126),Z2669,Z4227,(R (R Z5767 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5775 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u126 Z1546 126),Z2680,(R Z4267 u90 90)⟩,⟨⟨(R u7 Z341 7),(R Z6840 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1827,(R u57 Z3034 57),(R Z5027 u107 107)⟩,⟨⟨Z683,(R (R Z7502 u18 18) u28 28),Z683,Z683⟩,Z2171,Z3470,(R (R Z5221 u63 63) u127 127)⟩,⟨Z1103,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3735,(R (R (R Z5417 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5805 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z1666 1),(R u126 (R u120 Z2809 120) 126),Z4487⟩,⟨⟨(R u65 Z430 65),Z6884,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1859,(R u126 (R u121 Z3156 121) 126),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z7589 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2243,Z3533,Z5301⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R (R Z2505 u80 80) u104 104) u128 128),Z3801,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1726,(R u57 Z2942 57),(R Z4679 u117 117)⟩,⟨⟨Z519,Z6900,Z519,Z519⟩,(R (R u38 Z1945 38) u46 46),Z3324,(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z897,(R (R Z7754 u28 28) u104 104),Z897,Z897⟩,(R u76 Z2283 76),Z3609,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R Z2584 u18 18),Z3860,Z5632⟩⟩,⟨⟨⟨Z290,Z6248,Z290,Z290⟩,Z1788,(R u121 Z2961 121),(R Z4937 u90 90)⟩,⟨⟨Z621,Z7024,Z621,Z621⟩,Z2083,Z3390,(R (R Z5179 u84 84) u117 117)⟩,⟨Z977,Z2332,Z3689,(R (R Z5388 u90 90) u107 107)⟩,⟨(R u76 Z1439 76),Z2655,Z4115,(R Z5694 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1580,(R Z2689 u56 56),(R Z4287 u90 90)⟩,⟨⟨Z387,(R Z6858 u104 104),Z387,Z387⟩,Z1831,Z3071,Z5045⟩,⟨⟨(R Z699 u80 80),(R (R Z7522 u18 18) u28 28),(R Z699 u80 80),(R Z699 u80 80)⟩,Z2185,Z3498,(R Z5254 u117 117)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z2459,Z3756,(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z1689 65),(R (R Z2848 u23 23) u56 56),(R Z4575 u117 117)⟩,⟨⟨Z450,Z6888,Z450,Z450⟩,Z1871,(R u126 Z3197 126),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z778,(R Z7593 u28 28),Z778,Z778⟩,Z2248,Z3550,(R (R (R Z5309 u63 63) u117 117) u127 127)⟩,⟨(R u120 Z1223 120),(R u57 Z2516 57),Z3809,(R Z5504 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5852 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1746,(R u57 Z2946 57),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u76 Z576 76),Z6929,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u7 Z1981 7),Z3351,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z913 u84 84),(R (R Z7810 u104 104) u116 116),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u76 Z2287 76),Z3616,(R Z5357 u90 90)⟩,⟨(R Z1363 u28 28),(R Z2608 u116 116),Z3866,(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z6363 u18 18) u28 28),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R (R Z1814 u67 67) u103 103),(R u62 (R u57 Z2966 57) 62),Z4956⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z7097 u28 28),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R u57 Z2099 57),Z3427,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨(R (R Z994 u18 18) u28 28),Z2344,Z3696,(R Z5395 u90 90)⟩,⟨Z1461,(R Z2660 u116 116),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z5704 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1614,Z2744,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u1 Z396 1),(R Z6864 u104 104),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1835,(R (R Z3097 u28 28) u64 64),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z703,(R Z7533 u18 18),Z703,Z703⟩,Z2194,Z3505,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z2475 u46 46) u64 64),Z3776,Z5471⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5822 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1698 65),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4595 u107 107)⟩,⟨⟨(R Z462 u12 12),Z6892,(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R u126 Z3209 126),(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨Z811,(R Z7616 u116 116),Z811,Z811⟩,Z2256,Z3568,(R Z5319 u90 90)⟩,⟨(R u57 Z1248 57),(R u121 Z2535 121),Z3824,(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5862 u63 63) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,Z1758,(R u121 Z2952 121),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u76 Z586 76),(R (R Z6949 u18 18) u28 28),(R u76 Z586 76),(R u76 Z586 76)⟩,(R u7 Z1990 7),Z3357,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨Z926,(R (R Z7825 u104 104) u116 116),Z926,Z926⟩,Z2310,Z3645,(R Z5375 u90 90)⟩,⟨Z1377,Z2619,Z3875,(R (R Z5671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z6411 u28 28),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1818,(R u126 (R u121 Z2992 121) 126),Z4964⟩,⟨⟨Z653,(R Z7298 u80 80),Z653,Z653⟩,(R u121 Z2128 121),Z3443,(R Z5201 u90 90)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u126 Z2384 126),Z3712,(R Z5401 u90 90)⟩,⟨Z1496,(R Z2664 u116 116),Z4215,(R Z5759 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5800 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1656 u80 80) u128 128),(R u62 Z2781 62),Z4415⟩,⟨⟨(R u65 Z422 65),(R Z6875 u104 104),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1839,(R (R Z3123 u116 116) u128 128),(R Z5063 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z7561 u18 18),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2207,Z3519,(R Z5294 u117 117)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z2481,Z3783,(R Z5484 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z1704 65),(R u57 Z2938 57),Z4643⟩,⟨⟨(R u76 Z481 76),(R Z6896 u104 104),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u38 Z1930 38),Z3319,(R Z5092 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z7742 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2279,Z3589,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨(R u121 Z1279 121),(R u121 Z2548 121),Z3837,(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6030,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1763 u102 102),(R u121 Z2956 121),(R Z4915 u84 84)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6976,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R u7 Z1997 7),Z3384,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127)⟩,⟨(R Z943 u23 23),(R Z2320 u46 46),Z3663,(R (R (R Z5381 u63 63) u90 90) u127 127)⟩,⟨Z1393,Z2632,Z3879,Z5680⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6796 u18 18) u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1823,(R u57 Z3021 57),Z5019⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z7413 u28 28) u80 80),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z2157 u46 46),Z3454,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨(R (R Z1097 u18 18) u30 30),Z2401,Z3722,(R (R (R Z5407 u63 63) u90 90) u127 127)⟩,⟨(R u126 Z1535 126),Z2670,Z4231,Z5768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5778 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1553,Z2681,(R Z4275 u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z6841 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1828,(R u121 Z3046 121),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z687,(R Z7506 u18 18),Z687,Z687⟩,Z2177,Z3471,Z5241⟩,⟨Z1114,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3737,Z5425⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z1668 1),(R u126 (R u120 Z2813 120) 126),(R Z4499 u117 117)⟩,⟨⟨(R u65 Z431 65),Z6885,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1865 u104 104) u116 116),(R u126 (R u121 Z3157 121) 126),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z7590 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2244,Z3534,(R (R Z5302 u63 63) u127 127)⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R (R Z2506 u80 80) u104 104) u128 128),Z3805,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5842 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u38 Z1729 38),(R u57 Z2943 57),Z4687⟩,⟨⟨(R u76 Z522 76),Z6919,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R u38 Z1948 38) u46 46),Z3326,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨Z909,(R Z7763 u28 28),Z909,Z909⟩,(R u76 Z2284 76),Z3610,(R Z5353 u90 90)⟩,⟨Z1341,(R Z2585 u18 18),Z3861,Z5641⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6268,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1790,(R u121 Z2962 121),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z625,Z7059,Z625,Z625⟩,(R u57 Z2086 57),Z3413,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨Z980,Z2336,Z3691,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2656,(R (R Z4119 u63 63) u127 127),Z5696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5788 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u87 Z1590 87),Z2735,(R Z4291 u90 90)⟩,⟨⟨(R u1 Z389 1),Z6859,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1832,(R Z3092 u64 64),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R Z700 u80 80),(R (R Z7523 u18 18) u28 28),(R Z700 u80 80),(R Z700 u80 80)⟩,Z2186,Z3500,(R Z5273 u117 117)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z2461,Z3759,Z5466⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z1692 65),(R (R (R Z2850 u23 23) u56 56) u63 63),Z4583⟩,⟨⟨Z459,Z6889,Z459,Z459⟩,(R u38 Z1879 38),(R u126 Z3204 126),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R Z779 u12 12),(R Z7594 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2250,Z3563,(R (R Z5312 u63 63) u127 127)⟩,⟨Z1235,(R u57 Z2518 57),Z3818,(R (R (R Z5505 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5856 u63 63) u127 127),Z164,Z164⟩,Z1752,(R u57 Z2947 57),(R Z4715 u117 117)⟩,⟨⟨(R u76 Z580 76),Z6931,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u7 Z1984 7),Z3352,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7813 u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u76 Z2288 76),Z3619,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩,⟨(R Z1365 u28 28),Z2611,Z3868,(R Z5663 u107 107)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z6395 u18 18) u116 116),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R (R Z1815 u67 67) u107 107),(R u62 (R u57 Z2970 57) 62),(R Z4957 u107 107)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z7132 u28 28) u104 104),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R u121 Z2115 121),Z3428,(R Z5195 u90 90)⟩,⟨Z1023,Z2346,Z3707,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩,⟨(R Z1472 u30 30),(R Z2661 u116 116),(R Z4191 u90 90),(R (R Z5707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5796 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2772,Z4319⟩,⟨⟨(R u1 Z398 1),Z6865,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1836,(R (R Z3118 u116 116) u128 128),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R Z704 u80 80),(R Z7549 u18 18),(R Z704 u80 80),(R Z704 u80 80)⟩,Z2196,Z3506,(R Z5288 u117 117)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z2477 u46 46) u64 64),Z3778,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5827 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1700 65),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u76 Z470 76),Z6893,(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R u126 Z3210 126) u128 128),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7628 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2259,Z3569,(R Z5320 u90 90)⟩,⟨(R u121 Z1274 121),(R u121 Z2541 121),Z3825,(R (R (R Z5583 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1759 u102 102),(R u121 Z2953 121),(R Z4904 u84 84)⟩,⟨⟨(R u76 Z587 76),(R Z6953 u18 18),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u7 Z1993 7),Z3359,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z938 u23 23),(R Z7828 u116 116),(R Z938 u23 23),(R Z938 u23 23)⟩,(R Z2316 u46 46),Z3647,(R Z5376 u90 90)⟩,⟨Z1379,Z2620,Z3876,(R Z5673 u107 107)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z6412 u28 28),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1819,(R u126 (R u121 Z2996 121) 126),Z4977⟩,⟨⟨Z654,(R Z7308 u18 18),Z654,Z654⟩,Z2136,Z3445,(R Z5202 u90 90)⟩,⟨Z1076,(R u126 Z2386 126),Z3713,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩,⟨Z1497,Z2665,(R Z4219 u107 107),(R (R (R Z5760 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1658 u80 80) u128 128),(R u62 (R u38 Z2789 38) 62),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z6876 u104 104) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1846,(R u62 (R u57 Z3129 57) 62),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z7568 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2210,Z3527,Z5296⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z2501 u104 104) u128 128),Z3786,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5837 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1712,(R u57 Z2939 57),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R Z491 u90 90),Z6897,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u38 Z1931 38),Z3321,(R Z5096 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z7743 u28 28) u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2280,Z3593,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩,⟨(R u121 Z1280 121),Z2560,Z3840,(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z6032,Z247,Z247⟩,(R Z1764 u102 102),(R u121 Z2957 121),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z599,(R Z6993 u28 28),Z599,Z599⟩,(R u38 Z2032 38),Z3385,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨(R u87 Z961 87),Z2321,Z3670,(R (R Z5382 u90 90) u107 107)⟩,⟨(R u76 Z1426 76),Z2635,Z3881,(R (R Z5686 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6800 u18 18),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1824,(R u57 Z3022 57),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z2159 u46 46),Z3456,Z5216⟩,⟨(R (R Z1098 u18 18) u30 30),Z2402,Z3727,(R (R (R Z5411 u63 63) u90 90) u127 127)⟩,⟨(R u126 Z1536 126),Z2674,(R Z4239 u117 117),Z5769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5782 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1554,Z2682,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u7 Z343 7),(R (R Z6843 u28 28) u104 104),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1829,(R u121 Z3048 121),Z5036⟩,⟨⟨Z695,(R (R Z7512 u18 18) u28 28),Z695,Z695⟩,Z2180,Z3472,Z5245⟩,⟨Z1124,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3739,Z5429⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5807 u107 107) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z1669 1),(R u126 Z2816 126),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z436,(R Z6886 u80 80),Z436,Z436⟩,(R (R Z1869 u104 104) u116 116),(R u62 Z3181 62),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z768,(R Z7591 u28 28),Z768,Z768⟩,Z2245,Z3545,(R (R Z5306 u63 63) u127 127)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R u57 Z2509 57),Z3806,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5846 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1740,(R u57 Z2944 57),(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z6923,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,(R (R u38 Z1949 38) u46 46),Z3331,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7808 u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2285,Z3613,(R (R Z5354 u90 90) u107 107)⟩,⟨Z1353,(R Z2586 u18 18),Z3863,(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6272,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1791,(R u121 Z2963 121),(R Z4950 u90 90)⟩,⟨⟨Z635,(R Z7073 u80 80),Z635,Z635⟩,(R u57 Z2089 57),Z3422,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨Z989,Z2339,Z3692,(R Z5390 u90 90)⟩,⟨Z1447,Z2658,(R Z4123 u84 84),(R (R Z5697 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5789 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1602 u79 79) u127 127),Z2740,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u1 Z392 1),Z6860,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1833,(R (R Z3093 u28 28) u64 64),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R Z701 u80 80),(R (R (R Z7526 u18 18) u28 28) u104 104),(R Z701 u80 80),(R Z701 u80 80)⟩,Z2187,Z3501,(R (R Z5276 u63 63) u127 127)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z2463,Z3762,Z5467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5817,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z1694 65),(R u120 (R u87 Z2858 87) 120),(R (R Z4585 u63 63) u127 127)⟩,⟨⟨Z460,Z6890,Z460,Z460⟩,Z1897,(R u126 Z3207 126),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z780 u12 12),(R (R Z7595 u28 28) u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2253,Z3564,(R Z5317 u90 90)⟩,⟨(R u57 Z1239 57),(R u57 Z2521 57),Z3821,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5858 u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1753,(R u57 Z2948 57),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨(R u76 Z581 76),(R Z6937 u80 80),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u7 Z1986 7),Z3353,(R Z5150 u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z7815 u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2289 u107 107),Z3620,(R (R Z5373 u90 90) u107 107)⟩,⟨Z1370,(R Z2612 u116 116),Z3873,Z5665⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z6409 u28 28),(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R (R Z1816 u67 67) u103 103) u107 107),(R u62 (R u57 Z2971 57) 62),Z4960⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z7217 u28 28),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u121 Z2117 121),Z3430,(R (R Z5199 u90 90) u107 107)⟩,⟨Z1032,(R u126 Z2377 126),Z3708,(R Z5397 u90 90)⟩,⟨Z1485,(R Z2662 u116 116),Z4195,(R Z5754 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5797 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u62 Z2777 62),Z4331⟩,⟨⟨(R u65 Z415 65),(R Z6867 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1837,(R (R Z3119 u116 116) u128 128),(R Z5058 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7554 u18 18),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2198,Z3512,(R (R Z5291 u63 63) u127 127)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z2478 u46 46) u64 64),Z3780,(R (R (R Z5480 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5831 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1701 65),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u76 Z477 76),Z6894,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u38 Z1925 38),Z3317,(R Z5088 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z7695 u28 28) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2264 u12 12),Z3570,(R Z5321 u90 90)⟩,⟨(R u121 Z1276 121),(R u121 Z2542 121),Z3830,(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5868 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1760 u102 102),(R u121 Z2954 121),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u76 Z592 76),(R Z6955 u18 18),(R u76 Z592 76),(R u76 Z592 76)⟩,(R u7 Z1995 7),Z3372,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R Z940 u23 23),(R (R Z7844 u104 104) u116 116),(R Z940 u23 23),(R Z940 u23 23)⟩,(R Z2318 u46 46),Z3649,(R (R Z5378 u90 90) u117 117)⟩,⟨Z1386,Z2623,Z3877,(R Z5678 u107 107)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6695 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1820,(R u126 (R u121 Z2997 121) 126),Z5000⟩,⟨⟨Z657,(R Z7322 u28 28),Z657,Z657⟩,Z2145,Z3447,(R (R Z5204 u90 90) u117 117)⟩,⟨Z1079,(R u126 Z2390 126),Z3715,(R (R Z5404 u90 90) u117 117)⟩,⟨Z1498,Z2668,Z4223,Z5761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5802 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1659,(R u62 Z2790 62),Z4431⟩,⟨⟨(R u65 Z427 65),(R Z6879 u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1848,(R u62 (R u57 Z3130 57) 62),(R Z5065 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z7578 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2212,Z3530,(R (R Z5297 u63 63) u127 127)⟩,⟨Z1182,(R (R Z2503 u80 80) u128 128),Z3789,Z5488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5838,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u38 Z1723 38),(R u57 Z2940 57),(R Z4659 u117 117)⟩,⟨⟨(R Z514 u12 12),Z6898,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u38 Z1936 38),Z3322,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z7749 u28 28) u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u76 Z2281 76),Z3595,(R (R Z5348 u90 90) u117 117)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),Z2581,Z3854,(R (R (R Z5624 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6043 u80 80),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1773,(R u121 Z2958 121),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨Z609,(R Z6995 u28 28),Z609,Z609⟩,(R u38 Z2041 38),Z3386,(R Z5172 u84 84)⟩,⟨(R (R Z967 u67 67) u84 84),Z2325,Z3675,(R (R Z5383 u90 90) u107 107)⟩,⟨Z1427,Z2637,Z4071,Z5691⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6808 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1825,(R u57 Z3032 57),(R Z5023 u107 107)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z7491 u18 18) u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R Z2161 u46 46),Z3458,(R Z5218 u117 117)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R (R Z2449 u79 79) u103 103) u107 107),Z3729,(R (R Z5413 u90 90) u117 117)⟩,⟨(R u126 Z1541 126),Z2675,Z4247,Z5772⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16383 ok16383)
