import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 1071975472529522768) (lf 90117)) (node (lf 1008911880453079184) (lf 94568469331996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 1103492969312894996) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 972881983049285652) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 86321394720901) (lf 3457383) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292645) (lf 9150503889449974857772) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 101166881923120) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826438291535) (lf 972865490777276442) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 8191246169420499304480) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 103914654638235) (lf 123152013983755) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325103) (lf 8265123239698251857992) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612319) (lf 8560181039900245147660) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260681) (lf 972885283060613162) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 139648446742556) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 936831193717538838) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 828747003898052630) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 134705745166440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726385) (lf 891813891624452122) (lf 7315726385) (lf 7315726385))) (node (node (lf 10000416900) (lf 1106006) (lf 10000416900) (lf 10000416900)) (node (lf 16577454231) (lf 9150485882748046737466) (lf 16577454231) (lf 16577454231)) (node (lf 136354476007624) (lf 8191048000041778364428) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007707) (lf 828759099465662500) (lf 1007707) (lf 1007707))) (node (node (lf 8117414157133615939732) (lf 900814488306286616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421873) (lf 1035940071327170636) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025179345) (lf 7674521155976508391444) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227925) (lf 1044953872617766960) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1116978477548617756) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013061) (lf 134704671227936) (lf 119311039013061) (lf 119311039013061)) (node (lf 136355080093896) (lf 972867689532129302) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 112163608428616) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 1103509465343000646) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 8781587012478017601562) (lf 811091) (lf 811091))) (node (node (lf 1261025489527685140) (lf 918836583665713163) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105016045559979) (lf 981890277923520576) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 828753600296828940) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826438225983) (lf 8560226089090658467876) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829783) (lf 900825483422728216) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 1008926170010091610) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746396616225063072) (lf 828750302298767380) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3473693) (lf 1071965575314260038) (lf 3473693) (lf 3473693)))) (node (node (node (lf 598041) (lf 3342687) (lf 598041) (lf 598041)) (node (lf 11745468587) (lf 126455380754476) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 1103478676869480486) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 118759605059606) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5436219409) (lf 5637341195) (lf 5436219409) (lf 5436219409)) (node (lf 4362477613) (lf 139651667968076) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 5534689831825006821388) (lf 5436416017) (lf 5436416017)) (node (lf 958549) (lf 828755800662294560) (lf 958549) (lf 958549))) (node (node (lf 120409073868947) (lf 112159514984524) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 8043699260418551283784) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034775) (lf 7453277316283856453644) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249067201) (lf 1071957877524906022) (lf 17249067201) (lf 17249067201))) (node (node (lf 53330676293657) (lf 1144026463994478616) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 1103475376589717516) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 7674593213570546450452) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260715) (lf 972886384317087812) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286731) (lf 3506497) (lf 1071984269159415912) (lf 286731)) (node (lf 2886000675) (lf 9150359765465805717532) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347394) (lf 134704671129620) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 135805726941351) (lf 8560181044298291658772) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 3375473) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460059301) (lf 1144008871808516140) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 1103492971191943216) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 828753601236353050) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 918828891312324652) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 126458870415456) (lf 12416606359) (lf 12416606359)) (node (lf 14698569923) (lf 828744804203675660) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456473) (lf 1044953871544025120) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506572230805) (lf 139646433263627) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200551866527) (lf 9371927884122838220872) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161129118) (lf 8560199054298754662412) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244301) (lf 1044953872215113770) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3375437) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 8043645193033766928412) (lf 6778363941) (lf 6778363941)) (node (lf 5436416071) (lf 765696606900404250) (lf 5436416071) (lf 5436416071)) (node (lf 860263) (lf 6493974572352735019030) (lf 860263) (lf 860263))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 136351925076026) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1103509464806129726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479536) (lf 1044936278955327514) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 47830433718291) (lf 15033491552) (lf 47830433718291) (lf 47830433718291)) (node (lf 1107989974287270038) (lf 1144016568389894202) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354476007624) (lf 7305631306099873546252) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105589) (lf 7674638258362913259556) (lf 2105589) (lf 2105589))) (node (node (lf 1302559) (lf 12482723864) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 9372062994310682837068) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 5903651739295679725588) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277079) (lf 118760007991358) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 401447) (lf 8486511165991677591580) (lf 401447) (lf 401447)) (node (lf 8560262142083443769540) (lf 1103473179177041956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960203) (lf 972868789043773462) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 1103509465611436106) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 828752502127362080) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 102261292744715) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 1116998268757917760) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 8781397853597086302220) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14093884496544365527102) (lf 828755801064947750) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095707) (lf 981890277923356696) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1144034160576069722) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7674566191972782178324) (lf 15504007363) (lf 15504007363)) (node (lf 3211553) (lf 999913478834339920) (lf 3211553) (lf 3211553)))) (node (node (node (lf 221195) (lf 3490145) (lf 221195) (lf 221195)) (node (lf 12550791339) (lf 864785692227010604) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 1103486373450989606) (lf 14698537163) (lf 14698537163)) (node (lf 892973) (lf 972891878788300822) (lf 892973) (lf 892973))) (node (node (lf 11879587985) (lf 9060515864) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 819284) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 6124985642184786214924) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 8560081971703559094304) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 5772050443) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893935505438) (lf 9371864833728054919240) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909938767) (lf 891813890684928012) (lf 52232909938767) (lf 52232909938767)) (node (lf 1157564758855778496) (lf 999917875672891430) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 87046201075363972919787536) (lf 123151745466392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 999876090942701580) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 828759098391920660) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457325) (lf 972891881875308612) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 112160655638556) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1044916485665652756) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 972891878654083092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 1008900881242652716) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 118759067967536) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 7010528444612839030810) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 12482723851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 16643981412) (lf 12416508055) (lf 12416508055)) (node (lf 1531287650685304852) (lf 8781325796003048243212) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303956054201) (lf 7674593222366639472676) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914654638229) (lf 10469212184) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 9371954905720602493000) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 1044953870201847820) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 936849889374634032) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 11074289796) (lf 900805693153017884) (lf 11074289796) (lf 11074289796)) (node (lf 7047028805) (lf 1103472079396962336) (lf 7047028805) (lf 7047028805)) (node (lf 8121032805) (lf 7674566193072293806102) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 12885590080) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 118760410144836) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 7453376403172240179226) (lf 958547) (lf 958547))) (node (node (lf 1252047977422454807) (lf 1138788) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711688377) (lf 7527172407557188288576) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844703002698) (lf 6125057699778824273932) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007277) (lf 891813892295540772) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 688152) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 1144050653250650196) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345441489) (lf 7305604288900155785236) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162395) (lf 936856486981271620) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 860197) (lf 105564659515436) (lf 860197) (lf 860197)) (node (lf 1044953874766045382) (lf 134702523777060) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040878283) (lf 828759098526138390) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214731789) (lf 1105944) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1103512764549021776) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 8560027928508030550048) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 981890277923356683) (lf 102815008792731) (lf 102815008792731)) (node (lf 846779546229620890) (lf 9150566950839874437184) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 7305676342096147333132) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140203773386943) (lf 855785095410728998) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966841503) (lf 109956800512024) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 9371981940512506298464) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 6125057704176870785044) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211559) (lf 127557845844072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1269899) (lf 3391845) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 8486367059599694495788) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1103496269055787046) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 8560289131788860375062) (lf 1941709) (lf 1941709))) (node (node (lf 1204243) (lf 10470088732) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 14630469718) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 7010429357724455305228) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 936849888300892192) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 123151745466379) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 1035937872303784008) (lf 106115691405487) (lf 106115691405487)) (node (lf 105784551419033653416149022) (lf 1071957875780075532) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 828759099868315690) (lf 3318163) (lf 3318163))) (node (node (lf 106113677893777) (lf 1144034160575987736) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342661) (lf 1103472078591655956) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643271) (lf 855785094202769428) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506491) (lf 8560289157077627813956) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 123155772080156) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1103473178237517846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 999917874464931860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 109963645616186) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 1103512762401538096) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449944145) (lf 8781415875692177211418) (lf 7449944145) (lf 7449944145))) (node (node (lf 83418980732527781374738436) (lf 13690830859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819259543) (lf 139654620758136) (lf 12819259543) (lf 12819259543)) (node (lf 52232641372183) (lf 7305604284502109274124) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 8781397866791225835556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386137229) (lf 1035913683047514136) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047604256) (lf 112156897607756) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 6124994653782087483412) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293455) (lf 1071957878195994672) (lf 3293455) (lf 3293455)))) (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (node (lf 6912532515) (lf 8043699236229295472668) (lf 6912532515) (lf 6912532515)) (node (lf 128106595147973) (lf 101165808181280) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 6272631657866327261206) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 3473789) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 12885721152) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 1103496271203270726) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 8560199061995336056858) (lf 974931) (lf 974931))) (node (node (lf 18143619768341) (lf 16643981323) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909034) (lf 900825485301841984) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350227) (lf 7453223273088327909388) (lf 122610379350227) (lf 122610379350227)) (node (lf 1941693) (lf 1044936279626416164) (lf 1941693) (lf 1941693))) (node (node (lf 4228112407) (lf 819224) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 1117015860944044118) (lf 141300197695649) (lf 141300197695649)) (node (lf 8302034753247350751392) (lf 6051252713483388846100) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293467) (lf 936857586492899398) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1630343) (lf 3162463) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 11543429164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 1103503965503078436) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248842) (lf 855785094336987158) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 401425) (lf 105557411430411) (lf 401425) (lf 401425)) (node (lf 35737416622125) (lf 123158993305676) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 134706148081774) (lf 6510223439) (lf 6510223439)) (node (lf 1728691) (lf 7674593220167616217120) (lf 1728691) (lf 1728691))) (node (node (lf 120409073885339) (lf 112155958018059) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 1144019866924908608) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 8191120057635816423436) (lf 15101305037) (lf 15101305037)) (node (lf 1153061708313116862) (lf 936849888703545382) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 35736342732825) (lf 1144024264971190296) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235342531) (lf 1144050653250650212) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280612) (lf 972867689397911572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457321) (lf 1071984267011932264) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292772) (lf 900814489246040108) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388872717) (lf 1103509463195516966) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 7010483408616565243930) (lf 8523735143) (lf 8523735143))) (node (node (lf 5570207763) (lf 864776894657298443) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 16643981398) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 7674512144379207122956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783975) (lf 1071957877122252832) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279039888305635340) (lf 1008926169741606923) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575583) (lf 109957874368584) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 7453367388276404027404) (lf 123710025195679) (lf 123710025195679)) (node (lf 3383707) (lf 891813892698193962) (lf 3383707) (lf 3383707))) (node (node (lf 864779649745649808) (lf 136347495727128) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 109964384813188) (lf 134702523645972) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777063) (lf 118759605043220) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244351) (lf 1044953874094161990) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 8560289163674697580624) (lf 155653)) (node (lf 1008911880453062800) (lf 7084324429206577840156) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687883331) (lf 936830094205911060) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 8560145015501272629268) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95117487743109) (lf 3244399) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511147) (lf 981879282807242796) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 1103486374122078256) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538181550126) (lf 6493992588950267789338) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 136354072559706) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 6051207673089068548108) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 972891879459389472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506840682651) (lf 1117015862219309152) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325087) (lf 981894676641169480) (lf 12819325087) (lf 12819325087)) (node (lf 1144037465621479630) (lf 8781541968785162420236) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326217) (lf 972886382572257322) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8043618171436002656284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 1103496267982045206) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274597) (lf 7010456384819777716246) (lf 7047274597) (lf 7047274597))) (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 123157785346106) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 134706147819630) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315529777) (lf 909828290133966874) (lf 7315529777) (lf 7315529777))) (node (node (lf 85771907383428) (lf 704523) (lf 85771907383428) (lf 85771907383428)) (node (lf 16577257623) (lf 918836585276473402) (lf 16577257623) (lf 16577257623)) (node (lf 15034163400) (lf 8781343810401557757964) (lf 15034163400) (lf 15034163400)) (node (lf 1007675) (lf 7010555471708161441828) (lf 1007675) (lf 1007675))) (node (node (lf 8117414157133615939724) (lf 1008900880973791256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421857) (lf 1117004865827799116) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490649) (lf 972859992816402452) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162391) (lf 1071975470382039088) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 981870487385358364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 999887086058979360) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 8560027923010472411158) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 3408255) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 13422461000) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 1103512763877933126) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 1044953871141371930) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 918836587893719098) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 1035933474257272896) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 7305658327697637818380) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529118) (lf 1044953871812460580) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819112095) (lf 918839882200645656) (lf 12819112095) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 9150593986731289870426) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859683) (lf 7010483405318030360596) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 936859785516154954) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989885655154692) (lf 3375457) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 102815948431523) (lf 136350985551916) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 101166210785318) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941613) (lf 999900282413105174) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 9060401176) (lf 10805715085) (lf 10805715085)) (node (lf 401453) (lf 704596) (lf 401453) (lf 401453)) (node (lf 101553310987325458780586000) (lf 5682263784414951669772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 972870988738150432) (lf 2040053) (lf 2040053))) (node (node (lf 6862900449933387776138) (lf 1117004865827602443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 918844281857867848) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 7674638245168773726220) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249018081) (lf 8191246172719034187814) (lf 17249018081) (lf 17249018081))) (node (node (lf 87045020344130017658339344) (lf 123151745450008) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 1103478675124649996) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 972868788909555732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309867) (lf 8560181070686570725444) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 8781695136252470034526) (lf 548875)) (node (lf 3422871587) (lf 102265050841116) (lf 3422871587) (lf 3422871587)) (node (lf 12027736550504854519879) (lf 118757188919316) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407143297191) (lf 7674755343157132083220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 8265123224305089069100) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1103496269726875696) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718415) (lf 7453232287984164061210) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 1008900880973791243) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 136354475212896) (lf 12819308711) (lf 12819308711)) (node (lf 14698569875) (lf 7010438364923710062604) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 8560289137286418513952) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914386186381) (lf 1117019160754192486) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 1008916274405441608) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621381278) (lf 8781559983183671934988) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260685) (lf 882806693846089776) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 8486367050803601473564) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028807) (lf 909811794976522266) (lf 7047028807) (lf 7047028807)) (node (lf 8121032805) (lf 828750302432985110) (lf 8121032805) (lf 8121032805))) (node (node (lf 647215) (lf 3539321) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1103490773510832196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260282928) (lf 7674701303260138422298) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 47830836387863) (lf 15033524320) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107986675349635222) (lf 102261292974138) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354476007624) (lf 7453205258689818394636) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105581) (lf 972874287541518372) (lf 2105581) (lf 2105581))) (node (node (lf 2214846491) (lf 12885426200) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 1035947767908483156) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709890961617) (lf 6125012668180596998164) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293463) (lf 999903583229689918) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 9371954881531346681884) (lf 7046832167) (lf 7046832167)) (node (lf 972891882211819716) (lf 1103475378200330276) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040960171) (lf 8191102048734865047574) (lf 16040960171) (lf 16040960171))) (node (node (lf 7600842271574581133446) (lf 3539327) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 13422592072) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 118761215451216) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 7674584212968361459744) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897477251082) (lf 1144016568389681163) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855787295844221098) (lf 8265123235300205346880) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 6494019602851450667020) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 141304358887615) (lf 828759099599880230) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966579355) (lf 1035933474257109016) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9372063002007264231514) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 972865490374623252) (lf 15504007331) (lf 15504007331)) (node (lf 3244321) (lf 1044949475108126800) (lf 3244321) (lf 3244321)))) (node (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 12550758563) (lf 8043645201829859950636) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1103489671985922086) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 8560226081394077073430) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 126452897726488) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 15435874388) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 6272559594774731063308) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 882806692772347936) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618172539877081226) (lf 119852807913483) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732696719620923834398) (lf 981894675970031688) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825364451415) (lf 909828289194442764) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 1044953871946678310) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910173) (lf 6711590936) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 1103512759985618956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 7674638249566820237332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 8191291225207982391364) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 9518817198302440800260) (lf 3227973) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11476967587) (lf 10469670940) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 1103512760522489876) (lf 127007486189767) (lf 127007486189767)) (node (lf 8781695141208057757862) (lf 8191291198819703324692) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 3506545) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 9150593961442522431532) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 999895882152001584) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712428351662) (lf 7305676349792728727578) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 17046683748) (lf 16577405095) (lf 16577405095)) (node (lf 12544308434414017740820) (lf 6272586616372495335436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136904835801273) (lf 972868789983297572) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506840682645) (lf 918820090991050776) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356162593) (lf 1035937872303915080) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556818512) (lf 8781695091172493295628) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211535) (lf 118759605272624) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 8265042150715703230492) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047094345) (lf 1103473178908606496) (lf 7047094345) (lf 7047094345)) (node (lf 8121032777) (lf 972865490508840982) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 3391869) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 12885606464) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 1103509465208782916) (lf 6376005711) (lf 6376005711)) (node (lf 958515) (lf 7674755346455666966554) (lf 958515) (lf 958515))) (node (node (lf 1252047977422446610) (lf 15436144742) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16644571321) (lf 900825484228100160) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002650) (lf 6272631652368769122316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007261) (lf 936849888569327652) (lf 2007261) (lf 2007261))) (node (node (lf 2080595991) (lf 704536) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 119853479051350) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709622460577) (lf 7453178241490100633620) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195163) (lf 118760410644548) (lf 3195163) (lf 3195163)))) (node (node (node (lf 882795696851353733) (lf 3440987) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 860209) (lf 109962706092076) (lf 860209) (lf 860209)) (node (lf 1044953874766045380) (lf 1103486373316771876) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040878251) (lf 7674638250666331865110) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473613) (lf 1138712) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 13690896460) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 134705074339934) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 6494001599448057430048) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 1008911876090232843) (lf 120407194837147) (lf 120407194837147)) (node (lf 855786745484361882) (lf 8486511185782886891584) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 7453250294686092181516) (lf 15101305051) (lf 15101305051)) (node (lf 1153061708850118878) (lf 882806693175001126) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8191210140627843104918) (lf 109956934729752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 9372063005305799114848) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 6272631656766815633428) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 130856380727406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1400971) (lf 3424613) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 134704671277094) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 6125039693076896153626) (lf 1941677) (lf 1941677))) (node (node (lf 1543675923) (lf 10469212171) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 15033172054) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 7231790286609372577804) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114800375) (lf 118759605141536) (lf 17114800375) (lf 17114800375))) (node (node (lf 15944730714125) (lf 6711590923) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 1117002666804412488) (lf 106115691405471) (lf 106115691405471)) (node (lf 105785658228184424664121374) (lf 7305766414088694906892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 7674638261661448142890) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 1035951066443415576) (lf 123705863938193) (lf 123705863938193)) (node (lf 112163609419970) (lf 1103473178103300116) (lf 112163609419970) (lf 112163609419970)) (node (lf 128108608643239) (lf 882806691967041556) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 972891882009526342) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 10469802012) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 1103478675795738646) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1908841) (lf 1044953870738718740) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 3506547) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 112162668904506) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 134703329247300) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944113) (lf 828759098794573850) (lf 7449944113) (lf 7449944113))) (node (node (lf 85771907383428) (lf 1106004) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013854871) (lf 7527172404258653405242) (lf 12013854871) (lf 12013854871)) (node (lf 12618104422856248672326) (lf 7453178237092054122508) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9187586568371679461560) (lf 6494019616045590200356) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 121506572181645) (lf 1144000075715018776) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047604256) (lf 1117004865827668044) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556703776) (lf 6272568606372032331796) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326223) (lf 7674701315354766327856) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (node (lf 1324114368627269666) (lf 918820092602056732) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 119311039013063) (lf 909815093511405600) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080093896) (lf 6493992586751244533782) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433739) (lf 3506557) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 126456722931776) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 134704671539270) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 972891879056736282) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 16644137080) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909018) (lf 918839883811356736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 8560027917512914272268) (lf 122610379350171) (lf 122610379350171)) (node (lf 1810621) (lf 1071957877390688292) (lf 1810621) (lf 1810621))) (node (node (lf 6375596055) (lf 15435874328) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 136347495727190) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005191840) (lf 6125039689778361270292) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326235) (lf 118760544862278) (lf 3326235) (lf 3326235)))) (node (node (node (lf 204805) (lf 3244383) (lf 204805) (lf 204805)) (node (lf 10994466657705893576714) (lf 119858310889516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500821782538) (lf 1103509463061299236) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723248810) (lf 882806692101259286) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 663569) (lf 109960223064088) (lf 663569) (lf 663569)) (node (lf 4362477615) (lf 13691027532) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 130856380227694) (lf 5436448841) (lf 5436448841)) (node (lf 1108019663920054450) (lf 972868789714862112) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102815008776339) (lf 981896874993221643) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559213) (lf 9372062987713613070400) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 8560054939110678544396) (lf 15101304989) (lf 15101304989)) (node (lf 1148553160883421374) (lf 118759605190694) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 53328528777241) (lf 112155823800344) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 1103463281961631756) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 8560027921910960783380) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522857) (lf 972891881472655422) (lf 3522857) (lf 3522857)))) (node (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 8265042159511796252716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162573) (lf 1103512761730449446) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 7305631313796454940698) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 918820090991050763) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 17046683734) (lf 1532083) (lf 1532083)) (node (lf 1008921229322158224) (lf 972858892767887372) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089207) (lf 7674701306558673305632) (lf 2089207) (lf 2089207))) (node (node (lf 1279038238836817932) (lf 119853479051275) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114341567) (lf 1035937872303800392) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862863) (lf 8191237151226128269324) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178761) (lf 909828291207708714) (lf 3178761) (lf 3178761))) (node (node (lf 1008894837821505680) (lf 1117019159478976536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112163408068740) (lf 101165002874900) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805324288199) (lf 999900282278887444) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277119) (lf 8560226109981379395658) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 8781650092559614853200) (lf 548869)) (node (lf 1335331) (lf 8043555121041219354652) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 1103496267847827476) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008828350631) (lf 7674737328758622568468) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 1116987273641623596) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 1103489672657010736) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 7453223280784909303834) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 11543863340) (lf 14161191059) (lf 14161191059)) (node (lf 12819308723) (lf 139652607492186) (lf 12819308723) (lf 12819308723)) (node (lf 6107619411) (lf 6272568601973985820684) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 8560226086891635212320) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86322065875085) (lf 1144037459110920203) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325179) (lf 8486484168583169130568) (lf 17114325179) (lf 17114325179)) (node (lf 1008928926708908190) (lf 972888579582279692) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178765) (lf 972891880130478122) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7379562406379015110684) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 134704671146006) (lf 4899528773) (lf 4899528773)) (node (lf 8121032807) (lf 6051252714582900473878) (lf 8121032807) (lf 8121032807))) (node (node (lf 253963) (lf 3449251) (lf 253963) (lf 253963)) (node (lf 8707709976289488486540) (lf 12483067962) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1103496270666399806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047094321) (lf 936849887898239002) (lf 7047094321) (lf 7047094321))) (node (node (lf 10470203524) (lf 14630469643) (lf 10470203524) (lf 10470203524)) (node (lf 855785096216887446) (lf 9371864826031473524794) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16644833497) (lf 6272613637970259607564) (lf 16644833497) (lf 16644833497)) (node (lf 1007725) (lf 7305703376888051138596) (lf 1007725) (lf 1007725))) (node (node (lf 8117414155484147122316) (lf 94564711235608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 1144026463994675276) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 8191029990041315360788) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211543) (lf 8560289146082511536176) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 3288653861) (lf 8486484144393913319452) (lf 3288653861) (lf 3288653861)) (node (lf 128107668906181) (lf 1103509462792863776) (lf 128107668906181) (lf 128107668906181)) (node (lf 16644907208) (lf 6494001593950499291158) (lf 16644907208) (lf 16644907208))) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 13422477384) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 936859781019861066) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 6125057710773940551712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 102260353220619) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 1144019866924777536) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 8560289139485441769508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966595743) (lf 105558753935384) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1035947767908565082) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7231844334202947633172) (lf 6913040483) (lf 6913040483)) (node (lf 3522845) (lf 999910180299456586) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 139649520484396) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 134702523793446) (lf 13758980291) (lf 13758980291)) (node (lf 893029) (lf 1044936278686892054) (lf 893029) (lf 893029))) (node (node (lf 11879456909) (lf 123154362794008) (lf 11879456909) (lf 11879456909)) (node (lf 4362477613) (lf 14630469716) (lf 4362477613) (lf 4362477613)) (node (lf 114912858317001) (lf 5903624713299868942348) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 828759099197227040) (lf 2023543) (lf 2023543))) (node (node (lf 8043492070650799079562) (lf 1117004867103031372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 8486421118188385828936) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701911) (lf 8560081960708442816524) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018049) (lf 972891879862042662) (lf 17249018049) (lf 17249018049))) (node (node (lf 87046200935750735069642768) (lf 6711574552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 792710508485935116) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 8560036929110215540756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391789) (lf 7674755369545411149892) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 105563585773596) (lf 6644097059) (lf 6644097059)) (node (lf 12027736550504854511682) (lf 1103503964429336596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805189808295) (lf 972888580119150612) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 981879283478380588) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 936845487771353136) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 6494019610548032061466) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 94564711235595) (lf 12013756563) (lf 12013756563)) (node (lf 12819308695) (lf 139653010145376) (lf 12819308695) (lf 12819308695)) (node (lf 119860928987282) (lf 7453160222693544607756) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303956185305) (lf 6494001601647080685604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506572230797) (lf 1144050654123114616) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 8486511190180933402696) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 972891878117212172) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293453) (lf 891813893100847152) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 11544076450) (lf 9371810766343270563868) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874309) (lf 936833392740794394) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 7010483406417541988374) (lf 7047258185) (lf 7047258185))) (node (node (lf 9961593105864873607178) (lf 3187075) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1103496271069052996) (lf 1695823) (lf 1695823)) (node (lf 1657385142991847472) (lf 7674728324857902694426) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1252017190694215698) (lf 1106020) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1107989974287171734) (lf 981886980059775034) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1794139) (lf 7674566187574735667212) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 8560081973902582349860) (lf 2105565) (lf 2105565))) (node (node (lf 2214846487) (lf 13422362648) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 126450683117652) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709890961569) (lf 6272586620770541846548) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326231) (lf 891820490707484740) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 860199) (lf 9372062967922403770396) (lf 860199) (lf 860199)) (node (lf 1044949476249747652) (lf 1103478676735262756) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906660523) (lf 8560036930209727168534) (lf 15906660523) (lf 15906660523))) (node (node (lf 1187857) (lf 85771235328024) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 999913474338046032) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 972867690203217952) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 918839882200645643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 981890278594658368) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 828755799320117260) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204310388959) (lf 972874287675736102) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819095703) (lf 1144019866924613656) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1117015860944076896) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 8191075026037589147668) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 1071971072872398928) (lf 3277089) (lf 3277089)))) (node (node (node (lf 614411) (lf 3539297) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 8265006130714777223212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 1103490771497566246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 999917874599149590) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 136348502523928) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 16643981396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 6493920523659648335884) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 891813892027105312) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 136348770959444) (lf 1286173) (lf 1286173)) (node (lf 11732696719070832476190) (lf 1008916274136907848) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451407) (lf 936849886958714892) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195139) (lf 8560289140584953397286) (lf 3195139) (lf 3195139))) (node (node (lf 123705863954589) (lf 139646433148952) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 1103464382010146836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 972874286467776532) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 8560226106682844512324) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 10469687324) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 1103469879702585366) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076843046387410583718) (lf 8560226080294565445652) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 3539313) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 1116987273641754668) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 1103503966308384816) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 7453250302382673575962) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190542357) (lf 12885426187) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577405079) (lf 136354877866086) (lf 16577405079) (lf 16577405079)) (node (lf 1531287650685190164) (lf 828747003226963980) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 9445854497302812360920) (lf 8191102056431446442020) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103914654638221) (lf 85767544340504) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 1117002666804543560) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 5903633724897170210836) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244303) (lf 999900284157935664) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 11544076420) (lf 900805694092541980) (lf 11544076420) (lf 11544076420)) (node (lf 114912455614661) (lf 792721503602212896) (lf 114912455614661) (lf 114912455614661)) (node (lf 991337) (lf 8191075027137100775446) (lf 991337) (lf 991337))) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 119859653066816) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1103512763743715396) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 972888580521803802) (lf 1007735) (lf 1007735))) (node (node (lf 10671546515) (lf 15435874315) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 900825484362317888) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 6493992581253686394892) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007229) (lf 118759605174308) (lf 2007229) (lf 2007229))) (node (node (lf 4228112411) (lf 14630469656) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1117012562409111638) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441441) (lf 7674539170375017906196) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244315) (lf 999906881764573252) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3473755) (lf 1237127) (lf 1237127)) (node (lf 1333122667527847972) (lf 112161729380396) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1663051) (lf 1103496268921569316) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 972874286601994262) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957261) (lf 102263641554968) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 13690912844) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 134705745428584) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 105559827677195) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559227) (lf 9371954901322555981888) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 7674611223571009454092) (lf 14832853197) (lf 14832853197)) (node (lf 1153061708850118846) (lf 891813892429758502) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1318945) (lf 109957874253848) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1117019159478976612) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 6493992585651732906004) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260711) (lf 1044957171689521246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1663115) (lf 3457381) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 9371810775139363586092) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 118758396878886) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 6272613645666841002010) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 10470121500) (lf 1812111379) (lf 1812111379)) (node (lf 105564995960976) (lf 819286) (lf 105564995960976) (lf 105564995960976)) (node (lf 8265082710607389065360) (lf 7305577262904345001996) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 999900283084193824) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 136348502523990) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117051) (lf 981894675970048072) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195727) (lf 7453340366678639755276) (lf 123710025195727) (lf 123710025195727)) (node (lf 3482023) (lf 8560081977201117233194) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 1144037459110920216) (lf 123708011454621) (lf 123708011454621)) (node (lf 918844288368394372) (lf 1103478675661520916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726957799) (lf 891813891221798932) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162431) (lf 8560226107782356140102) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 126454307012636) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 134702523662358) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274597) (lf 5903651740395191353366) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 12482936890) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 134704134553680) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449747505) (lf 7453277323980437848090) (lf 7449747505) (lf 7449747505))) (node (node (lf 85771907383428) (lf 688139) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819161239) (lf 900822185827434554) (lf 12819161239) (lf 12819161239)) (node (lf 12618104422856248672278) (lf 7674539165976971395084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854496202495295672) (lf 828755800930730020) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6936696433977169445004) (lf 11543085080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926222913568) (lf 1008918473428697164) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212121) (lf 6493929535256949604372) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178773) (lf 8191246178216592326704) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 981870486714220572) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 936836691275677728) (lf 128107132035271) (lf 128107132035271)) (node (lf 16644907238) (lf 828752501456273430) (lf 16644907238) (lf 16644907238))) (node (node (lf 1695883) (lf 3539325) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 118760544362566) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 8191291202118238208026) (lf 1007715) (lf 1007715))) (node (node (lf 2214797335) (lf 17046757502) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957843482) (lf 9371864829330008408128) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733439131) (lf 6272640659568023879692) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153055660864929980) (lf 7674728330355460833316) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 6375858207) (lf 16643981336) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545776) (lf 139646433263702) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005126304) (lf 6272613642368306118676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375389) (lf 999907981276201030) (lf 3375389) (lf 3375389)))) (node (node (node (lf 204817) (lf 3277151) (lf 204817) (lf 204817)) (node (lf 10994520702000933650442) (lf 123156845821996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 1103512761596231716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723052202) (lf 891813891356016662) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3288604689) (lf 112159246352408) (lf 3288604689) (lf 3288604689)) (node (lf 401455) (lf 126457528238156) (lf 401455) (lf 401455)) (node (lf 6510223437) (lf 1103509466953613406) (lf 6510223437) (lf 6510223437)) (node (lf 991349) (lf 8191102054232423186464) (lf 991349) (lf 991349))) (node (node (lf 120407194820755) (lf 1008918473160097803) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 918844280784126024) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 8781415867995595816972) (lf 14832738461) (lf 14832738461)) (node (lf 17249067257) (lf 999900283486847014) (lf 17249067257) (lf 17249067257))) (node (node (lf 53328528777233) (lf 112156897542168) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 1103472078054785036) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304034852) (lf 6494001592850987663380) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162411) (lf 1044953873557291070) (lf 3162411) (lf 3162411)))) (node (node (node (lf 81000833945388945089052676) (lf 3408231) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 900814490185564204) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531386436) (lf 1103478677137915946) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 7453205266386399789082) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422773267) (lf 85767678558219) (lf 3422773267) (lf 3422773267)) (node (lf 1466531) (lf 123159932829786) (lf 1466531) (lf 1466531)) (node (lf 1008921229187940496) (lf 8191020978444014092300) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023655) (lf 972881983854592032) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397525) (lf 1117012563684425818) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117039) (lf 1117002666804428872) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 7453376395475658784780) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211529) (lf 936849888971980842) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079196) (lf 1144040757645852696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112163609419908) (lf 1103486372243030036) (lf 112163609419908) (lf 112163609419908)) (node (lf 135805324288167) (lf 1044936278552674324) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309887) (lf 999917878491463760) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155659) (lf 3473729) (lf 1044957173837004894) (lf 155659)) (node (lf 2885984291) (lf 8264916049926136627228) (lf 2885984291) (lf 2885984291)) (node (lf 12027664488512367419458) (lf 936830094608564244) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135805726941383) (lf 972886381095862292) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577771) (lf 94564711579692) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 1103490772168654896) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 6272640667264605274138) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 10403111059) (lf 10403111059)) (node (lf 12416606375) (lf 15033204832) (lf 12416606375) (lf 12416606375)) (node (lf 5839151123) (lf 6493929530858903093260) (lf 5839151123) (lf 5839151123)) (node (lf 206716307144808) (lf 999917875270238240) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 103914386186389) (lf 136348770959460) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200551866543) (lf 9150566955237920948296) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479582) (lf 8191264172823892541452) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195149) (lf 999917875941326890) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 6778298403) (lf 864776896133988380) (lf 6778298403) (lf 6778298403)) (node (lf 57729796874311) (lf 1103509462121775126) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 6125039690877872898070) (lf 7047274569) (lf 7047274569))) (node (node (lf 385035) (lf 3473785) (lf 385035) (lf 385035)) (node (lf 8707709974640019669132) (lf 126456320278586) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 118760007491646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260479568) (lf 999900282681540634) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1237015) (lf 14630871130) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270054) (lf 102261292957754) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16644776136) (lf 828750301761896460) (lf 16644776136) (lf 16644776136)) (node (lf 208915397509228) (lf 7453277329477995986980) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 8117414157133615890572) (lf 1116987273641295896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389089) (lf 9150621000632472748108) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490641) (lf 8559964871516177481748) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227927) (lf 909831590682116158) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 319525) (lf 9150566931048665137180) (lf 319525) (lf 319525)) (node (lf 128107668971721) (lf 1044923082735419424) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960227) (lf 828753600967917590) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 999910175803162698) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 6493992592248802672672) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 981886979388424203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 981890277923536960) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 8560036924712169029644) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902398014) (lf 8781695104366632828964) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579287) (lf 105558888153112) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1117012562409193562) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 7305631310497920057364) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 118761215950928) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106507) (lf 3440993) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 9150422824656682041388) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 101166210834470) (lf 14698520779) (lf 14698520779)) (node (lf 893005) (lf 8191246163922941165590) (lf 893005) (lf 893005))) (node (node (lf 14026940557) (lf 123151744958475) (lf 14026940557) (lf 14026940557)) (node (lf 532529) (lf 15033172052) (lf 532529) (lf 532529)) (node (lf 123709085573325) (lf 6051198665889813790732) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 7674638256163890004000) (lf 8523817079) (lf 8523817079))) (node (node (lf 8043618172539944263818) (lf 1144026463994478603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956091) (lf 9150503904843137646664) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001951) (lf 882806691430170636) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248821441) (lf 8560226090190170095654) (lf 17248821441) (lf 17248821441))) (node (node (lf 87046201075363972919820304) (lf 119852807929880) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 134702523580428) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 6494019607249497178132) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440941) (lf 8560199085085080240196) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 109961632350236) (lf 3422904355) (lf 3422904355)) (node (lf 113812943986883) (lf 1103509461987557396) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266394310) (lf 8560199058696801173524) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 9150566939844758159404) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 134704671359024) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773452495) (lf 828755800259641370) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (node (lf 16577454265) (lf 15435874404) (lf 16577454265) (lf 16577454265)) (node (lf 1531287650685304900) (lf 8191029985643268849676) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303956185273) (lf 828753601907441700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521223348365) (lf 774704900767711256) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588751483038) (lf 9150593976835685220424) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843297) (lf 8191291194421656813580) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 909828291610361904) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 900805693018800156) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416069) (lf 1103509462390210586) (lf 5436416069) (lf 5436416069)) (node (lf 860261) (lf 7231844335302459260950) (lf 860261) (lf 860261))) (node (node (lf 1187979) (lf 3219847) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 112163071557696) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 134704671522884) (lf 5436465227) (lf 5436465227)) (node (lf 1657384043480219696) (lf 8560172040397571784730) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10256777031044749778962) (lf 819211) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1107989973884518550) (lf 1008908577824047162) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232909840411) (lf 972865489837752332) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105533) (lf 882806693040783396) (lf 2105533) (lf 2105533))) (node (node (lf 4228128799) (lf 13690830872) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 136347495727188) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 828747003763834900) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424537) (lf 909834889216999492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 401445) (lf 102266124582956) (lf 401445) (lf 401445)) (node (lf 1044953874296258756) (lf 792723702625468452) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906463915) (lf 6494019608349008805910) (lf 15906463915) (lf 15906463915))) (node (node (lf 139277) (lf 94560952975371) (lf 139277) (lf 139277)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 1103509466014089296) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 8191093047033168429088) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 105558888153099) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844155546) (lf 8486484164185122619456) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 7010528436916257636364) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204310388927) (lf 8560081975002093977638) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966579351) (lf 918844280247222296) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1144037459110953056) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 8560009907512451268628) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 122060287705182) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155211) (lf 3375461) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 864785693166534700) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1103492970520854566) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1044953870872936470) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845490254913676) (lf 139647037456408) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105564995961004) (lf 17046683732) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556881) (lf 828743704692031500) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800663) (lf 909828290536620064) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 119852807929867) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 109957874352200) (lf 12953575611) (lf 12953575611)) (node (lf 69825364418639) (lf 999900281742016524) (lf 69825364418639) (lf 69825364418639)) (node (lf 3219847) (lf 8781695105466144456742) (lf 3219847) (lf 3219847))) (node (node (lf 123708011454623) (lf 1008926169741606936) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342723) (lf 1103469879568367636) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777123) (lf 8560081965106489327636) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391803) (lf 1044953873959944260) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 119857237147676) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1103472078725873686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 8781587009179482718228) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 105565599039546) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 1103509463866605616) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 7674611231267590848538) (lf 7449976913) (lf 7449976913))) (node (node (lf 10182728842672787832836) (lf 13422878792) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819259559) (lf 139653412798566) (lf 12819259559) (lf 12819259559)) (node (lf 47834326425623) (lf 7010456379322219577356) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 8560036937906308562980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682637) (lf 85767678558232) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028256) (lf 9150620998433449492552) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818464) (lf 6051207677487115059220) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260687) (lf 1044936280431722544) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3260753) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 8486403079600620503068) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 134702523744288) (lf 119310502125765) (lf 119310502125765)) (node (lf 860233) (lf 8560009908611962896406) (lf 860233) (lf 860233))) (node (node (lf 1695889) (lf 3441021) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 123158187999296) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 936857581996605510) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 8191264180520473935898) (lf 974947) (lf 974947))) (node (node (lf 86871553228934) (lf 16644104312) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 8265042170506912530496) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 828752500785184780) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1941725) (lf 999900283352629284) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 15033171992) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 123152013983830) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191888) (lf 972862191839690772) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277083) (lf 909835988728627270) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 11543412780) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 134704671260708) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15235375275) (lf 8560081966206000955414) (lf 15235375275) (lf 15235375275))) (node (node (lf 270353) (lf 105562176487448) (lf 270353) (lf 270353)) (node (lf 3288719405) (lf 119860458373196) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 127557845344360) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7305658338692754096160) (lf 1859763) (lf 1859763))) (node (node (lf 120407060603027) (lf 1144019867529101376) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 1035933474257403968) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 972870987395973132) (lf 14832853149) (lf 14832853149)) (node (lf 1153061708849987774) (lf 909828290939273254) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 53328528793629) (lf 1035937872303685656) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 1144040757645852772) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 828752501322055700) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 1071978769453793374) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 7527172396562072010796) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 1103503965637296166) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 828750302701420570) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 837755296490422283) (lf 3422724115) (lf 3422724115)) (node (lf 105564995944592) (lf 15435874390) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 7453151215494289850380) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 1044936279357980704) (lf 2040055) (lf 2040055))) (node (node (lf 1279039888305635348) (lf 139646433148939) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575599) (lf 1008916274136924232) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862875) (lf 8191210129628363997196) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 882806693443436586) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454609) (lf 126450683117592) (lf 123708011454609) (lf 123708011454609)) (node (lf 918844288368394372) (lf 792714906532446228) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 936849887495585812) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211583) (lf 999917877820375110) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 136349911810076) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 909809595953266710) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 6125012669280108625942) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 3375481) (lf 139275) (lf 139275)) (node (lf 6936768500368374268044) (lf 12482953274) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 16443441336) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 7674638252865355120666) (lf 7315726417) (lf 7315726417))) (node (node (lf 10470203538) (lf 1138772) (lf 10470203538) (lf 10470203538)) (node (lf 16577454247) (lf 8486403096093294919738) (lf 16577454247) (lf 16577454247)) (node (lf 136904298930377) (lf 972862191302819852) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 8560054952304818077732) (lf 1040507) (lf 1040507))) (node (node (lf 8117288054694580748428) (lf 864785690750451736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421881) (lf 9150593979034708475980) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212113) (lf 828744804740546580) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195157) (lf 972891880533131312) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 85768618557468) (lf 15503515811) (lf 15503515811)) (node (lf 128107668906183) (lf 936836691678330912) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638249672) (lf 7674584207470803320854) (lf 15638249672) (lf 15638249672))) (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 999907976779907142) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 8560226083593100328986) (lf 1007699) (lf 1007699))) (node (node (lf 2214797333) (lf 17046683659) (lf 2214797333) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 105558888316992) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733373595) (lf 6494001588452941152268) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 972891879727824932) (lf 2089087) (lf 2089087))) (node (node (lf 10805829787) (lf 17046683672) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545760) (lf 1144050653250650198) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397715736690848) (lf 6493974571253223391252) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3440925) (lf 1044943977549987910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598033) (lf 3318163) (lf 598033) (lf 598033)) (node (lf 102816082665643) (lf 11543543852) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1103475378334548006) (lf 120410416455883) (lf 120410416455883)) (node (lf 129757540335786) (lf 936849887629803542) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5436088337) (lf 9060384792) (lf 5436088337) (lf 5436088337)) (node (lf 4362477615) (lf 136353133035596) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 1103512766159634536) (lf 6510223433) (lf 6510223433)) (node (lf 958565) (lf 8560036935707285307424) (lf 958565) (lf 958565))) (node (node (lf 120409073901723) (lf 112156897542155) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 918844280918343752) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 828759097855049740) (lf 1826911) (lf 1826911)) (node (lf 17249067233) (lf 1044936279760633894) (lf 17249067233) (lf 17249067233))) (node (node (lf 53330676293661) (lf 1035940071326973976) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 1103473177566429196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 828753600833699860) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179)))) (node (node (node (lf 81000834017446539126980612) (lf 3424615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 918828888695078956) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386380) (lf 134702523875376) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 7674566195271317061658) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 85768618082315) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 14630551642) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 8559955859918876213260) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 972886381901168672) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 1144034160575987723) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117023) (lf 1144024264971305032) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 8191246158425383026700) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227913) (lf 999900283755282474) (lf 3227913) (lf 3227913))) (node (node (lf 8265006124671624773776) (lf 1144050653250650136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 909808496441638932) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1071957876316946452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 1044953874765250640) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1420351b381ca46c602b82c3019546be21784e2a23f06d4034911ea35b02dc8d5c0c905e146a626a858ca34f00dc03f51a5816e0bd28d1c4af079646862148408a33f16cc27d479b8f3602b28cec13d025d466e0599199818a0bc28cbc77f10691fee0568797110a1fec1b45195815a1e5c44287fb06d9450e09e9142a3271e440565191866e0db28c7c1cf065d226645a88990d89463621d84faa31700f42188062a3130e4417a5187910a1fea873c0ad21ce07a28c2c0c505e9460e3d387b4a3030b1419347e390be1f8a8bfc055026e0734193517d81fe45e28bdc0c909f545e602a81cf026d45de1d38332a2eb045454e516d836a01a48b64813913a204a8b9c23122e3084c152481f8ffe207a8b7c0ff024145b61b481470f731ff442f87b8a2134424056516b809245a61459167842608aa877c337015a43bc0a35165876a0cca3cfc03901ae05bc031879f022d458e899839ca2c30394176515f874a0cba8aec30b0781456e067807b00c645663bf8788a2af03ec0964259866e09628aac5050ac214ca8a9c561179d45460e4914f858a0e3a89fc0c5227d45360358258a2571b74895514b8202069a8a4c2e10739451e1b38394a28b230c3f7c8b50fdd450e06b81ad03c604b48a0c7a70f951f8644287e0a27f02cc17a513181ca44c289ec713066544ee07482f4a27320e43ff878e882b016426283cd082944de02681208f1b1f8c42f878ca26b03a416182f4a21f01bc0728293221d44ce4518804a2630a4c17847038e0644be39388a1116a22ca3ecc8910fb11c1636e85030e0944b627e8596a2571b9c38151299186214645a8850a24f10f427b512585ce0e52451c8a511451e663cc80aca247213443588c8907b22d441e512183ea0f023a3c6ef0aca1d1a86ec61f2051433607190dc917f230445f90cc8f3f1e7c457877ca23f03ec88b47d58992032a340c7970faa02b4340823a8fbf096c3c9c0ad0f261f7a3eec8ad0fb9447610485e904751f4e44e87d2a2371f2c3bfc89d0efd446609e81e2a22f02b487b81328fdb23043f6511581d616cc1004787915e1e1a889c7790e8d444680b886ea21f012404a510d915e1f7a885c1f5078544263c888ad0f091dce40f80ad0ee61e6a883c7950159441605684090f2a440e44e8818a2030f2c28c840ca1ff03ec87a50fd80ea43ee26180caa1f343dc05650f5a1ea02b23d3c89d0f4d43de3d3889d0f2943d63cb906d02594376037818f21b91e8e45687a2a1bf02b486f877aa1e722143db50f1836604b23d9c8af0f6520564568814a1df1ecc3c9c8af0f251dbe0a487b30ede43b63c980aca1d70ea41c750e98f8e0792873d0df0f8d059e0388166a1cb02cc17647a98f5222143ea50e38f4622b43bd50e18f921f5e457879e8ee31dc43eb42358fae02b43b88798845b08b400d823482d701c4083816aa1bf22b43c850dd808e0252447c6a90eeb1dd444750dba0321c0286cc059079a106286bc01d006208aa86ac7450ef322fc3bc88b191621c9a869c07102d5426e063838e8437086c10e86da8eef0d742ae909a8e0b144442187050eee22a2868c1db0b2d433e04484aa82ef05140bb50cd8dce42aa865c2d50729432637085010a21431e0e8838f218b03242c550ad8e4e166485688b2a1871bdc371876506621c62860c597217f21a43bb8809072d42f610b8032a17707842cb50b98b2e42de370850110ce20fc28850b583c20e5a859c2e7207142c62c990af907a42b645a8864a1571c7c3a350a98dba1c12853c4df0b2542963df883f914a20fa851c6f30ea94286026822ea13f215c43587f0907720ec427c8c1109d427628d883b108f2304423509b83e202240d150338d9240ca84cc35d0e79425e165826ca12b19c4849c55508ce1282848c71f0e861a9c847c8bf11822222846c59309fb228c452886689e713cc05b84fca1171d7438b50898dc214042875087803200bc1fa508584260a24136508389a24152840c375069941fe396873b0ab207f40fd81c3077941f6081811aa0770f5481d507b86ae0d4283cc0b3016e16123fac8ad0fe941de3b0907586b61cf2839c0b7018e07ea838c059082941be40d906d910a1ea2835c4170be317c42fd86daa0d302f40618032a0cf199436f85dd20cb1c9c43988a5116d085e10a82170db5418e02c84cb082941863798582a0bf016438a86f50839417626a80caa0b7041428650598ab2129a82bc4c720ab07142c250538dea1c6a828c02f024521664568858a09f03fc08e42038ab212aa0fec203016607f238ec51f0e39413637186f30e31412e2d49049898e13ea823c0e905e541160749043876a0bd2820c4e3102a22b4418503f8de61be431d503d858e1a4a81dc075099611b22d3c5a70b3e1cf22c3c075079e40ea2c1c587018e160a81dc483098611b281cc727072a22cc45a8802a06f19d436590358aba0d7c39e503386ba40c62ae873ca05f14c4816c727109e2304458502b843209b2814c6dd0e061764813c8a110e322d4438502584f2408e39387e9112222e2810c6d90da2071c0e48328a03f041408781a0a03b13a427880caa0371b74373871f0c2a186430d86770e061d1480cc89f202f230445f50158dba1bac3825013821e0592808c66905ca1aba807c7210ac21414298500d8cce11f2380c6dd0e012e7e26d84df173d) (ReplayFast.packedGroup 6 0x12a22dfc543202516e62df872d0b714aa616282f0a49b01ec92681e4a54f04040df817d02c54a9606a804308f201fa951c16302ce043c2a452a185e2032427b529f808e048294ec1c10752080294dc1c304014a6607682f0a3eb173c8fa52978a5a161294ac4c70b154a4e30086070db546168c281f8a5230c2418a83d987b20f5c36d50ef80d60adc877479380d60adc19b8792a51f16cc279528d858a0e94940528b87a60fd2944c3bb07661cf2943c4c5082d485614c9214a50b0b1407483a905d94a0e0e08136a50303b417a527f8872105a93ec17103c549ee2598820a4f316a41005277809a48148505275875e1cf2939c037085e11e40319271a2b201f2937c6710cbd49b63458752a4bf0e3c1ac925ea4d70b1c1765269858e0bc28eac05523a9499e1d49265858a44ea931c2b9220d097619b82b70f621f74930800d04b947ae2d991eaa4c30cdc0da8146a4bf0bec1a8525d874a0b1417a437386e6032a92dc2c503a2473a82ec1d120b9496634992578b8e197a92ac3c7080d494e33982a6a4a301441fa51fb839a01548fd524f826e00bc838524d8f0e1f22925c3d307f148f626a923ca493134420e505d85a64172923c4d1083549163d08788a487446c0f25241879a48fe2689070a47b1d44913523b805a048291cc47900f948de6be85e51b1148d62629070a46717dc20e52318f5208ea917c29d05361cf2916c3cd20e148ae3898526a453146409950e9904243a2913c2d30d2548960b68122a4470f3420e5221804608aa90fc5df0839487619a8146a437085c119521989a60f3420b5217878e102290ac49b0131484e33982a08547202c393429f85461ce414f52118cca21aa907c2d30e960e3a906c3cd08720fe2905c83109c54826338873ca40f00b411946c5909a1b12902c02d024543c63d190f0a407039c24b8098a4030f341fc51df8ce60a928e8c66523971c9c8dfc80b072d0f4e1e983d10db546ee024829d093e02628d7c1b7104141363ae904c8ef31de43a151a7916e46864348592a33b03ac27a5193905e22da8adc0ff026d447e21f841aa2271cf414e822ca20304f4878432d808e45ba192c3250da60cb23b7c06d0edd41fe00e9050a0d7019c8e5505f8e3e444a340c2bd0d01403602c906a918312dc8df425980d6096245ec0db235d22ee03691ba91730aec88f48b5897244023cfc0f50f3d22ce033915a915f1b8c82f48ad8aba41fa452c1ad23bd227602c91d0912306b48ce488789624682442c067234d1c76371871c8a6b1c8429a45318e4214c22edc6df0bb5051e034814680ff019c03f425b80d6096a0a4c06902910536034814c80f7019c03d445980da11620a5c0690295115e036845688b701b422d407d80ce01f2440c4dd2019145637085148a271b8428945118dc2144212ec06b04b91176036845c8e871c7c3a143398e460ce229bc7210a6d14ce3908532867f1c8c19f433d8e460cf219dc72306751c1e36e87068a1f1b8428747458e3e1d123a4c71f0e91177636f85dc8baf1b7c2eb45d98dbe176243fc8a510fd212e452884a8f5f22943d74873914a21ca435c8b5116520ae45a882a8fcb22d43f247a1913a1e82410c8ad23251dae456876a901b22b4410480b901a202a3f9c80d0fe51fae40687ea8fb720343ed47c5901a1f12434c86b10d1215e4358856909b21ac426484390d6210a417c86b105d1f0e43587c290f72244440482d912220b243ac89110e91db6460876c90c3230443d47ff8ffe218241cc7ff1071217e42f888690bb221442e47cd910a1f32009c8af0025204645788108e4f22f439348b791761c9a459c8b30e4d226e45c8726912f22dc39346c591361b123b6c8970d89004e3b680128ed71dac00951ff866e06d415b8368a1e303ec87851f7835647da8aac72122a91d1e38f8746a12f01cc84b508b8dc6422a841c5a52105414e3719052a0fb013483e508580e64212825c0eb209511b603a846c813b01bc04e409980de0262121c057048509b6039826ca05701cc81547158dc61c5220bc059082d025e0378096812b01bc04a409b80de026a09bc055026d1c5e37187168e371b8c38d47198dc61c62809c07120250596038816482c701c40b1416980e205a220cc0590831106e02c841aa0c70f5483151fd8ebe1cf28fdc2d30fa947e63e581e2a3ef01a407a816f028d47d62e680328fd322443f4419f8d92197a0cec19f0e7606728f9c6750941455e0da9156a0af16a482b51958b6607f23dbc0690f6d15a62b58569232947c60c78047024947be0e285a503f547b62d281fc883b016420e47b7829a1edc12e51eb8e2614a28f4c5a523cf07142c547e1a0e6162a3dbc7e10f6d479607584f68ffb217c3fe48278ffe209a8f1c7850f6322b43d851e180ce034c13b804100f5477e07981390259477615391db81ca0bd28ecc02f07f5475e03881cb239d47560e080caa3a708441184797816602dc2c647938f260972056c7970159474607684c50195473e07691cd898e032a8e5d10900fd47260658027026d471e16382f4a38b0e4c0f151c380d6445a8e0c8150ef546fe0368773234546f644a880d10160e728a0d14103d146ee1e5845ca37303b487b51b7902e208e4578822a1ef01cc16080ca903303a40fd4795815a43dc0974791815a1e443ca88ad113a1dec40c91b580c6)) (q (ReplayFast.packedGroup 6 0x4c12a36cfc9018602c427d546b80ae01541bd8324a7b31cd49ec51b58f02206c21491b4a8d3195432b860ea57b06bc95e42238daa1b64111546785f651961ab834ca8a3071c09b51e381aa06dc0b9852f2472478ca2854638aae069aa30d069082d517e2698416a8bb171c330545b8bfe4eb2a2ccee904923b7aa2bc6870b8e183aa2ac48d28a70f3c236545181ea05cc0a4544f8df61d52a26c2b301a6441aa25c54321a5512604a809920630d6481854478a5e0532a22c1b301f604caa21c1bb0f3151061ee86daa87f02c405783cf009e00caa1ec545207550ee15a823aa873013c1fd5437837204caa1ad1330e0d50ce41f8804a86307dc27785bca85f0d7c0d192b50202434aa16d2ed282d50ae0a1833aa68b0d549a254299372286c08a8ae8a84f23c4a12c115123524b6114892ca39301548e4542380ae090c01480caa843228443885d6a83f0d5439e541d8df21d4aa0dc6e90e0141d63b39074a8331bdc31f8714a82f156c2de53e38df60dec9f151218e721cac890541583864d8aa09c6650c5a0f9c98a541188ce12a2a07c82f10ed464e8c98880a81b0d7c33a80930549476600c91d884ff19b411482e104fd0276025809ca4af01d40399256a8170ef4a04c2d50d51501e7a984251ea91f6e43c87db04a92236439888ca80b1bd4a01c7650e2d4fde03a806f0056005c9fb5401822a43229ffc3630ea94ff613b8d4ca7f7136c35353f98aba01d403793f9088e111425153f9817a02bc03a806f0056005c27d93f787f2128a9fad3650b2d4fce27585c0a7db01d4037802b002e19c49f653f180de009c00b8071024206929f7c55d094d36be6e08daf02e233ba9f4c55327d14fb625484a709d60fe29f5c06f00e64f4414f53e786ba01bc03893e6a7d301d403885770a9936b60398dad27d205c40b98dbca7d336b4037807319d605bc69253e78ab607d40d1491f8a06144247ac8f511a6045448f53e580de009c00b8071024206729f1c7610ead4f862f786daa7bf226c3ba86a6a7bb0d6c9edc06f002e01cc01493d984620a9a447c88f11354f5e44d88750bad36b6037807300e2344c73a81751b594f5615293d3817602bc17a53d1802e00a411853cf91361dd435549618cce19944b053cd8e4621aa9e5c667116d4f262b18532a2b300dc031915911094f1e0ba816f1a394f1605d80af05e14f0e3ba889aa783140c97ed2fd112d4efe98d850ea77b1b7438088a1277721c443586bd0bb134be0b98d2ea7730b2410c8242a76f462c9dad0e302594ece16193aca763087c11086daa75f21444328596a75b084412153aba63e0d7c04b53a98b164e9e05984f8a36f46dc22e53a581da13e293fc3cd24fd4e8e07483b505d94e8603684b910414e7e1298f5ea73b0aec0de9106a73703941428098a73307249cbc34702c54e563768744a72703a49c8c1c301954e3e074938d838a032a9c5c5b30a454e26269841aa70f0b041785385898a13da9c0c2c127014e0e7c282c11f3d4e06140937f842609b29bec665267522fe45f889ea6f7140c299537980a2492a9bbc47308e233ca9bac2e520714dce35493718eea229a958d2b1080d44a68948532a6df1984338846c9cab04ec72a536d81d6038c67c536b806e11cc03e53698a5e115a9b3c1b301f6051a9b2c869116d4d8e03982cb01954d8681d935f8ce2196a9aec58719ed4d6e07980fb19c54d6608690d2a6af0f34025849f07f54d560288230a6a7014401953518ebe1d4a9a7c5c90dfa1b6a9a6c2ad040e09c412d534b897e1784204532389964c8a87cc1ad21f204c29a4c29905ef039404c42ef85ee02d41775347877e064c39e534586de0bec1a553438aba024c0d353418c6a18bc588533f8cf218a4354533da02e1d0a99dc5c50bb14ce6430886ea66f17143b653358aca4cce3a38597266321a446441258eca1cf208fc1250032047a997c66511614cb61b3932b8e4e1fcc19e532984ce344a993c4d50d254c9607384f8a6470f5420b43fd8ce61cf21f9c3f3003a0ff2990c89b0eea1aba98fc0e701314c761e783f4a637210c45b53198ac6165a98bc71f10d54c5641e88710bae1b04287531387d21202988c501107a143a987c3e121294c361b3833ca617099c83d5301a6021442984c1f5077d4c1e1b1834ca5d31554974530590ca164a981c6990e8514d62b18534a603210c45490a8a5ff01a403692d70a06214c97ec83f0a214bee361833ea5f31b9c85452f785960e3a97ac1e10b3511fe26e866708fd4bce288850f02260f840d384ab03aa135c2cd52f18da21522977c3570e7944ce8998396a5db07cc0f680caa5d70b9413e52e988ce1522973c363072d4b96133865aa5c7215c29b52e18e4e1ad485452df84ce0d2a42ac82d10a94b7689790a8a5b701a403392d983be05e296bc5030a6d4b5603780e301954b4e00c822a8eef15743bb835d019601bc0d152d18e721cec25052cf8aaa153a966c3cd086e41c2965c04b012d4b260268230a58f1e1c40b52c581b6033c06c8d62a39b071407591cca0df146445a906f02654b0e01f80d1257e4b0645287a30f094afe0ba807aa57b0ac41c98368a577171c32c47fb85620e4c3fd52b981a611d4021807ea56f034c23a804320d54ad62ad81a6a56700f421284092563470403152af9b1617a46be52ad838e041c0b152ab8cea) (q (ReplayFast.packedGroup 6 0x19cc171890284f7198c339867104f6240c49789190fce08a4317887329fe177213dc66300ce01ac13d54ff87d2247213dc673120624bc114827aa9fb0dd43aa54fb86f6513aa7cc623045219b499d54f7805a006411847918f22000400592b0a9eb19942eb54f38dae18529b7d36f0cb553c636c832aa1c7438c031543b81ce026a697c2092875347e3af87568c67347c6978e808c4f18b4313863317a9509e21494ae841b509c10654ef8c6e18d45ca4b978c3a18b43158b96a9db2e543128b92a9d72234354544b821e512aa74c28122cd436e37390db0e85124e1e4847108ad0a362fb945e845f0144117864505120a3438694b90e7a124c27954e7821e151c86954e5899a15142c454e38ce217342328658a9c328041148a1a864701d402a83230636086c36d83dd0065537e13382a0a9bb1b3c36486d50436536e1618242a9b30a14a6bc04b012953561e384b108f2010c952906b0f1204ac8818406a9a707ec83a81f8a9a319ac2eb54218dd21714a108700a99f15740d354cd8f0a532e4068458a99305fc04b54c78dfe149aa62c5030a1d40663a190192151530e93a8332a6cb4d942cd54c18b424a5aa5fc54502c952f627d94b98b5652e2842c341210952ee0d680dd0f2952e62d8873c9a3f05d40b78d1ea96f0e742cd94b590d22022a59c6d10db20cbaa58c1bb0a3204baa57d4af085e10c47fa54af9fbe10cc7f1429185224882a56cfe1085e3fcaa55c1950e7932ae2188caaa953199439354a78aaa129a910c0152441528e0ba94a2a94b01ac1048012a947034403e54a18f421ed28f1c04523c5165601f80d10b29527e13b807ea93b0184468549b90461162a4ad48324eb0edc93a548d8cf217aaa42c35902c951fe0ef859aa8f33f842188ff8a8d710942158feea84f10a42158ffea48b0ebc940508b8de61c5273dc6850ea939ce0ac82fb06991db637d9478841b3fcc2198ff884170834105876c9ce3206c881906d220e001c0974d9990461f4230bc5c50bad184e30b86cf0c2534a60d68e729a33396c09e8eea91d710947d8459582ea1652474c8e91cf605cc69448e982ea05bc68c48e58dce1d0a46fc4670cb1237633a80930955235e1e584568e1302fc05882012939165603e924502310096468948d0b2a1c4c01280bf0162008400a8201024252722cac7090b2a04ec09e80bf004a02c41008021002a0484a3f4709817e009405885950402015c02a87091c6e0934713470980ae01540108015027e04846d3824d1b3116562ca94270e1122b6379908a8e1300942ca84d700b2236c22688e311be0f84280850f108221d4384470b86b25212384c05909ae11341f088d7018202c402b88e905ea18bc17386651e9e091c2ee4025866200943b287090e2e1bd438588eb291e015ca4a8f5c8e130094a46859509ae030c05f805711ca1c2422284dd11ba22b47ae90950b0922b606180bf002a008c123946b0b1608c479b4709a84e236a012c021002a048402a948d28061c4c384805706561b5c192946b0eca1b8c05f80b10a4618e4494949d03f639c40108015024252741d481d50186030434980b1004a526c331873d115a155c2368658a93b01546cf549b923624f4370871f27e93eb6214842f1f595266963807ca92f19949fa54958bca3f52a01c6f70662500aa48c4291f79523686188d128db02fc05882011c81509e26f88e4a5670b9c1ce4ecd878e4aca2cac8d1284e02fc05882010b2a390600a802304623b6c12380551c8204f47664edb80ae0154724813d1db51c2e06180bf0e15509e19885951f9e030c05f94270eba162aa13c0c3017e1c64385c6f30b15165606180bf0b2a162c3854d9fa84e04f409f8d9ea84f3704725c13b1c5538d611d87a902653696010801502411c2e05f80b11b4a1c2c6e6c33104011c2e3858da50e26015c02a8e351b9a392a6d2cda528d9401609e8ef49ce302fc058820106ba07ea71ac13d284d373602a824d1ce1369605f85950186162c802948d0b2a02fc061858b0e1602c402a8021002a373419882011c6a04fc0908da49b9b165405f80c30b161c2c05f80b10042005409d813d066208040908dcca00b1c4c2238fc88e17165406180c1017e1c2ca4885df292a111c349858b11de19e480254958e16165405f80c30b161c4ca3654939f7a17a47eb54918e161c4c2ca80c3017e02c4475863909f6162c7e4533da67a218aa47c0591f791c2e2ca870b291b030405f805700aa0c9437b832b28060bec1c7548ba34242aa46ac6790e851c2e2ca88ef0e1623528d0d1a1119152261ca94879016232a46ac8d50662235a46ac05700aa521c1b18367065e0bec46a548780b2015c17383951002405c85587490dda19dc30b88eaa6870d7c9a154858aae05640d05473827a04fc6d04595a8e61c4c2ca5483818202c417a547b849a094c769542780ae3b741268f0a8b2b1d7437986e3066202fc058820128f251ec487891300420054090947f123623443708723018602fca1389290b2a21b49fa880b0cc60e5c8a4836312021d5c1af85852903155c39e547f80ae373c1268dbaa8f751ec494547d9bde09346ee547b92260784468547980ae01541c282fb065d51de1268f10a8e71bcc8458523088e51aca3954758492091c790547380ae3d6406080b105ea09247c85471802a008c118546fa826) (ReplayFast.packedGroup 6 0x59b60758201018e13e29e7d3cf207259ae33b8363214559a609c8596a5bb1b7496e566783c256deadb8726accb0b8c354566385ca223a9e7c2e5279d59864278532acbf159446a489390d2224ab2ec3632b0d2a0e1728a82acb7012c0d2565987c64efab2bc30b069558deb1b854eacab0b943545653805a00c4286565185c60b9c536564f816e162a3a4c86b11861d22b26c3e32111592e453887b0bd959262af8756a11b4234854502da05a4deab23c1a1034a038c04c53c98a064f2213cc2e304f159163748b16ac8714049df48dba93a236a00fc071003e58bab20c301069558fe09b8324ac7b137426f8ac0ac7745542b09304ac731334267940eac6f13342c55635ac6a2c142b08afaac6b15942b18af0ac670d64b10834d2c63070c0d0512f8dba44bab17c34d069e01cc180562d80e201cc1a7562b89aa4152b14c0af017208049f2430186020c0c01956278402068ab12d1ad0781588e1ba83beac4306840d280e304014b8645592e0ac3f12a4b0ec0e709f5586e1728394ac330b343aa56178e561d52b0ac34b2c27194c36d50e1823243840f256118ec20dd43ab560f8ac24c1480748e58aca4684472560d83e20f02b05c67921215826a448744abb30dbc17d95d8ac0f4dcc895560589a641c2b01c1430a6d56462829590ac031bbc3a255ff82b257f617d8385069957ee17d8385069557e639095caabef21ac401839cabeb19dc35455f38aca4342a98c75d2b3d503e3ae940eaa0f0d54a9887612a0d57c60238094abdf215caf6c66b116d2ece2b18bb2abd71bf4af4c5cb0db5579e2b58563177157961248f588e071b7438155e38dae0d2a896d12d2151578602783f6a5b301e496c55df85f60e041a5530782864c1aaeec6e305f6576e37b86daabb304dc19755d7a11a44aaaeac2fb06a556c616a95b0aba719b443550cf8aba433a41dc3e910755746370886aab9f19ac1f493beab9b0f9c28755cb8a064efaae4c3e92629571e2b58bb6ab8b038c04a55c3822a26faae0c6c70d92183aadfccf50a3233f2a83c3752a0d568ead18876ab7b15943a1486190c2227a86ec5c50dd24372865c363219556ee17d95b98dfa0caaadbc80b229156d62a386daab6703140fc53bf8dc24efaad8c1d5073956be0ef81d9136d503e37987528bb71204a0785daa8830f6ca2055ad86aa0bec1b7834cab5713fc28855a98092025aad3c1df2395506e30f941aab4b1f1440581df06ae41ec1a5814306c64b641cc807705aa0a92ad1c8430a2956863359420ab3f0e1437d8756a173159485c559d8aca4fd28dfd1bf1195541ea838756ab370bec1c1834aab331b9c3768bd4ab2f41942ec5595898613eaac9c6f50c3156462b58530ab1f1c7c9b24bb38aca2ecaac6c35b0249562e0ef958989be166aac3c75d2a51561636e8936ab070b2cac0c1c9071d55fea5a839ca60b214498255638cca558aabec02f003a0482abdd2f30e0d55e627680caaaef1b8c3b1873ca2c7458c8544c5186663142ab8c3852ae14bce2ae88a1115220f443492f2aaeb03ac0d155738ec21d4aab8c6fb0eb555be4218876aadb1be430c556b865255a60e3810702c9559e07584faaa630dd4a9855658c561aa2ab1c62b225d55864508706aabf171430e866527ad235637688d4aabb4df4354955b848a17b2aacc6f50c1d555e6ff869d1bed55567c88ee50b223e5241dc50325ae20ec2875553909e218aaa8c01d0461553e363873caa9b06fc1e053018a024c02a98c7612a610496371812485470a8c1cc554b818a080227ec4fd0e0d22fe45f90a8a66715941b381df266555261f39088aa8f1864308863920e15516275851f0b6d4cde3789336a6031bac980554380a212aaaa0c4ed18270fc42554c0da86643225fecc0d17fa1d04609553f8dba1b8457653958cf24e52a9ec1bf0195436e2f290daaa771c7c43588a1225554e6a4e8916aa6f0b9c990553585820bd2a99c8a10e0126460f08990aa5f111ca9755318caa1d62a97c43b0c2554b621e952b8c3218f2a94c6f30ead549e0808122aa4b06fc0ff5523842608c2a90d1450e894b7638f86e725b944be8978706aa3f159486d54df8dd64b72a17c55b285d523602883faa49b034492650ef836a43ba3c9c1b50f25508630f9420a7b31cc49ec547b8dda52328dac0db23695166a3d9458a89b019ca2653a9898e4ea2837c1bb20dd464615b91909183036c460542789ae509aa4fc67329bd4a76074929ca8f30104a4f4e4b827e392aa35d46b28f14fde2ac93f6a88f06dca2354118aaa504291cc0d524714e4e1629392a57f00fc95f527381aa49ca12cc2b704b122ee25b88baa23b0ae488e479f827e1e7a459c0371165545e2ab9516a9d30144a744493895e124aa72c1cb29c954760e594bea9b30394a6c54a3807e528a46ec55d11b9546e1639044a7db15649f65451820e51429bec61d26f94eae07393aaa42b039c90a4885819e2212840c35521011c763b1871ca9f71d84a7d544b8396512aa6ec5f329b942161659084a1171d7484545bf839616fa851c75d214540ae164902aaa331b0429b551782b21532a8ac4d52a270b340655511848e0924793550f89a24b32a86c4dd0b25542e38f872112fd5426391889aaa0f1b4c1a5550585aa0f02a81c8a30e0154060fa9416a9ff408c13e47e783aa0b541e1427b84f6)))) (q (q (ReplayFast.packedGroup 6 0x2fc0588dccadc324a402a8565004a39b470c813b11d9464e33391929dbb521cb9048bf9dba009445f8936a2c742a4455900590164aca45fc8bf1dbb24a437d97891241255e07985070a3924ce8028e62917f255c05f89330dfe015c01088bf06c65b824abc933016202fc10089290dca030c02b86fb12ae162c47781e11dba09248b156878aae5a1abc5c1592a0f0d641a6548f88aa19627cec6dd27993d8e0a291549e03541c2a44e678a02146a499c6fb1252248406180bf00b2015c02a858b127a15944998e671ec62344a47813d1e020ed41248f9c926724a4490893d0aca5e2c37f89331252248449e856500ae030c05f858b0a4a3da2499d0db0dfa24ca86dc5e921b55e2e49489371242009437997898aca24f288dc0d703c6446c0315787884a3fb2bc2c8ef0aca238a19cc7ef0671419683294d0a6e34dc4380578380ae0154bc0c6d70d9e0caabbfc5191121557637e97490dae0cba96fc35725bd21fe2e2866511862314463887110fe1dd4aae577da5ca099caf152e58ce64b92bbdc3e109ae1132bbcc60b2e2555162ac9544a36b12c48da5191836a4642bbbc1392eed588e3b09622a557024c95553f38ab24fcaa80c7672a01527e1ab949ea8f3034ca3c54118ce2504295fc0d1257d54a63ae9528adcb155cb72549781fe4a0a117c443045d4d1e36f94968ff70d749a344a5835e1fea251c4a50e6e128abbbc1ad1ef14ac6217803d00c5224609e91b5085241b4448800f00064ac2ae9c6df2ba54eee36f93baaeeb0bac17480caaec31d7c2a99760a517013c9455773809e421c08e577186c64492a94c6f30ea60b4ca94576fa10e5c02bb6c6f90d221d52bb5c505028a14cabb4c57d0b795b8e07587d487330b941cc50a58c4a5b8a0bbc503022a14448528176aecf0ef4bb2c2c7271d5d8e1bf837d019544863af837d0eaa0b1c89057618aee16f2b11c3552c455d7e0ef85969bf337e409d8e60aebb012c027819caeb7196c8158618ac4f01c40379626aeb301bc03a84a8aeaf01c403a854eaeab1b443698110a4bf0224253401f86b201c403980b90176497c00f575386ce2a62ba8c7b30ef95d3e30486daae9b0d740fa92b4ae9707441c757498dfa1852ba3d2f7038607240d15745816a552aba1c1bf21a55d060d381a3020244dab9fc03302aa58bab9ec565234d0c5618a86daae77072c0ce57398e462aaab9bc1c32e2e0802b9ac07100e60d429fec72f034d3dc61b3961a9e3b3dc49fe8f1cac4f02bc05c9626aa7701d4a9d57338b1253940e8834cae630d9c19d572fa52a1532b72c1572dc95cb62c5854cae570b04163865aa1cb03148725239808648e2b94c1c921a54b4e01692d2aa770f3c0194e338dba54ea6d1ce331b9604f46d1517f800e20827bcc0f3025d38ce09d813f1c650f6e1ed846c978745fc1954bb5abce2ed42b28bc29eef3ddc2128f78ae4f3e4c1248f5aae4b0b3c12147b981ea49843dc9190ae47134420b572186ce0e5a7d4cfa91f9e1d047e9571f82a6152ab8ec6fd2e2a1b6ab81c03900c551d6b8194751e1d5c6e195971982161b6ab8bc0b501660e3ab8ac2fd2e295ba602b80c12dd1480e0259202ae07093cb81571585fe00cab89c2d104855c467c48fdd066e3b0a80cc6e720315bc6b789620ae1f3d6c1238f34ae1b055c2a7514586ce42ac8a2833cae1707341c757099f2e09247af570781264fbab82c6d9064d54861b39521067927be1b3833893cf279c4f7856b13d127c64f889ed8ac227b2b81d4751e955c060278120adff1bdcb7b56fd8ab655dab7dc103020a1b6ab7cc0b7018e0802b7bc2ff064d5bd60e1838eade7094c1268f4aade307140d052ab8aba4aaab77c5570a915bb63898fb0add70d9c9ca56e980aa02fc1c78324adcf021c0d1542fa5da032c043942eadcb142c2a556e38cce1c0ab70c3332c7d5916380912b2c895b7e26f84dd16c10dce133934486e30dc41b956dd8ce6156c83a56db86be021c17582a4adb30b1c3aa56d789a21142b6acf931f8e1a747e956d38b6e17042bd92ecada308a454056cf8dd61c0ab66c5030a022d1ab5ec3e92d795b2e43a85dcacc3598445847438dde448c3a156c9a90e1d12b63c82310655b1637a87630a3e5b0e31c8714a2531bbc2b5850522521d0a9f9c7630a3e4fcab60c6ef21a95afe1ac838902a20d32b5ec3e716cd5aee1f483e716c158661c396190695139e27784e70195537e36e94dead7305641a65123a246147245fc6e7117d5ade37e95d8ad6b0564ad656b3a272138ab58c80d0f095abe2af86770eb55ab636f9562ad57583406556a987fe183ab35c87910e2202c44583952cd61aa2b53c6ef0a0a15ac89490aaad4b20f486456a382721472b50c75d2a525a2c2c2569f811e533ab4ec87326f95a6e0a181a0a40f0134903569989ba4d92b4bc2e70c5e1aa2b4ac80322914cf699e859693cf158c2b289e6a37b46f4357569385ca4dd4b48c86b2beb0d8c44595f5214551be26f946ead1f0b34851568d85ce3ba2b45c75d21461354a94523b803648eab44c4cd0b0955e62729578ad0f0564b19568589ba4c82b41c5610b2d5a061ec841cacff0fa4a62967daade1772b3dc2e30d5959e626d847cacef068494f81a2abff0d64aff56758eea201ab39d3a501da032417956718cee157ca0753cf85ca4f3ab37c6f90ea9) (q (ReplayFast.packedGroup 6 0x36f46cd813d11990bb6c2580af01760bb4128825300ea01bc032801700e600a4038822b309e3c847938e831e4a34d478d824306220c2c25b83cb0856033c2ef8e3b1e4610240d982b70ee5613e05d80af002e00a4176822b1e19613692c865cb097186ca014f0d849a094c1288f0cb093141429958478e46077cafb4db180e601c417d907a91d323a46d854f38da653cac22c06f00e633ac673827119d9610e2c585530a9d61060b881e4b07f02f405c858ab07b01cc0389838b07701cc0388357069d60e61aa834eb06f18bc4c357e58df2171cbf2583585ea0a7aaf4c6f92bd160ce0178509259e5e542a4583186ae0a1416283510392032ab55c35f2d5560be1ab982f04c65902c17c03302c258bac16c45f0aea1522c15c26706ae527c15380e5012d5b261b396c92e4155963329564b04b60946675829899e489ac11d82315d9609e2af92e8a04f409c9be582588523302c11c3e915bd608606d8eccb03f151482a581d81b60364645581ba3621842c0cc4cd09aa1962c0bcb0704522972c0ac2930459604e3718644b02308a452b56abaeea5aaa8e0d1c11c55603e0fa85bab01b2054407580b891a0feac04c4972595601e33298058b8a4f5ac01c0e90551600606d92b0afff03940d349f18e661b2c05e97570b09279e4f389f113e95ff637e832eaff719ccbfcc5c70cb55fde9f1976529f55d9e1ba968b2b0e428c1aa87612ecd58561a485bf2c295d9ebb39622afeb171c342865aafe71c8c81c57f1864e0cac0e6971b026d5fbe1ba83bca7ff0e5433b93feaddb5bb47f45533a62a54cabf6c6db062e1862bf5c26320f55fa633b93deafcf19dc35357e58d0a183abf1c68529f55f863908896aecb1354bb257df8d0a503aa8bc4672a2d5f7626a84cd25753d3e37c86850c213c5e78b8249048e3cb278bcf17049e3d3a0f3c59103cd5f6e06c82ad01590c0e1ac835106060482becc7370e72068abebc0310052008c00d83592c814b2610892c8a4b7503c92d90a2a247140437787470aca448abeac175007e034403d866f2945438607981ad21c15f4e2a9855b02c95f46024931eaf9f18f4bdc8fa4a13b4224280909cab6b56d41a857c58ce6099c1a7834b0dae0434a8e865eaf7b1b844d84e77af8a39dcbde57cd890e011c98f57cb820204142a557c98c3a19e43769090af8f01cc16696e2af8b05d4bde57058da25c12be1c1af01be1e6abe0c4c508355efe3b097630ead371e1f294d09b6336c467a4dab9b5633a26dbccfb1b6e05c46e54db19b8e05c46d84dab9b5605c46dd57bd9a4e05bc68a4e7782e639dabdcc6352f715eee1148b10a6e34dc435757b98c5e18a45ea57b78076018a730c13d1cc15ed6121831304355ece01b807a825f03ec09757b181f60522bd7c35d03455eb69d8826caf5713342a29452af5307241a392a2af4f14b42669452af4b06b409e911aaf474ec484b57a18dfe1912873c2b121cd388e0d78e22af3f10d420a579d879612dc204579b806e018abccc6690cca29f2bcbc0b3018e13dabcac1cb02c5522603580691a2545060d69489228204b2a44c13919dd29261af86732df928ae524899903c228aa5aac9b7136615944df4a4b8ec61702516d62103820682513c4cb07aa10724e6d39505ce52224e3c9c703c2077c4cb49c7938e076c513499b93362d544e681db1459266e4cd8a4b03b227d24cdc1e103be266abc9c2c7234a40f2bc8c467259d5e3e2a985770a955e360288232af131bdc38b4a7f8cca29fabc2c4130c1d5dee33293bd8dbe4ef435b86b52b2d5d46266846c824b19c4092540b86c6222ca05456f8ade02b2463c87b118d5b862358548a2234e54888937cacbb182c227564980a254ea992c48726494c0e43288c32606164aac2c7630a3e1c52a55c86b27ea200c2af965d072d51b62978e88a58319c481850fb837e01c407590faa46307ec0fc8559251148a60df8162a1d7065ca5550e3838643aa86dc18502c93fde2ff927e9ed300e407a816f01ae3c1e0a4975100c53b5e18383132d0139b62e3841c9c8301cc16480ca9c5712dc1e584069bf303d40d58148844309b411086589b9b041ca8e4d9d875a0e8c39e4929837648a248dd2c12945243e07384c3090e025c00e846c917f04fc09e8d9c8edb13748564025804a2482105c3632c91009605f80b11236157c012820b0402149472088d08417246c2af80bf018616141058761004a22fc494805700aa1db41bd832f0d9a234449b890f202a2284454886921a223c41ae85570e7a198c391958510d5246e10593e3041637344688df9125202fc058820100aa244c0f08e6d1dae38ac48d824907393b5e0f080590042005428c813b0242371a736c05900ae015471385191dad246ea9c805910062014404883d114621a480a89370e26246c844977b0b3537e69f1946c9b9b234410588bf017e02c402a8dcd1f9e39b409e8f0704020ee41d387569b9b0094292497581ae229401c90e2927b171c972420b841624f437f8524927b24844948937127a159401248e3896243d2105c0c3017e162c4948da5041601546fc97851f9d082e6d280c3017e162c494805900ae015449e871f11c61b7437392f9113e405c49085650e8e3fdc7b48e6d1c320aec28b90db01e606e409d812d041648c2471c93d1b4a030c05f858b00aa5b844ba88e31b46) (ReplayFast.packedGroup 6 0xed41d2805f9ce23392005ccf50a3234042ef81a902621eb440f98af081a017c005800f21ea0afcc544791816603141298cef19da0c441858ce10f22410c672511f99ce09441278cff24a633b276bccfb1dae45fc6724ed7827a33846779871018e616476b8cff027a33846778713316a33d406b81a9039a33c415f81c719c601a48839103223e149c20f844530be1022c5ac43f0a4d447e2ef85e9223e33d28bfced719fe45fc6774ed79dae33bac2cd8b519f53b5e1268ce91dae6162c5ac4bf096a12ec67a8cf919ee62ce21d90629daf04f46728cef1dae33eac57c51908153b5e76b917f19fd4d768c88ceaa2ff031c05980c5208a33b434e8cf9088e467a76bc0b3018a1a6c8218cec9ce31e4467f80d719e2031c5ed917f19ce093c6768cef24a634047388cf50bfe3b5a929c0b3018a17e493482f527720d6c9294e7183520afc25f8e710a3233f40e58ce326b601a487a4e719ce243e40359355801633ac20685df277145fe3c88cff01ae0314108945b275a33d42ef85f91a0212fc766935519e51e4606b8cf1035202fc05c8bdb22fe3404c4b825119ce33bc10893b331660c4c18385df0c0633d436d842b0f2233f40e58ce326b644049db87ad20da33cc40f878126a6018c2858005110e102467c84b726b9625e1298ceca2ff45fcc4b58ad849e339a8bfc0d7315e338c0e58cfd098262b467881a9017e02e45ed825119ce33bc108879127660c4c1838cf50c0a1b6c087935319e6462c9db917f0ef562ce062860b27591e4606b81a9016603142158519097a1e4415882b719da33acc58c28105e162bec5698b119ea12fcc5758b181f662b4c5784b5097633e467b83d50352031c9db8cf3086a41c2c57c0fb00d206a487a58ad85720afc1598ceb19e233b4c56825119cd62b61c19380a6df15049b758ab8c164c6ac54d85519e1629615882bf3149629e15682b9314b33b468080ed099246c2c51c4cd19f90c7621480db0962514467180693142177c2fc84091a02440c18e8cf1057e06d488358a1a76661cc673589f81d24752c4ec4af07921162c4dc65519d56266003812cb12f1a6c67658958192031439f874119fa61fc2c55893858633b416898609c6b06e40049107222e1f4c006823a8013001c0048e34a88b08ec3d49444b1230e4c41087c70f321ff418892bd23fe338419a8ce3027a43d472280f130f5623e0d6988eb11b6234670571982125c62c47cce1035e623618e8cf0b1171a6467f588981da33e4c43824719d202d4c458cf53112090ac45c0e919ca04f40d6806b01da33e4066842911221464bdb8cfd0ef61dfc4109877057233c491e8d00b11300c405b841cb10f12bc2588cf7144e33d2c42c43b19f5610e0e887510caa610c2c65883903641b4098588185020bbac3fc5a119f561f619a987b82da058ac3cc1af05622082c3bc06b056e441a8dcc2af056a33b48dc8ceab0eb13243a885a10b1561ce1238cef30e30c44674535387a64d4ac37d85919dd61b60838136a31346240f4586ba8a2338ac34c69d19d9619e1d28ceeb0cb44ecc31c3b519dd618634e8d00b0bf0f1c679585d8d3a33e2c2dc6a519d961661888ce0b0af0c446775855861633bac29c69b19fd61469dc8cea86830d041af9096b09f0a4c9015183a88a460c9b353e18bea4f82c25c439051944661af8087034d3b8621284291fd139de2c88ee09b5f39dc6d74e4581ae44626eccdd9049e37b2683c3571c89340e681827504e2341a681cd0304e638eac22c4ab00a6157408f4a01933a280408a8a56ae3f155cb8f580b8aba1282705d80b1c1611d467c580b88f211c467b534b878e4d2abc6c4d32ef2182c018841cae5b03cc87a54af80d652bab84c525193d4566067915898a31b8c62856f3808e048aae1c04b079e602a5b4c74116d151f6371833317f14c6e269841ca5874b0c2f185e519854b0e63d85e118d948069dc93b3054d45be0259200a0f7003c2034e579c9a3ce41238f5e9c9b09341288f0e9c8b41ec0e4834a9bcb5bccb844d3f9bca516469f8e450492395a722ce4d1a8d34fe12682531c8a4b0c69f5035ab8628827f9c2511e37093476245898b125cb40654de5a8fa4c6c1248de49caf35949618e569c9b4b0c7264f17821a058a786cf0d1e2d39b6335886a9b6f0784abf8596885b10b47f9498d87f200c4bc6498b803600c41fc4987809e45ba4c1c3672fe50bb631a82ec92fb13742cd46338c6636da4b6c55b23f9259637390d4919b157c9f142ed85da23344c3861d13161a1478d42eda06a233417680bd0172162c05e802b1cda260c4c6984512fa158c4c3896d017a02bc03a802b002e01cc93784f912ca0fec26e83e91fd5611603a807300e25cb42a887370daa197ab96c0bd017201d4038972c919b0bb405e802b119a1072c1bc72d0e5e589aa57c2b721e94c6e12682531bb9233630d940311993c9686486e12635241628695dc919b23347928904919b40d405c80af040201bc0388017004e04840ce826f017602bc179826f0172009c00b8029024604dc47a8233308a2334a2ec27504e6375281ac2ed017a00acc1b90712d8a1072793c3552e693c9633992569e4719d481a4f1b80ea01cca2e4e838da61b5c3074df18cd24dd26d6c13b1be1366e30d842b295d0bb605d80af306e612c1768d3585ea4faa466c0731b5a))) (q (ReplayFast.packedGroup 6 0x32c2648cf88c1b181430686da88b733e4076989681574ddc680944719ea116c05580f1004e002c5ed82ff3086177c2fc86850d0e438c67f810b0a1633842c68cfd125241bc3d68cf7103e1954c578ceb084e584c67c584388b60aacba7c02d04854dde15f937719e1511e22d98a908b600bc15f98ab1a014ddec2a845aa28341bc67050e38c065d3a22dcce9056a33ac15d8cf122820d1c87182bd1a02002c22d8cfd0ea2610c285858c88b733a415a8ceb057a340432a8cf7057633c48a0834719c60cd48718021237233e405580f10a5e511c3dd882708ba116c1e593772eff33d49668cfaa28333a41578ced0016009c15590e3057633c4010939319ca032c8dc8cf9056a33ac15e8d010156028c017802d17b6425c17592f705fe1d443a7868519fa042c98d8ce12efe33d2871c02119d246e467c82b519d60abc67682bb19e20af468080a3055603c40058bdb09aa33f4c38988721c60e3c17f8ce507220e9432985912e360c848a08ce0b10f0af468084cf19ee134c67a83cb09aa33f415a8ceb057633c405580f1066a0d1c671852f288e1eecc39c82708b961c615e868b1a0146e615e8d01001613248dc5613b14e0ad4674474f8e9e584ac35c7530d9e1962c2fc1bd061a33c2c2cc50b2e395f0e018931b08325f0c6805851837606f4c4657c3b1165f0621f8cfaa94b10f491a54458c7a5ee467f536f857a14642f49444a53312d425f84bb19f233d467b807511394a3616380cb05ea13549f1526599da0b441298cff0bf24eb4c56400f8372036c09e928d25321dec3bf88150f4604b4003800f24ca3404bc68cf50962221cc3b85df30a14a6606d8bdb256233cc1e98063083e10a42198cf519fe17fc20c528d8372036c0008005000600ec0968ce70f5a1e9c9d9881f0bbe221c67a860b1a02499625a82bf220d494e67881b919c206d4c354323801604da18ec075099a494c680926519ca33d4679841f09ae002c5ed844d063a177c2f48ce927660b0c8d894dd19ce014c9dc824319d600b4018988926de0c8c670431d878e12c406d8ecd081204f440f8cef19c20c74a288ce9061a338c15e8cf100d25f0a932c4d7001603a422585a530c60802929ccf519e6135c163844d24a6619467252538962036c5ed92530bbe3b3409e8ce100aa45e400c802f021617bcb8e5253807a0f1c25880db0caa48f46758cf100d606bc15b910721da1dfc958813d19c262848bc8ce901e2529218ac2ff02160c528c3c5f7144d1f5616387d49daf3b5c0de81b119e23394c3392649daf10a406d84bf057201ac056879b20da207c76b91870bd233a4c508ce10a3241ec494518780d60ae425f8ed701b61e643b8879b103e10a4c578ce1314244746744ed781b61e6c40f84290016177cc578ce1026e1fe6c3994f719cd096e15c825a8f27177c3c98ce905860bd431e833119dd1e4e2ef84b101b6002c2f48d0109aa0b1c81e923d0e7e33c43fc90f7019633ac03882090f26338a3fcc2bb00aa33840dc8cef2a36520c6728391027a0dac3fc91870f4e626405648b98d363402098c7711a5d002e0058ce924a633ec0988cf5001633a421f824d19fd04c60988cf9001633a40d480c7018a12c445c8ce1039a071c0e781c119e2338c67e8ce5057601a42c880df220e02b44109103230e20c421484e3251a33ec76b8d012532177c2f2869319fe1cfc2228cf31c164d7632a935ca533102412683c719fe11146794ed7826233e4214800b19d222e467081c119ca037c25881c719c601a40d481cd19e20aec883877f22063b5c2f48063000a1022946c00b19d2494e67d824d19de49169158cfea2af108492a48b9826233e4258800b19d206a445c8ce501be455c28c8cfd03a2072c6788ce326b60aec034813d21e9455e0988cf911723394738c0df0962224245cc13119f212c40058ce9037e07140e18ce319fa33c406d851911711a0625e868119e904c60058ce9026233c4677928d20851a0626084b91a024a6467b41319ce233fc0058ce90352031c05980c5057604c467081c7039e07046718cfd19ca01a406b8681248a33b492997c10f8e455abe0c1a92742208467b84c1097a340467a843d25330f54146525387224a02922c00b22ff0924674515783d2163c27d911f888e33ea340c00b19d239c467f8bdb1dae33ec6808cef0d02410e1248cec8d03111cbcb80c7016613ec062924524d219d4a5c41319ce233fc06380b3026233ec09e8447233e3392098c00b19d206a406380b3018a2f6c34091570262338c0e5824919fa091c676851919de339c94c924519f633d414a843b29791a060058ce9057606a406380c50f5641b43fe8771048e09246738ced19de4a64940904505020e446728ceb06d6035c03582091a5e1cfc34085df207a3402738c00b0f23093467445fd88765f0202fc5ff0485002ec3780c500163b5c09e80611a02339488f81bf038a08449d6935b19fa5de42ef8cf51252146425e87ad103e102a005c1a9018a002c9d693b919ce447c675824f30e6340403582b919da3384677904306164a047388cf919ca621c06d81bf26b643d2005c79119fe177c2fc85ff0bfa340467a84bf001633840e08ce501ae3b3467980bf01722f6c11f9873063604d49a98ce680171e4467f85f91a0217fc67a84bf001633f40e881c500bd410e677824f19da) (q (ReplayFast.packedGroup 6 0x33ec00880db01b20c7467c8ced0192168416382c10b0a340467585e91a5e36643d440118ff2338467d812b19d2002467e814719c600840138011035a06e46728cf10b4a08e41248ced271e0ea4b7c42398b4a02d406491e920aa0df40ab95248023403467a87f919c202ac07880111a02053487690f5063e100c0958ce901e208e402d8012863f1fe467080ab01e243d488387d3220604ac674900d08b633d2008c31f025633a40048cfd028e338c8068cf5015600842f487d1220e440c3e98249047633b400891d7081210a467c47d1a01a33d40958ce90bd219dc0048cfd028e338c0108027001601ac036893519d633dc266854501961e5c32b956c863f0c7c676836b825645fa18fc12b19d2403467a80ab058e0b046808ceb0bd201ac11ac2351a5d04ae0048cfd02560b24675806b01560b0c67680d90ff233841678cf103721e6c41387a90f321ff4064800b063e33941c981b90b1a1cfc1b547a9828e338c8068cf50a5a151445d8cf6863f04ac1648ceb00d602ac1618ced01b21fe467082cf19e206e43cd88270192002467e814719c6403467a8cfb0b4a238c82a8cf70a5a22ea095c12b063e403467a87f919c203c4214974f0bbe102c40d906d286e62a2095c31f001233f40a38ce3201a33d43fc8ce1015600b467d87a9025604f467285a511c633dc3e888c08f531fe4670831f001233f418e80ab01e21ea487a81b9315124a626a875123d1238e266981e8f53403467a8429001233f40a38ce3005e002c036800119ee018c266854508da1e0c2c2846f1072163c271431f801233f418e814719c61fe467080ab01e20084013800b19f247342638ce5035a04f467d85a10b0a151467b806d21e90c7601080270016033406d80cb098e33e2004c00919d21ea416787f919c206ec8068cf50a32051c671810f021a02ac0788bdb063a445c035806d19d633dc32b831f0db50c76016831c8f530024674802d0f52036467682c3063b0c743e8c5df04851ea667887a9201a33d407887f919c206ec28c814719c604340559117029a340419486fb0e8225da3d4d00d19ea03c43fc8ce112521eb440f87a7001233a40dd851901561ea488b987726a91ea60a38ce3021e2f6c06c8ced05865ed42ef831c80130924676900d19ea1f4468085e90f521fe467081bb0a3202ac078831d0012445a3d4d00d19ea1fe467080f1058233ac3d4892890bf38d46788cef074a44ea3e8c24919da1fe467081bb201a33d428c80ab01e20b1c9bb9117029b01ac0368ceb0caa33da0a3c14719d2410c0a68d010ff233840d98069201a33d405580f10042009c00582c726ee1f4406580e901da339467c813d11c51f460a68d010ff233840d98069201a33d405584ad099e1354264879b19ee33f467c881f079614642148406829b053467680d920dd053642f80c9201a33d40a38ce90ff233840d980f100160b041628ceb19e2082419b936f223a41bc67e8cfb0fa2036c3d98cf9298205328f6d1a319ed41be8068cf5097e1fe467081b3015601a43cd881f0f321dc40a38ce90bd203c422d90f490bf403467a84bf028e33a42f487f919c206cc03480ab01e20c743cc879b21ea1dc440f845b847600440308408863b403467a87f919c203c401080270016033406d80cb19f2131c2618cfd20de33da0a3c02d028e0c7406c94db19d90c7618e845b05920b3c1618ceb19e24984676445b828e5d3a1b4c4c70b42161218ed00d19ea0084013800b097e12f42588d0119fa33e416891cf24c9051ec2a87f902865d540a380db01b233e467682c325020bfc19483b501ae33920a3c5df19e2116c67f85f9201a33d468084bf0ff2050cbaa8ce1036601a405580f10042009c00587990f36445c3fe881f0a3233f467d935d028e33b48e78cf905fe0ca438991a30a4e33dc222831c828f1fe467085df19e2116c67f85f91a02403467a84bf036602ac03487990ffa03c488b935d19f6146467e885f005a49846758147066a09b433997dd0d06002c39f869d0b16168467c4147a01a33d43fc8ce100d206cc07880ab222e33ec28c8cfd0f321ff487687b3094a0da40a38ce5072205b48f65261a01a33d43fc8ce100d206cc07880ab222e33ec28c8cfd0f321ff487687b324c20cdc8ff816d094a0e448f68ce4a6bb0b24c498ceb19f262548c8445b99e2050c8068cf50ff20084013800b0c36610c168935d095a12c422d80caa6bb1fe480681430c36610c16893770c06177c67081b300d233d405580f1005e0064010802700162f6c3cc879b015a1ff440f906d125233f426a80cb08b6109c20483cb19ee4d7439f98590b19610ebaa8e830c1e1b540885613898a33e245cc60b1171491609e8ce4a01b00bc80684c509a633e46808cfb248a106421f988aa48b40342628cf919f6134c680841319de1a64922500d805e41c4c388ce9201a33b467d843f2c254036016800b201a0b0cc215871849a487ebe08cfea01b1fe467080ab005e403416182c5058233a46788ceb037201ac90f910701b633e4c4290708f531ea4697500d8ff2338405580f1005e0084013800b17b6032c44e80cd01d233e4672813d035a04b487a906d00d200043c08ce300c60434087841f0866403467f5843a53234043058242a43f1f4c90f8d2eac27094c67f5447876a445467d53778042009c00580cd01b6) (ReplayFast.packedGroup 6 0x33fa007c0c305a2340402f985301860b2467582cf19e2003c6728cef23d633ea11ac46f08b1030e0618cf908b6094c02f40c380be0b54061985b19fd030e02f80c3041317e4c3040c380be0b54005986904861a04a11405f99da0a4467f80c3063e33e41048ce9058617fc02f4209863e33e467680c300b2002c1048235096a12bc6808cf7058e01d4065423584b60df467582b500d60c7c67c80db19da0c6c11a425b99de33b492e925284130df46758209056a33bc18f8cf901b633b406180c9095a13442698cfd1a02096cc2f81bb19c1096e03587990fc6096a1bec2471b310c7e3c98cec857b13dc18f84fb029b19d483a40c38522116c0618cf50636002c67c814d19ee0df4675807321ee46c4674885f00aa338430488c105760af2304c1ad037218221beccf5063633e40a68cf7234620743b8837d1a5e33a21bec257029a030c1488cff001653741be8660829b33d467c84b101b6030c0058075236233a43d4885f19d60bd48e382c51a0233c4929814c90bf002ca4190f68f53030c0058075236233a467a831b0f523404c4d84b101b633bc1d28cf124a661dc3e98d2e8f5312c406d824719ce33bc1da83a519ca33c40d788bb19d60536c3b87d32239030e67a80c910be0bd48d584ad06360a443d48ce930c6339406b80c319f2053468084d5099e2da467e8cf7220601b49ce82bdb0ce33c20a6c2bd048e339c6778281074a33ac9298ed711822242061d86319ca035c25680c9018602f4004800b239e130c8dc8cfd19ee06c40369107220622d40a64b6988b6133c8f68cf88f5346ac39d8737052233fc90085f916d21ea467c4b69819261943e8c7d119c9217e06482f10192217c17a8287052a33ac673824719d233bc82283a519ca003c678485f81920bd45ed927519dd1e4e148845a8f23532c3bd46099c6a33c218dc29119fe18248e38d01063633a42f48cf50bbe1e42304c31b19d2177c1488cff0c1249a468085e919ea1e4631f8291243d18261488cff0c121e44be08cf48f230a4418d8ce908b633e41378cff09621e4c3c88ceb0502091c673479199fa036c03582b50412619c67881bd0fbd182614885df0c7e33fa18dc5df052233fc161831b19f24a0431f9445088e430a18dc5df052233fc9dc8ceb0016182468082c328460c6c67a8ed70f2633f2304c2c324d20bd41ad867324010a4614885df0c110c6e161805f2c250a4614880570f210a46176800900162f6c18d824d04a218246748ce719de46c4161821106260c2c256830705224d4c679843116d233d4766885f208a33925b4ccf319e2340426884cb098a104c67e875b0946382c5b44ff78436090a18dc2ed00160b1c065831b0c1309341288ce92766339a18dc00b05da02ac67c84cf19ee134c67a91a3103e1e0c26a8cfd0866036c163824d19d2182418d985700c63384677904524890c6e0048bdb000600f401d8cf319ce08449a9831b228138d61d48ce49b3333b467388bb858262c244ec2b3220d096e178826f04b52246c518cf68ff322ec0b147f58962108490b46819a02133c67b84d519fa01b406d84ad042208646738ceb055a61443cc87e32699017e34084d31a02622cbe1805e8d031fe400594228257002c268812b05861fe4a11412b89a233b420e80312e266182007ccef0d0233b416182b700d6217cc4780d700ae002c188800f19c233e409590f9295e4d6c03891d7113a56fa095c0ed0586002c2569299236204ac6804681856e01ac42f988f01ae015c004800b04a6093c6778cff19ce0c44c48821119c212b43fa8d9900c61a046798051112136662568057001200d401e8cf3112354ec7fb8cf7096e33d23fac3930ef622443fa88bb866a4af2340c41f084a1a0467a8cfd0bfe491a448c00900161dec3c087f50f9a47fc722987b19c5217e09e986e8ff303a467280ed0fab33e43e8ccef001f0c441858313060e33840078cf08f5303b42e380c909860bc495d82870cc1116e67f8cef19f6111c915437d85a217e4a11436b879a612a191c67505e10c7e27b855909f50c7600483228523035c67280d919da036c67c800b288e33ba11cc6730551053609b8ce0828f06c49d040ab81da1f52008c011015633b402c8cf5096e33dc02b8ce919de030405884ad17b6091c67382f105220a54a4a85a7090a13e2008c12b0016004416391ce825700240148017005601d41768cf719fe12dc67a85f7087a5182055c05722fd0046676824924ca33a2004cbdb201a33d40a38ce3021a043c00484bf097a12dc2588d0119fa33dc67c86510db61d34c3f94e48013051c67187f919c202ac0788021004e002c0048cfd002208e418f8d01029a1354065812b19f24db48eb8ce519da04f4a5d412b863e34040958ce9001233f40108027063a3394bb29042863b08e40048cfd063a00448068cf50ff22244670431f801233f411c831d0022051c671900d19ea1fe4670802106d633b48eb8cf9063e2244672431f8472002467e836b19da00443fc8ce1025633a418e80ab201a33d42f4885e847300440958ce9201a33d43fc8ce101560c7c11c8d010bd238d467882c520850c7e008812b19d2403467a87f919c203c405080d919da0b1c16081331a0233ac3d585e9026108e600887f919c202ac07882d3059a33c467581b9238500460958ce9001233f48068cf50016))))) (q (q (q (ReplayFast.packedGroup 6 0x47e2a02c69d1df1488e229922308a1423e31c94049e0b3c143898ef08fc307143f04ed78cce3b5a356c8d50cf2423c356547b86625d9aa3bc331172d518633c887f11a94f0637093c0a8b70dec18d54478dde0d9c8a39487215551162ac91fca83f0514b305373a6e61c02a04c503123e14cc089969aa7fb5d041544cf38dc233ca9dac55b301d4ebe33a92eea74f19a444b53a18992116a9ced56f0bad4c0608a93008bd7171431085eaa72315dca0742798cd209e23adc581272215342a481c90da21d6a9c6d38d27231cdc396986aa71b1534ab892a2a6ef15fc34595729e2b0b8c78a536f8d0a4aec330936d8ce640aa5b7c6df0dc22dba9b4c66f10d5231e2e288d5118e51ea9aec65f0cb24d6e1668692832306441d881fc8fbf01ac3ef519d8b66467271cc04f07f1340e71c8d031a094d560748200a6970ca419582cf1fed4cf676a813d1c8d4c267a483371ea14bf62e28d64a57b1b8497e52b182de4fd290bd2170ead4a661ba92172c2149ee3b083552fdd49963ea86d52f2149863b88610a4bb0d9c3a35253888e13ca922d84508d948c60d681e49ed304fc7b4522b81d248c290fc6f90af61a3c3a952178ec20efc1de97650ea905a60b1816903961522727c04f2afa0fe271cc0771a0638e413b8e4ea40b035401b9499234547fe03b82731e3947b61ec9070a3d7006c90251c3816a56ca8dccacb23572b041f48ac2a2ff2874575811513754506071809aa23f012c925511d8ece507a88bc4c308d9440625c9368a1f3031c9d350f58346011c0d050db809a01240d2506f912e1af42eb50438ce65632816c10102c940a608081bf02c9403602380969eeb158c99e4f6f8b2e554c2984f1f8ac64ebc2994627976a2f4a11dc62704753c6e2bc971e91bf19c446f414d8d8e0532769c03104da0b34a714ec78b9e1f52762cec5049e091c7694ec59d8e09247624773a69612fc3b94f19868e512a78ac62f0cd219e4a7594f89de719cc1338357054d3b5e26e86a69cc3199c7194e459c8a3dbc1238f469c8b09341288f189c6b38d41288f1b1c8a1644a3b4e45849a3c5271ace351da23d142c88f409c6b38d41238edf0b223db271ac2471ecd382e57f8a5b29f22c026ccd5ad268a0dbc08393b9065d35961f494d09a5f1af48144d018dd62bc267fc1d9239533f61af81a099f719d414f82a90e7619542534cf98cce596267bd485069533d635a912e99e7045497e4cf195ca045450b4cef952613745404ced80ea13349c642c98592359469d82711ab533ae275820299d3397c09d8df699cf072cb444ce58396434a671c2fb26b1338636886d906512f6eb89865a972f1d9c1ae930896d31bdc471d451065122e633a84f6916b3984779489d8ce65fec15086772811224628083e90a1d217e0e8858a8ff319cc133865e8fab119c93747d38e5a1cac25084a90fa3039c04a47ab8e421ea6370902c8f2719d4b8347718dae1b3c1934681a8a25752304c4b3037a208222dc2d327210df608f8d9e863f040486d431d81ba227218dc35d07810c4e25980d508e614bc0a487bb21e6209c3c58457000a01f2164c2c91eea09d479642c984ee09cc78f42b58e5a4ff2148c0df24f508ee5cb94ec82571a4c267865e81870044001400b80de0d64005401181ca0a149c3400f890e026a006c5191c25002e047973e80131184003c6712575000e001800719d20abc15d82b5048e33b46788ceb19ce33bc1d29880800f001c6728003001e02bc005985519e20ac4c5287d519d9001e00780e919da000c1588cf1055e615467440038006002467a800f016e001c674800d096a12bc6808cf707aa09349198cfe801b003c67c80ed2085001e007800719ce0b240048cf5096612d467e8d010c1604aa003c00f016a002467a945b19fe08441218007117233b2004c4b1097e12f467c8d01002233f2003c00f016a002c076929919f23404258860b19e9000e0018ce930aa001a001c31d19c2003c0668249048e33b467380ed01d233e4672813d035a0034410877b0012000c87a400d863a338400780e919ca06b409e82908013003c06680b72562018c67984292efd001e678800f016200240068ce9047601ac0368ceb19ee08640038cf32c92339c06182c999f203b416440c3801201ac675821900da33dc00780b12c92339c06182c9849e33b2104c5a511c5001e11d800700020c7467081b9001e03341048ced01da03a467c8ce5085e04f49da8062841308ec0348ce300d633ac003831d19c206e40078009001608249b68ce5027a0e4c09691430f5605b43fe87f88413094c67f8209277108ee18e8ce10372003c06680b51042441c3e391030f4e0b24061823b19da33cc129824f19fe339ca2d93ad19ea177c3fa42c9863a33840dc800f019a00240058cf926da03b46728ced22020e4c2528ce330fa391211dc00f016202bc0048bdb018633b46778307062662b410893528187003c07487d0801b0c746708cf10372003c06680b70186091c126824919ce33fc67680ed19f20a44410910721ea1dec3e98003001a4ac4031823b19e610a42ef927f19e90a4600780ed19f20c7467080cd00d6001c675812d29d241b467987812561030e18e8ce1001e04f467280e92085017e2d09048801f017c8bf805f01860b44680800f30b9096e88187f4801f017c0078253223e) (q (ReplayFast.packedGroup 6 0xb8c480513d8a3e430a7f9d56f29e93b6e17395648e131c24a4e913d28e23b6a72ace551bd93b6e76d824929063fca76dc8d10182015c76d8f132276093c7a64ff380ae3cac1238f4c9b6f15946db4edf9fe63b441238edea93b015c06080b105ea51c47864e7386b239ca899c52d08d9434637b9584a0cb171cba4493786be024c33a82a8873752d41cd40a18142018a490c75f2cdd245e33590d0922719ac2e290648e131c2446848db83620792384c709122624dc02a8015004204846cf81d500ae2484192901506c644ca384c05700aa52b4bc195dd2dd24134c5e88db293a1c2448b4f3b9e763cc2384c05500ae52b4bc195dd2dd241346d2851f0e1162f628f8024b177015ca3a58b99e623c3c79dc5e91e75592e2e2964ab16f0f8426b9094aadb171c342956cb16b171430e85d6adcf07c4b73565b809e596ac58c2fb2615557e36f955eaf0f4ab408381c72bb10d2636d83492f594a661aa83752c5a4a62a13d4272f0e3fd2c57c6590cbe0b34bd658ad9e421c4c79553fb8cce4feac55c473110962a6c54817302e23722c54c00302de34b2c44c72f034154f6038953cac6b58d4c448afca9df18bca774d3784e234da216c42308593fe67f78ff908423ffac06c479008610841e387f5301a0fb2c41c1bb0a32620cb3f43538a8a0d4a68dc06700da346a87fc06921fd629e36d92698a8213341ed435399c60d4c8694a4d8b2249a2520ca4d148e15ac5204b5b8f4a20441f64b4996922d6c2b58b50a27312bc23984e3227201fac52c06b00ce01b46a95191878e441625f91048fef06d48c883370fee1ecc0a54b418a0a2d02c4bd8970b095db63af976cb1471b6cc50c50b0a1200caa02d4051dc9626e7e9869d1f25626633a8cea894b01b425258978b1a1d7c3aa4fa38d4a1a647d158958d363e427eccf970d3a3f62c49d2810192568ac48c66709ba1aac33b940f311f157ca86588d8e465a44bf958078b8207142db53a18ebe347c2dd93a10b6d39e639098069c5b12749654e278ff2133c9724e1f809208c2694cd29035606cc7134d299a52387a711c6730b9e099432d4e1d9c3a06cc0d681b91cf1387670e81ab036a38b270ece231c3933de1ab826723bd0d4e67b8352a58f455c96392a4aa2b01cca8a51af80d246ba934c4af01be051c9054f1783920d1478b42bd81da49a426482bd238d622e05980c709f56226586856b15e5571eae38bce96ff158c2b08b7eb10f0dd41aa834ab10b45e4197580b84522992320c64130155176a2e8002a003400434d8f9eb103154c2ba854cb0ff1d54bb28756b0f761ec0ce587d833a069c2ab9728b0f7518c0b551d380a2474ac3ac06b055a441aad1c0ed09f5354603580671aa135961f495a31ac946fe8df9394b0e31b4c36b8610a9af129ca6b84a08cdf61c45d1866f152961c6336866b150161be1af8a1eb0d3199c45858678c4217146e358658df615dc68f50ab8abe1bbc855586388ce001ac30c68d0cb5617e1c5976cb0bb47b430c417783b605dac2dc7210e462a82c2cc6df0cca4f32c2bc1cb02cd427e84f8534b0ab137435758538d0a4aeac04c0d530116146267846cb09707548e5584584820cbac21c06f053d6106169838eb067090c9dc82c3053d40d681a8aeeb05b1a2495d581fa6762c52c07cce1059e52b2906c0512419602e11d8fd099e333c44da5175a2ea26a2c04c473095e41aabf7c0e303f15f6e4de8a1f022a2bb235dc3670e3e22c482f87ed0d765cc272dce651c7a174c72d57c983be5c82be2cdcf04a636fa71bcdcf027638dabe1c6e115615f0636b934aaf673a341248e86af375c4c197577f960e286c0ef8ab8aeab19944ee574f8cae1b6a15dc2bb056e3d22b9fc6d70da6184418b8754ae6705a42a7571b8a0a15ac28d5707976a2f2aa6dc1ab29b559563349654a6df171c9b755c98cd657229d0c0eb2741231e30e88c69b330bfc6cc4f6983563da2b4dc1d130e959fe25e98aeab7b1bbcade446388c660cab2cc3572f8958361ae960cac271994be455eb80d65f6a93cc1c524f14e7e124939e91af12dc46b55d588e262729dac767276905362ac814ca2af12c48ab526b81da49aaadfc1c1222956ce2a9982ca36701bc8d94f4f8b8e3d3aab8c0cf2f3527c605c89f0a64b130c9924df982de37e2720c0571c81007e015801ea8631564a1855458ec6551290fc75f243d40a60be9028a913019ca44416b838e05aaaa3c0e7301154b6a968644845f084c11754d588425352aa0c4cd2e6554ce1ac973eaa4b0bfcb8d52e18dba4b822edc66b0bb5544e37a9546894b037425247b9836a1ee2a78c66b2cfd007e00b801ea9db0bf4af554318ece50c2a75c0852a8153a65ba8b890aca2e0220ad063082a129aa6ec6590cbe134ca8954c981c65322673c54519cd42f602690bca9b70344c20412f836604baa68c2732f650eae0e4936287430e841d5873ca95b1b44a784ee19dc252b28fccfad1f71187e2e2861f23f143461f4953289fb13f486854cb89ae1154c0550a58dd24292a5bc1df296d53062e288910c3a55bc6b2548b8aca522aa5dc2e71b6d52be17395f6a93319e49ef52178ec2485aa4ac43f0519521630f866d0e054e762b1948aa3f34e74844512d8a021bac854912d1142227c454883d108e21a486490890a3a255c2c98045035a04e408b80df0f42) (ReplayFast.packedGroup 6 0x8ec3a5823b0cce0c5c5ca461f8da20f6c934926c862f0be433384ff17260fa412d93be85f30be439b861f1636171cc29903b062d2c6e5608ac315960fa43338b1b170a62d443b884321122dd258dcacb146f0fa433395f8945f0dec90b461f85f21ccc39687370c3e1be42e3868530a61d5481d97ec8c3f096c11d874b04760be43338b950cce18ec11d83f304b62e4c1f48eaf146e0fa430f814514ee28ba51bd55f170928be51b855b09e62e3426e8fec85f30be481d8a2f2c7211b41ee8b1b062f1b8c37986db0d0a564c18b90a29643096c6f84a2f85f240ec5178b6716c618ac3328b610dd22c845b24a2f85f240ec5178b218c8a5f92517c25b16d608ec333825b16e2199c5c983e92bf10be617c8a2f16352c7e31f88ac963b1a2ca074a2f8b8e1a14330461f87d22c8458f861f16391d2e5b38b6316ca1ba41a0c6650e050be61a08f010e961b8c3ae86f32146561c9d8868d0c96194c2af826d0e7a1b6c1af82f91582096c5b5866716de2b2c5178ac30a060fa453b825b283e2c7a53bc25b2abd28be12d8a31145e28dcc348501266d1d2e1a08f0104b61d2c66d8b6714ee2d8c5b286e92909336e1a08cdb1e031be4342961730a52dc65b98b711b2f1ba4381474b8e962b02664cb6716c62d943328cc896d72e0c5b58b852d76557a5cacb7319922dc25c9c66704762e545c98cc98dd22d82617c4712fd12d8612d870286830d0437186f32f4619ccc298b1b95822b2c56183e904b6557c566434186820b2c1b1825716de096c58d8f0104da087c6648c2f16c13326af4873130a530be165826d0b9e087c11d863b185e19643988d96985f1d443a78c2f199214bc66e4f0196de0d8c58d874b8ce6614c3a54b6197062dac5c283e92abd1d2e333874a9637096c5b08b1b16c60514332932a9b57039c27b434185960d0439886731b2f1becbd64a359fe23f9c2978eae8e972b3c5618acd23722b2c30f8ac486830b2c1f9834104da088410f87510d0a1d3c3718a34868309943a586e30eba1cf41a08a0e8e970fcc3a586c90cb21d443428a35847618ec6648c2f19ba32cc2978b832d762daa3a5c265146a1d2c95d8ac119b7096c56790a5159928d612d873d068261bc51a8a310cca537a66bc2672bc61fe2665c0152dc649ac61a4cbdae564582658cb81068e5e425c0c67108ce1f5432e85c7247923c697495170daa329a12dc71f04b62b42441c80b25c1096e12d8d9721461a1433b888311e232c4b2c8dab0aee2e045568ac91596283c5298acd03be18747804cb19b5657fc4784ca78aaa119c3ea97a90a99220e12d953111e11a0e5b996bd1729096e88585211b561c7c66b85df0df2171c34288df19b60fcc2798cb1199612d46cb8755194e1cac15f92bb0d06418c441825b1979335e11d863b19ad47d600a98a12dc200ca8dac5530aee1b5436785490ca24152885cdab0ebe15dcacf88f0a17f1b6c85bc01523e9423600a857727d24e8482a50818d0a24f282ac57726a140fe2aa9208a05f42dcbaf501b870a428a780d1492cea595273dc5a5281d36ae3908ac69b2f0e144784b81802a23c435a87250e421d841aa8375307a365c5c085770afa15ec7808b870df61d5433b86850d1a2e14065862526e607dca824b818e4236ac7808b871702365c2af88f10d6a39ec36986cf0e9a42046738659211a19c4b6f4e7b8e4236ac7808b871b2e23c41ba83550ec21ad439287550cee1a1426a8b850c4a4dcc16a9055078136ae6cb88f10afe39ec1988daa9cf700541ba983d253249ecb1186d3271e09a4c434dab91e20dd46d587610a52335c31d903f1cf53c0600a88f106ea60f4a3d4dab91e20dd46d587610df239ea6d5c23b0c36148c8454da58c5218bc5c94d9791e21d84acf4d6fac221b442a98f00925b15dc9f149018d0a5072449c8931dad23c63918a9891df15dc3af85ba91db42fc2cd478dae86069a12cc721205d081e1a381668083010413a820700f61e3412c48d1802a19cc67b82670ff2197436b8d0701551c26074953484575c6409b40c18b8e19cc330902b2b250056060801521861c22060c015317a54e205fc3c707d502c67dd8f5b0bd23f4a02cc76706ba442a02bd50d1dae157c33b957280ab11c429840258b2235ba011d06d23690086339865a802b009405f805500460054384802111e207d409094ac80ab156c47840238e12008c02c805700aa51c433990750d9a1b1c3648da5065e0d8c1d383a506f63b14786863d016223b480d88ee8163015c02a88bf027a092460c40238e121d9c468802306b60ff42ad94711259008e06080b100ae005401182f1045651d2468c05700aa1b34363832a817f234448092210e1251c400a802102da046c02a9425017e55bc6cb83b5027a36e205fc0150e1200840b6811b0162015c05f8dab012e19d483a824717e536ae00a802102da046c05f86730e120d6c02b805520ea0aa436686c722bd02fe384835b02da02fc05880570042005439b97d30ab2025c15483b5048e36aa910d47102da24b6c5d80570e1201540108015064a0ea408d8d9f11a12406910816d018202c41788055120224b4a418e3b11a204eca4e556f80ae37441248dd4a95b030405882f100ae015400a802311a208aca4188bf1d89527606080b105e2015c0108015004608aca41811b1bbb37741238dd4a907))) (q (ReplayFast.packedGroup 6 0x199c3328b62a6df05446d252a9a5520efa9b1c7610752485a9a9d3531f5f3ebc23984711acd3ebe7d784791ad54d4e6b68fc308ea3ec29a8c2c707811e363c681a4a66f1d5cb158754a657434cbd7530f86b20bec1c296bf2d725a82978c4e713814bb63178f2ca56b1bcc910940e946f119c51b51dda68656c449b461f86be187a8e7d1dd054128b6a288a2ca3731b5436c985c86ff46e45b880cb01ce4ad217cc1c92c61030617c837f01820dd4c1e8331239d4b860ed934685f30be45614d6f9ade1becad693e31b3215f40b252d58a0233ca17cc0c106fe0be496a864529de149c08f8a0f166a386a96ac76125821914a7792ab8a4e33526b7c5771add27062ad89c0a533039404d4015802a5452946c0152a7949b600a98a2a4b70054c505221802a4e8285ec0152179485e00a987ea3af0054a6e51cf802a5d9a1d5c0150755473600a921699db005467651b9802a50b2005c015001543f600a90fca21700549a950fb802a5922055c015015543de00a928c88b7005422d50a5802a60c283bc0152d55417600a982ea03b0054b8e4589802a162280dc0152fed3fc600a97be9fcf005492d4f01802a5f1a757c0152c81369600a977499b70054bb14cc9802a43ea617c0152ec92e5e00a9532972b0054a9d4371802a0dc2273c01509cd2e4e00a9714971b0054a174b8b802a55e2180c01506012e1600a962e97070054a0a4b7d802a43da5bdc015271d2de600a936296eb00549c94b73802a4b525b8c01525d91dde00a877696db00548e64b65802a41725afc01523ad2d7600a91ce819700540654b39802a4072019c01500650dfe561837f15592cde0ef92b286ff0dfc5b78acb04b6199445b8843141e26b408a90c915892cd608a89ac94630d5c5184b3183b20e721bfc3170dc603043ae8b3125822cd43328b6f04b622dc4218ac104b60fa4aaf837f0d0a406a59ac6e301821d749608b6f04b62e2c5b18667116e21ac434888b16d52cc618b80c106b25bf453ec3852bf6192c85149cf87d2273a53dd84b0b7929e685b92e49467199cb4c4a3184ce57ea512c57725d1270600a875f2da50dfe5b2889116f50cee978905481832b0c0608317067627041bf855514ee1bcc5b7825b2f32225c41f9377144a0f848448ac4944b19c423385552c3e42521bfd3e906fd270656589c1158a1994280825b141e33cc4d649c1955a270418b8b6f15320cec3ae86e31e465e640608a251466157c317825b10d621944458a3106c6428c33b96630d5229ec1c985969467561c1b18a3185ce5fca512c75d0dc63c8cbcc825b167229f49e788b709ae210c5bc930f2111274e233854c93830c5c060833b15962dbc31786650de615dc68f836304b628cc4e08b3513a633fc51849c18de615dc68f8363272219dc280825b27be135cbb081d5239627046798a2494671bcc2bb8d1f06c61d74371825b1e4628cc59a8df114f128ce332939104b6140433b93df316e4efa19dcac314660c5c19d855f166e2cc45604b3796de096c5b18b8b1667137433391a6966318bc5268ac886774f8c19d4a33867624b40604881a546153219dcacb0cca0c5c0608b6f04b60cec2bb886b10ca222c4408acb01820cec2bb855f16de096c3328897107e21ac4328ac1112254345bb433b9596199418b8a9901822dbc12d8b7310d62194445833b11032d745998b6b16d90cee5b780c115320c5c5658b7304b61994a07867710d6222c19d8b31166e18bc76b433b81822a6418b8acb16de2dcc5b88b5f0cca096c44d882d11621fb444b883f2b0e0d8c1f493bf0a2a13fc361833b028615442a584550aae472c440816f14652dc612d866516e12dce561958706c6199412d88b10fda2dd49df83e916e62d7a5bac4ff0d8650acbc74b7384b62dc644b883f11222b025b5c2e731212d8633a9076959f0054049934311ba4aac87d81a485f32b2c5b7825b05f2558c5b942f995962dbc17c866516de096c5b38897107e22445be4a778cea56321bfc0150aaa1bcc2bb95292b0e50c41bf97bf09ce58e4c409501254529361f48665262a2194445950d2ce23b5a517c35f01264aac0d284552c0521de2e3975a81830304561417786ba157409240c1958e030418b88771532293453b8a2f135a283c0bb8ac8945f0054456904d0de60d749fc8a2e94ef413445686f30dc629dc08f89ad27c615f42d28d9f0456171c31f4a7786f62e5a526c317066221de56188770c5e2b2a43bc31701822dbc54c8877155a5e64529825b2d2528de338985290ef2b1c3ae8acb08de2dbc43b81450cca140c12d889b1162507c3ba884f0fda157c96b940f2b0e19dc1b193df0d520cf41568aad149a472a43bc6e31e46283a3d4c3631be11d2e43986c10bb1187e33a8093054d0c5e5658acf16de0be612d956281832b04561866701820be418b861f07d21d2c5c298b510ee210c4488b748e9728dc30fc66701820be418b814316de2e0c12d88b10f5257e4427855f25ae503c6d28c2e862f1bcc37197df0b8e512c0e593590db50be63a5823b199208ec3338b950cce2e4c1f4825b14ee572c5c240c185f21b2c36886d50db20c5c3ae861f16c25f7c342985326de03041ec84d12a252d865608ac305f213fc56583e90cce143c4208875316a2b3218bc3170e9719143a54b1bab9255823a5d7e51e9e40ec9b7431784b6) (q (ReplayFast.packedGroup 6 0x628e22185c08ef3173c3bc58a1ab622202c48d72b05e5621ea208032b0ff2e5482c49a58cd219944d255e9a52a57a2acad59509511de685b877900e63fbab83d25b0a9527feb838eea93f727ec33c89fea84f05642ab850908d6153a834d6f923d13fe6295820c9da7173476994269fc302d405b86928ef342dc3298647017641a2216c71f0ef1109e7fc842d1fd2109c7f0440f87aa103c9ae4b9f973e61fc5d758818ce249bcc1d8658b0ff0f8c1f38ba2973f0f941f38b9a93b32e7c4ec587989d661ce3388202b0df199c3328ba2b0bb1d8c38c57558cce5d52b83c4251dd9565e36f9596ac6f588c4e551538bf2196a596c7210e462cb25e4d15317913a9e0dd8ea6a0d317347f790690d25509e232926ea78358dc2a552198e424f02805cef7027a399253fc6690cce29fa5dad00b0c4f2ed431397070ac22efa72ace5516cd396690c820c9b5b36b472c4e55a84e0fe271bc2471ec9369e71b813f027a369a5c7c02f07f12d9e72a842f08623ffa4eccb6709ba2e3a4ebd45106491e6ec39879a934327544ec89d71e2a26827e0d85d0bc617947e0585d9eaa17847b0584b9eaa10a47ac58418256196ac1dc2cd04d960c67f7903d025617348344fef8cb6197403a90b69e273c2409e8e6e9cab3fbc2198fe89c93392412382491e5539267a6824f1e25378e6f182491ca9378e6f1813b1c9160be7878d4104ea3d22a74cf8d084a3e2aa13c3cd041917ee2fd91eca54302d406281faa33341c47704b91a33207ea5bbcb7729d22dfc5c851f9807200dc001500981ae07a26cdcd9b284d3eb607692a091d747e47d688ea9f473e8c8048fa10d3a3ffac15d2472712503ac10c06f00ea128aa48d4911f9159f607584f8aa931594bad505187ce59f4aa44cf3809e414471c474b8cca1b8411493a70e9633cac03c6e1113621d41f385d70d824efa6b2c61d0b8a3592bfbc6fb211921864308700afdb601cbf757e9870a6192be3c6fb20a95efe17d846317255ea60608ad0af331c04837c8a1114621c483753d580e601bc9ea48ef8aa623baa62d4c5145f044c517578380e601bc15356cd944e112a59fd6cd167d55ee1af80932af529b60ed8a6caefb10fc2228f8d30423e2a534c2e314d15dd649b87090c3d5d9e732813b1bf95d963688d1eaec723745ca8792ac5708a452855afac562c3259acb35141d2646ad7899082b7009c0ad562f8aa658ba930c2c324c129f639c8a7cadcf0d6cb73571b8dde5c6abadc6ed28c1534606794d09a5f1ad469741e781be079a9ffc6d327fd081e0e48206ae931994c5a4cd786ae335aba1c3d120b5118e2aa8462a4f303ac93c56038ebe580a68dc0691a35064e0c9811eac2b0d1cb0a541f8e46507a5b4c33116d141be36f906ea14b01bc852487f8c5e21faa6ac0d529a9518631794609a5f1c9469751ff85aa47fa902c47324095b7e06e9878852306c41484313836e0c4ab16c6733055079e0d881e6a0bb60ec82e4eafac5a3aba4c8c991143146e636891b8a7ff1b64b6f978e93b70f9c1f289daa003023c0294b419156202c453877505ca4ffcb2a4b3f96822cfa7d1cfa320015cee0fa855b2e9a0404bd7571d96fa0d2a517c3e1145d5c66395872f05415c56080812085ef0a4c17b55c78a0a15aca0f4bb39766571a5c2c1cf039a1d5a12fc45108a610441fd415b86ae00bc00c8eaf170a097c0ad80caadd35cec2c2562f83de58bab71c3e9167956a6ad482a0adbf15dcb6f56e18f2e16f2b6fcf171a3d0ce619c88c2ada7496c0ae92ce99c75144671832ead7b1bac3748af6ad774c6c9248752ac934ee4b2456b98116129ab55c6fb310a4f8ab50cda503ee0d6c1e0569982160ca2b49c6eb15c559d6024804d034d59c6062822aacdf4eb419750998ab61d9c84c5659a4b61522a9ac72b2a69593e0829700ac93090c16182a0ac8314949115631a51216f2b17c5790b7958ae5518367156d2f6e9dc8bda96531c8c5945623945607640ef89f2ac3f0724c2055a9ab520a925e8c56117a1585e16197b4ac071bec1c6857d0ead57a6ad894d68547154c39e420b8e464fd410582a2abc733847fb55c7ab8e2f02110c2210cb9572e36a8548a8c70d74a3155b18166593aac6d10330ed55e637f8528aae71bf41938329048204d48e45311a622230aab7c5490e661b6aab5c38b0195558ea1c844caac30e041c180caaa7b0f34b02553b8b16072c2a74e5f827a397aa9cc2a11c3e0a9288fc4a1223e129aa9ac7370b8154ce0e880caaa635b94b3b5517a7c61354a7d551585f60dbcab595aca25b1594896508d8aa64232a82c5530b8216ec2bc8b38a4c31bf416282c724c148863af9220a9bb15f459c54ad8aea11a42a4549da8a20cbaa42c23f2e911a4626a90768d1f1a4434780caa6071594864883d2605220e172888307391a562b286dd0d29520e15886088d2b4c0c34a886aa1ab1c7c86a547ba9d62e4a472c0ff06551a5634f869511c951c61bc80caa8630d5cbbe4acf8aba2b3a870c13921c150be2ac85c096ef53a42b1856b16ed50b61af942b812615740d154258ece07d418d541d8cca38ca517c55d145d5056343868901954fe6343945709964aea9e7d569065d4ec636f93d6a74319b4b33539386ea0d5437d93e329f658549a2539183b252ba910d2210ea54e3e26e93dea6ef02dc06381f896c7) (ReplayFast.packedGroup 6 0x2cb4a318b411519537e31897e9154951ae3188a3b1571518e17d90caa7af38cc58948838ebe220a48bc6eb122d220eb0186fb31a21d4ca27857b2ad5201636e8803100a540c43546318c624f5c51d941d15c2518c17d838525be29fc5088aaf15b229540ef8882a8c74f5ca314631a7ae518c17d86311de658b498592df293e28fc00c81c902ca5f4c713857508d2572aa31c66515361c8ca6f8ad4a1974b7c865949ea83b18d4a0e53d7a8d64f5c335863514761ad41f48ab114260e1431a957328c62b9cbf4892115ca1c84c81557385aa0b94a4f8a56a7af18d49eb548b8b8e4072a35c6350cd61ad41f48a9d0e465a4c381546383be13748de53d78cd638ccc1c86b4a71f09149b946318c6229549c796148d6f14b481d46b58dba5e6435b86b527ad4e4e38f8896a65738ccc0593bc8eb715fc234875a93bb199499549dba596112a4eac9dd13ca0f8c4ea49cf93b6273a9c7c66d0cd62952995c66715b547d63af97689cc300647304acf86be2b3a8e6c2ff31ad43fe3b3962e8d2b1bbc34a50a585fe55ca80dc7672c613b5e39096609cf31b7c73c4773815e5a82211c4230ee5398605c96d29adf0e44b114cf586f65aaa671d3932b5932c6391955e965f64248fa48f1996223c2595c1b321fd2c8e377948a947f03948524a3b9cc25f8c73094fb147e0b1ca8b863514760d7437f863d164619cc595901b03d62dcc03982a6965753ec163876106f6545c9f1816d07224f9483b98fb0396073c2928e6f1d863c2407d91429647398451f94fb058e0dec31a8a3b27c61bec1ae82f1278a466c07291cd16462cac995907896570dec37d835d05f656b4b2b8ce2964739841bd863514760d7451f94fb058e0bc407280ed03e24f8c37f855730ca518c0d181570c7a1494abe97012dae51aa51fce6129f61a14730863514760dec3b0960d29f60c6c0f586ff0c7a6384c684a3b9cc253ec51d8d6f147e0dcc33286770dba1a14c6386e916122a9c9c78adc947f39849f1855f29f6545c1bd8d6f0ec2580cc3298f532321b74c2d87030d721bac6808a9f283e285251dce6129f619dc6b78a3f06e628ec67a87010e06229c3918775165e3b5c5914a3ba7c6157cc678667147528fe9f1855f2a2e53ec1bd87612c066194c7a9919165a1b7438186b90dd63404595941f147d64664b098fab1eb36c49a296a10029631e33286dd0e022284c7a86dd11422c6c9e68a9a9adf35bc53f961514aa2c6c52b561584524ef26b7ce611ade53ecb0a98c6a71f1c8c9c758c794fe19dc52f8aa505c6631ab0ad3e329f61bec37f8355268a56b4b0a811f285214946044d6f9cc235bc53f837b30ca248459699029adf39841ba8d6f12431a1449058bd8e465ab2a56d3e70ab652b4c5e59178ff2389c2364e619cc22c4c3188ae116362bbac8ac707115221a44be583987d22bba730c6ff26825074730536f84ce335cc1c9431099e4dba683c67304ce4b9468394153081644e1b186772861644633c8adc9cc318d47308adaad53171cb544f31884a3cc2c87d4291402574c450590d98b6091c63c590b85a60f02c84c07100ea1532c83c35d290164161ac95faacb32e54b2c58eba0f20052a4ec2fb293a0d32b3cd8eb2c9144e606a9138a91f4fecb3c8677291d640eb5e8702b20348f49348658b18f1c8cc63509b8192426abe0c6d52f8163fe9a295ad277255a4192573b83820c92b7bd6f722f20c92995c1f50ab65cec99549658dba2592c7ec23d308163ee3b3837b29f6545cb0196a131a163e61bd86fb2399628e22298a2b1ef110c22285b6b1eb4f3454e58558cce615279acf35049e3e4ac79c46711be15543fc935d09aa031c44058f18e760aa2c77c1cb0195540e35a9502b1db119c46f935d1fc21324a6b58eba77208f48e753cfa79e5192c74d3b5088e5402b2bd3b92cad0a8e3b382a2b1cf2e6c03c8a849e9b09347a65575810e55d2c72d3e12526638ac6bc6fb31ad638e6cd844d0181638605c80af017602f4a118f0cb1bf2e2c2554d35815e02ec69a565d8bf25972a88d5111d1560d6039806f015e02ecc1a58dd89ce41645b9942eb1b70e34ab558d98b42139c1c58d1eb1af0e3409a832ea3334664060546b8c860304a35928716ce0302648c52508a128ee51d84fd13b931d6648824918e9633617398ccb1ab118406558c58cd26312c69c62f1529591e86d9646b1a31a3434580ca975f18bc5d742f780920bdac67c667173963361718a72b197199c3328b3ab1931ba48b158c78dba223a768c2292b2d244e1f489129c873b4409e8e42b18b0b8c9b94893912625f2c53c4eb222d601e3169806b10f1be433985c71202629cc294a918cca2a42b31c6692cc5416627390588fa71cac3e99759310d5a76b4e8896adaf5b5c9114b9f9b360302341cb9f0d054e3637d832922f21d5a714c1c30ead1d66b9490d303961d620b3c1670392072c3ab475b8eb64e3245fc8bf1b7e04ec7144dd3a8ba374a4ebc9d70699281e0f08a06aecb18d489756cd8b8a17b2653d6cd09412a463348a90944b15dc8da8a25194e5d92c61c6f9317563063389444940f076450358bf8cd2199453748ed83c223b25e5c71f0e422f2ac02c6df300953fe03c94feb17b3c6c06558bb8b8e4d7c8158610b12303b4c484d038276340ac5ac71f300d274633486651529273e4e889cf13a9)))) (q (q (ReplayFast.packedGroup 6 0xc1c87158f380da12dc88356c78f12440c3fa85df0c795a76317977eac57605c0f08d6fac562ae25a9d4e103b6605a515ca2b1ade076c5a94bc980de01d42534bbd8c6a4ef25d9cbc917662ef24b2c71f12c959a6332969ca7f7155433898f331d92cb6c918b2d204933e698586d70ff12d6e465925c918b18b41f293fb111a1772452c50119f117ae28086ed0aca56f42f5874311862314464883d109621a4864851b0b2e0114452840316b54eae2b285012b7a1d0c46188c9107a21a4b3490c8a6d31b7c9b445a7b2825b1c249429d80924eacbe8829d0b4d0a06140822ca08311e482087f4a5a3128c96891f303420252c7ec5f72711034e069987497b74ee4c7e8bdab28312bc23888bcb27f0d149ac593d901a124a83dc7a3102a146425e907b29613b6601e80633002035c76c5653aca6085ab23d22f2c8d2f265d98bc8b2770b8c173899eb273070c0e29586aa975be47f0954b0d2564de1ec96bab26b561c851857d31a13e0e13082a6852b0a541774a6985ce29a27c0cf83084a3e028d2c0c92349649e0d39927034964ce9aa80c522752e3e00c8b8eb2635104236592fadf2559a718c2c5214522fe45f82531b4d36d66e4813b1c6123a66da842911d1617606591d5038633826b4c6f730b9359e6b484251acd3a8675284291d4164b626084bf1f7964ae9168fba91cb41fc08d8b9311c93cc692393890ea5397609f8ef49a33346409e84251cb93cbe7988f2eb1531324a0757f18df60decb7b93e2ab331a947e653c18aae4f029fec6d12fe1453e7aa84bd1eb92f6681a867922fd044608890be97ab4bdc8a782a4979b56645ec4bbb979a2f545ec8bbb13a25ffa384c2a70e120aa29e3c35f27f936d6c548e7f31524f1c6da580fae4a5c4c85156cfa7725c941a555d78c6a189a4edc4d313b542c62b190b1123d547e38f96cf2a3e1a5caeb53198aaa29da857d0af26315aaec0796aab24f06fc9aa50918cf21bb42af9090a15f42bc48f5599ab322f32b4cc6e3324d582eb4c86daab3356645d18bbb30de2f5426e85652c1564a6aab88dcb24f1d747915331abe64cc4b2f433986721d12c92c5410b095cce2aa84672e65532e28187212bf2469c12c83e129954f0e33486290cf24f0ac91c66927874f0cb3259218aca647e2c9933111a964761088bdab2372ae40f089b8b23319a450048e385f6238c1a651538b8e40ac8a9573b8eca5cec1df59158486594c7fb59038dc22ba2c7fd48d089960c6b959830ad075ee431e8f2caaa74554aa99682aa2b63fc37e95149e3f140c78f58f98e3e4ec2c7ac22914a5636630f893707c20b0494088dcb1af432485795f2a7634efc36093b0b1ab022c077582786b663e2bc0c4ff304d578e1148a5aab2b565427945f38be65e02a2ec6f70dc6578c1924de78006517413b8de6ae775cecb1f538d8e3e56725b4c2291339276601682fd27191a0e8ad8a2c8a5714ac34183f313b213cc7f44a938dbe199444b8873162a608cba44a0985f60dbc5b495ac934f2a4c4d381db1411631e39587390785630ea8b858527c5610e2c1862709e627642948ffcac7f5bfcb1f5839a8a24f02232c671081e11941ef440187ce1002bf8c6d50db25fc2512c0b50ce22894044846720b1601e1f38ad2ae7b1b7c48953118dde15ac216509d8cca601a594c71f165121ee38f973c8bd74c44ade440188021bc4844909d1082157c43d85eb0ea560b617d92dea9331c7ca4c57ff8de219e4bff55cda0c610542544ff38d7a1afc12d95cd0c5a3fcabffc56508592ed62c18bb4aff74ba446f87d52f2256c40e58014afaf1c7c58c47d188ce4254a08988100361f42308d4150c2117ae33b85ea89cb19c4233909509ca4d7436a979125d2072c94a57afa82a4d7a823c2f3208e5ffabccc675052a18c2bb4c265165d5d5e039806f0549098e13197d6adb7580c37d98d8adaf01c4039806f2fb20a9a221c44309515afebfd865f0d0e0f6ab55c38f19c156ce2ac97572b66032ab0cc07330855846397962087f30fe471c969eaa8715740479542aaaf024c1af855d26865b4c0d14c138aba023c609543fa82a0022819c09306be19c42ae97750c3e24dc9a181a304c20994940810105ea4fbca1f84aa965f155cb728b2e9d4f186421f8610881f10442074691aaae37a21bac55d0cea4f741ae87612a9e2d843668375206640dc04993432f5e040434896ab07811a46b9488df0ea24ba21bac76106ba0dd4b5f96192c221a443aa4e21adae3a9c71056d7836606dc73156d382025c02b5cd70128215aaeaa787570eaa072c1638b5d21a615142534e558a5639529b7d36f19ed5a86222844711b954c60e881c92a615a4e8d6903cacc35054338935f0cb209a4c6a56318aba119c0a9854cac5f03fcb3b555180625542b16d6db06e1588ec689430aad755ac5cb5615845a28ea768c66d1da1572e0a293c89b03351c2f48d80a1970894865557381220fe2ab5c26b1d5d540e2e386710aaa23c4a31846708c660b400387d504ca00cc730941517165ae2a6fc685318551aec2d886aa8c702441f8941099af19dc49e48f188ce1fe466b86d511e14f5e38f92118dbe4842596c67704ae4d7a402c2672b4918c6402863115b5201651d8631100a18d4583977f32292016318946b0c6a199c4028af50dd61c0438187210e464f5c3af86fb29be) (q (ReplayFast.packedGroup 6 0x228441e8851219228bc84448978aca4684ade487393c213744fa47eb8a8a5d423e9c3c908ea4404b58807c8f2f131ca99466f8c3a2c1a320c9b90c3a26ea29ed31f2e2a069a29dc6df320514ae55d89bb03c22c22290c6e92c96506a25ecd031bce374a252c06b24c50efe29685828773148432043a38ece1cec1d185bc86df02ac26a85bc831327442164053974e23545d4400b80a60dcc1168a3b0ce22824005863d06aa4d1413582fb2d9e06241b783b9077e0c9493a822d2cc90efea2895ac8773014c31a8355268a09ac17d800b2d9e6432029c00b06e6282402997b90c7a09e611680c318b5014e1aa934504d60bec00596cf03120dcc1b78a0900a6654436786fb077e1cf488e9275077209e4b5a85830c4e5ee431e822d2f9e3db41228f4484f35ee431e822d094a63b42c186271e1609e47a244a58cde5ee4a9f8bbb2fae225c43980c3303d0efe1b7800b06aa4d1413582fb2d9e014cca886fb0da256b4a28818904d23c9c1b98a090e56192c32786712a9a129425e83bf0a921f84b12858a897b08b431e97b92a9a12f42a48575019607dc4d080c31c8512f6116863d2f7240b40618f4717b2376a252c36f14125ad429583bf845a18f4bdc8bcd0b06189c5da8f6d1e8a2c54c0585e9118d09e65a989bc80a70dbc1aa82fb13ad002e0c4934504d20bec79383732b5a0dbc1aa8a09001609e402987310e524aecaa6822d0d0e505451d84a5078258341df44a580220ede07684a680a70dcc37e85c704f218d400580532fc606249a2826b05f63c9cad6836f06aa1b6c087822d147619c40039209223a160ca4e945111c617e41db83b9094a059405994d7311612f41f884a92be2369c4f38f45049e3e9225ec03307a61f4a252c0070ce2043c0a884a5282a00cc044957d299d1296b4f808f2c9e12a213cca092fc6014c00585c70dfa06249a2825705f60dccad684bd0e561ca436d82792c9e047c0c284a92682129213cd5ad05f6171c37e84bd0e521b6c3b38a092fc6014c5e5934504ae0dcc1b7853b2a2a16fc1dc822d2a7e274439387eb0c4e030c7678279134d14eead682fb0b8e1bf439486db021e002c39592bb0ece014cbf18189268a09ac793835514120544a0a81f1034e022404080e700660f641e985250896610a25eca0926820d541b795ad06e6553400580530b8e1bf417d8a09097a55a48169013065e1b6c39897db257617e4607452ba84a07d417880ed2dc112f61aa836f2b5a0dccaa6800b0b8e0bec79384bd0ce2001cb30960d011202ac9f744bdafc62824029934504ae0dcc252400b80a65f8c37e934504d2095c17d8f2706e656b41b783551412193c00584bd2a9a032c116943f27f228ec30d84a4897b56b417d85c70dfa1ca436d810f2882014c28644a5979619bca9f80c3094a2a545428a8129e22a3a252c2e32049030ebdd8a6280174d14bf1864f00a6171c37e818904d60bec1b995ad06de0d5405980b701861ca436d944107b6404c00581f120b6533a061d3450caa56b41b7835514121cf411684a50f2e030a252c0b706aa0554b0681f1002203b40d3957d02425c0492240c3845a02cc81680c30c6a129462e8c5918a62fc43a09034894b030c244871f2256643c5fe4489b0162c4a061c22d2fb6030a029d7e30b8e1bf49a282fb06e656b41b78a092d6a058402984670caa54742a386db045a18c4bed811f01872fc45fe980b290d014e37e95ad02c2057c24495d905f63c9c9a2826b24b65ad42df86cb09fe5f8c0c4826906e60dbc1aa8a09066a047c47180530e561d9c1db83b92576149430580c32fb66464a1486352655030e70c8e0d1b9638046f68e07097a1292029c5c70456047c39e92090cc6192c11686312fb6030c82291410a5639040fd805307e663dcbc2452b83ee14946ec40c387820bc407680c30b7a149460592bd1b46639c4ca4489ab5a057c37e82fb0b8e5ad40c4934504d23c9c1b9836f06aa28242a486db0e621ca411692bb2fba505408f83bf078200445ae84a70c625f6c5f88c01180a000ca4384732da10efe08f873101d23c045b984a70c625f6c5f8824f17e90626ad682fb031214ec29e853f077e1bf42e3956e877f1ccc1b981892d6a0d54396903f141218f4bdc822d023e18c4bed8ddb18222a4ca4341898e5a0dbc1aa95ad0912060c1e083730e6e1ccc84c91ad25824e94504818902aa553417d822d14fe28ec29589fb0dfa171cbf186db179613fc1ed92bb077e17e4aec43bf94120dbc1aa872d077e56b4aa696b70622182c22683e1175e369c4de4bafa77e2eba4fdd5ad0e5a0dbc1aa8183078246b4504863d2c8126864fd8e4489130d541b795ad06e61cb4aa687330e6e4d1413482fb1e4e282467195152ad205948169013003200bca458d990d9e4b4c1da82f1235a03b49ae841d08da156424485251dc2112c6d189a0a5a70d541b795ad06e61cb4aa681650e660bec7939013003200bca45934504d65b3c9698a092ccb18f4786554da3365532a43d7bb152942d633496648e8f42d4a4387469dbb3b7492e595186aa0becb2b949cb29f0d8cc16594d8c7e500ac8bd551322d631631a98c4b29710a4ca1594985ce0b8c5375753aea62ab2ca3c6f70665651638f903517f5650e8fc8062b2471594a2350fb8db6085c08690faac9b283c5088a152c9a284abdac2d12f6a) (ReplayFast.packedGroup 6 0xa34066845909c61a9434e846f1ebe3d8432a8f4930ea217488184c090bb0f1c7a98f5b0096111498e44c1851a034c7ac80e51e961a747b084b3019a138c237865101c63b540d880b718ca221c2ef86551fc23d2439f95eb10ba15cc29683db175111660718ed501a63d64259828d019a20c479380e51e8902a67ae84591bb23d5c0548d4101ca13047a540a99eba02a422c4f459e960acc15683c59d5e3d82054cdd91eae02a414680cd09823d2c0748ed5078a377c09f8175248655c21e2c0d31eb212cc14680cd016e38043c188390789380614680b31e8e55c26ecc0d31eb212cc14680b31bb220d4419877f10461e1c7a28f4b01ca03a46a08ed508e6528c70095709e8f456c99e4f4585660b546f28f6101a63d641b595d51ea5376614680d31eb20334271847308e235047a980e51e960acc6ec445981a63d647ae84591a8203940718f4b1e8a1a7435284c11ec23d7c7ab836b32823d4a7a2ced501a63d64259828d019a20c4793cd03235e379c99e4d03906a20c43bf82910002018a260c0d31eb21a743528f61230e3d7a22cc0d31eb23d74259828d019a02dc03384c11c8e06ec41084588983034c7ac8f5d0966033405b80b5015e130476a989f1e96340c785d1af1bcf51447444dd98d4a3d841b58f5e9a070a340698f59019a20c4271869d273e11e47b0836b1ea52a0601b8f4b00ce034c7ac84b3051a033405a84732272138c1378273106251d47a491af0c124dfc74483471ea1130603380d31eb23d742598291051a034c7ac80cd016e116641883c589c611e47a98369a59a3d6a146c28d1eb50b666ef8ecf1ead0a3614680b705b24b347a942d981a610bc7ac428d81a6612a117cdd921d9034e0668c6501da039c0758f4b1a823b54033803706d23d8426080d3049e018c787841f1e164e7cb93828d1eaa501c681822f0f0e3d2454082ad1eae12dc876428d86d23d840768f4b01ce350426080d3273e00dc0668063083e63f2069c4c106d23d840758ed501ce35040768f4b09ae03343bd877d0efe20343c38de7083e3c2c16c8ddf1e4e3d74069979f1ea610c47af85f7051a4c8c1e28f5708ea12e422c40d3883e00dc0339407229e013cb6f80d31ea23d247a28f0f28f24784237816d02e2421c9cc8e889e8b0fcc237916704de01fa793cf5b006e16847938f55280e10ac0278f5f24a611bca3c807f1e1e3cb6137827322ce3d22793cf5b083e543c7a998fd08623d7a785ce591eb5379e6f38f5a9d9f05b40b88e89020252fa757c6551e91379e26083691ec203ac76a80e71a8203b47a584d7019a396416c8ddf1bce10ec7678f571d5e3d742d080c12b613b3e06684d701da3d2c0738d4101d63b541b48f610982396416c8ddf3166379a757c0eb1daa0da47b08e59019a135c0768f4b01ce350426082d91bbe1e043e6877b0166051c15882ad1ea23d2475781e302da05c47448101272d3abe07682df1e950b663c087cd0efa1e1c3bd8c6318ce05d495f97d503ca078ca6882d91e9219548d381471ead39660d881af1eba5a6c7a84de79eaa1e043e684c106d23d840758ed501ce35040768f4b019a02cc6f384b7229e3d5c2d0969b19ce3d44744839324f9379e3bd80672dbe3d44b4d8f5d20f6456c72344c181d612ee76a80b31c190da60738d41006e03ac76a80cd1bce13047ae8369280e12ec0318e07a67a04fc8be8dde89770da47aa84bf09823d740768f4b0566039c6a0806701d63b54066877b1c0e20840d58e8886d33d6c2608f5d1bce3d4c0768f4b01ce350405b80b3087641c41b49063078a14b47ab84bb08ea115c413878f05c64ae2260c0eb1daa06c40738d41098203b47a582b31eb6379c7a9944d0efe094c7af844701663914a039475294a418c7ab92b704de435a722ced51c8355c4706d33d1bdb04fc6f64e078efa1e1c3bd8de71ea603b47a582b301ce350401b806701d63b540668e072dbe20847a881ad1c8e041c70684751eae15146e6816b02da534470cc3471e91383603f807d04e605b49cc8f489c0f02cc05a80af097e12ec7aa8f57287a151427390789bcf3d6cbcf8f55097e03b47a582b301ce350403380eb1daa03342208de721da1e1c68194749c034cf46f6d15b1bbd340e02880371a06435c137807f08de0fca6f3c0eb1daa37660d581ad1ba73a246ccd4511c8d340e1fb8e3908de338ea518dde93c7278c0ef899498b31b7c9974c0f981e1cf2629c1f50126555cc4c4c118df66214ac347db8fb653e25afc09328222ff4233867511be388c32e86d50dae1b2436782612f222d7c885823886eb19d41ba8b6127ba07c40f586c931a2237a605cced16da1e4a602c6c911bd300692d970d00652ff60ab850b2f21175e2ec85d7044a63625fad93904012f36339835f0552484c04697689797496c80e4bbb845a0bbc7964b35966a2b0a515ca2b2c6d2ed65bc8015312d2ebeb6f920a96bf15743c98b5f0a912ea637d86da974f0434aed4b6386c63aba5aec15931611aae1b187570eaa157c33b90ad07261aaa5a9c72d0e560d7c043980322312a5633a8b8b18265d8a549cb8b0f252a160ed90ae9503120c1f94a2f81ae43a24fdd257282927863b185b70ab216e40ea90c30dee1c54c7e853b07e63b8412d8b63295e2ab24ebce5916cd269e7b282491f3d268628f92b4918f2bfc57a8503202a))) (q (ReplayFast.packedGroup 6 0x20447aa869d1ea649fc2fb8f6085b302a414680d31eb203344948ed51bda0b647a984bb1db200f43bd877d0f021ec43c387cd131a3a2422c9239223607946a0858f01ca41e47a5852d072605247a880fb19c5116622c8d4112523b544c68e8902de377c05481030bf65bca4c6c2d91ea60a34069892909763b643bd880d0bf602a47ac80b3021a0594a8e898c88b30b647a9828d01a624a425d8ed90ef620342fd8ed501523d64059817108b23a247ab810d02ca14b424945fb8bf63a240b682d91ea602a44948ed51bda0a340698f59019a12ec76c803d24e61dec3c0911b1a821ec43e680e503ca3d2c2c7839320f23d442968319029203ec72345fb82da0b647a980a912523b546f686d70da61b6414680d31eb2033405a8c6509763b64939877f1a8203942fd808701123d2c1a4943d1e923d5c25798749bdb06bc0d68dd99ea2338e18c8e4685b30b647ad445982ea1162540cf691d110b664948ed52a1e3d5416c80e5009602a4a3a8215842a08c225dc4bb125302dc4948f531eb647a42d285250a4611144564929815e02dc05a8b7b1e9602cc5b98d4101521b4c36c828d01a63d64632847915023a24494927322b205cc13782771bbe3c3c026921a92532a0474480b3016a02dc5b98d4101a63d640578b7b1e9602a436b86d30db231941158e471eb604ec0d985a51bbe1a7483c81031ec224a47a882b119c609bc13b82731e1e3d2410a90bd20fa509c1364ce381a63d6434e8f6101521b4c05986d718ca08ac723803729aa60247aa8f57144e17dc9cf4a81816602d405b8b731a82034c7ac8479015e2dec7a5885d110a1e147ad880d0b4a41e4673898d8a5a263242ec0a90dae1b4c36c80b518ca09bc139885c931b124c7ab485d86923d22408c28d2ae235040728de48fc749242fb84528e9b12bc7ab44599d9e377a054c0a91eb50f168168e8881531f8c6a083c51eaa02a414680b7016a02bc16c8ed516f63d2c3a6845928ea21744088f5290bb089405780b7016a3b545bd8f4b01a63d6422c861b006e0a341e3885d0f12440c40991570fea0fb434e86f12d9a4ce49be485d815e02dc05a8b7b1e96169401b80cd110a01f4137827302da3d240fe937f24f647a2408c445018247a23a6c0a90fc602bc05b80b5078a3d5416c8ed516f63d2c23787e31a82034c7ac80a908e63d5c93480b518ca1a9434e8f5f1ec2194432a93e10c921b6c3a6812a85b3350401b80d31eb212c414680cd18ce07546ec80ef08161e243da87cb104a20d416a95710ef620447a982d909c6536c237847310b73a24bd58f5685b3019c0698f5909620334631858f20f214b416c847308f63d5c2a28e8902e206ac0f1814b10420d94bf942d9819a02cca51807d11ae0b62408d5710efa20443bd8815006e11e49529157294602fc3348f248fc70f1405480e501c63d2c20585fb1ea6012ca3a82531ebe11141f9808b131917ee0718ed501ca3d2c0698f591eaa12c414680cd007a3b3403185df0ef61dfc406869d1ec248f47a881af30ee57546f68f488817381c76a43c58152034c7ac80b718ca0f147af840b1a8203942b3c6a51e95102e63280b701520f147af950f1ea6034c7ac847908163d2c07485fb0d323d842b396810e9a40f22b3cf5301a63d6423c807701520a340668c652526181c2b38f57095e138c2c795b10ea20c9a2fdced5106a20cc3bf87871c02338a2b3c54124d261cc83c440b8152034c7ac8c65016e102c1e2c43f0bf6491a054c0d31eb202dc6328f5d0152164476a8f5b01d23d2c1e28f5508b210fcc7e841b237217c222cc0d31eb2102e3528f5e878b034c7ac8f5d09ba11647ab80b3016a02dc0698f590b223b545b98d4101d23d2c20582730789102e05980b5016e034c7ac85911daa2dcc6a0803701d23d2c7ad84b3051a0334442878922064e7c16e906b0ace455c2058f530bbe111431f445981a63d642c88ed501d23d2c05980b5016e2dcc6a084b3051a0f2c23982e331561e243c29103101a38ac2b084568153034c7ac8f5d051a02a47aa84591a82216c76a80e91e9600dc3f18f5715020b5c89c47e381d23d2c42e80d31eb212cc14680cd0fc6138c4198787110a09cc75747e381d23d2c03380d31eb212cc06680b308de11e432a8f531e920ab4722910d0fc643b4a2181b71c8e61b47444e45879e4d34a468f0e9c83525c723485b80ce034c7ac84b3019a06c442d8dd9220d37b632a8f5690b706c442e867701a63d64259828d019a02dc6318c671bb220d442d84e308de11cc23d84791eae3d4ca2986550a5a0aec2b996c10ae137660ea828d016637b25d4d7011ea521760698f5909660a34066885d1eae0f2c23984e3293620ca42ecf6110ba3d2c0748dd9175137b63bf8e409bb321747a580e91daa06c40698f5909660a3406680b70cf619fc8208f531bb220d442d84e30ae611bc29694529bb30a3405991030efe59fcab88ded1c8d2ea676a806701a63d6414680b305221dec722485d81a61a747ac445981523d547ae80d31eb203947a5845910ba1a747b0485d9eae034c7ac8f5d175221747a94ba9b28220cc41195d490bb3d5c0718ed5036203947a580d31eb20a3442e8f49055a23042ef86a51fc23d7c7ad84450181217602580e522d251d21e2c69d0789130632a8f6088b3038c76a81b101ca3d2c0698f590966) (q (ReplayFast.packedGroup 6 0x3d6c0e09283005e079c21f8f5f06264c6c16b431381523b5409d8e4703823d6c05f8f530ae2079c21f8f5f18ca4ff494982d683cf51447448c6527fa10bc831924f158a3d5c2688f5d0aa203042978b890aca169a05fc02701523b5463283cd23e2377c09d8e471eb615c421b93fd2c0a43647b085f10d323d7a013c02703ce02a476a92670649009e05f8f5301523b5401381c1171e04da16bc6991ec1009e16b8f5501523b54a4b8ddf1a825144744817303ce070409b8027017e3d4c03f8f5b088a3d7c31a83131eae0a347e08613162a1c7494e963e862718a490242d781523b54a4b8ddf1a8251447448173038204dc07880bf1ea60b5c16cc4371eb50b5e92090631eba0c4c7ab428d858e133c8ea41e79eb651d40f380bf1ea63d2c1468f57079e4e7c0288445045a0fdca91940c851b079c0b68d41017e3d4c7a580d526d61e2434e8de522063d84222836b0c7e3d542ef91a283cf02fc7a98f4b09ae1a743528f611ebe0dacc258f5b088a079c723813b19e6377a0f3c445130e2cd46ef40bf885e350423c83e109ae02a476a80bf051a02ec93381e722750a360548ed501a611e406a806718ca499c7a8828d04de4a943c78787107222f42c7993307760ecc16b8819035207048768e47057604ec1438ddf03261cf216bc0a91daa0ecc1dd826f254a1e147a880d318ca07ac6d282d705760afc1438f610e7a1fec61784cf0306377c7ae8f5723c63a2216bcf5101aa019c41081b9036a374a146c0a91daa499c7a880d301aa019c03f828d02da48e43c2880d05e2466c15582c1104218240dc81b51eba57547238e891eae041c1a9428d81523b549338f5101a611e406a806700fe0a34419883110460bc415588210c1206e40da8f5d2baa391c7448dcd1ead0a3645e858f1721079e7a8807100e601d4c1e8e891e92128c19b8942817f35047a581e710263d2c6a080bf03cf11e43c48825110a1a741398f611e921954c4e8f56817f3d2c23c804322064e7c129947503ce02fc7aa8f5b087e1a74c7e8f60817f0f1c2588409017e455c1f686f12d4a21f434e96cc83cf02a476a813b03ce391a10ac5f10831079ea7b928282974a0c72340d3896a12cc7b08c2f1eb902a605481d51eb6102c09f8ddf267a034c0a5811f039a05b40638e891eba03fc06b81d52e023d4c01e9705064e5c7c37b957d253e14942938d412fb233ac3e9846d1ead052e0ea8e0c81a70754a28933c815307547ad840b1eba04fc6ef933d01fe035c63286d90da61b5c0698d41006e0c6417d82fd1ea25c047a9816303ce3d548a796711bce00dc7ae81b101ae05c43e98f571ea200dc7ae814b042a3d2415d80a8842b019c136865504de3d8403d82bf2211079e07f8c65026e514405c8e8902e21f4c7ab83d5144e418c85e8ea71e1e19540208f4882c703fcb808f53006e107ca03842f20c63d6491a94511eae41fc744816d0fa5052e5d48f51006e019c03f9255102e440c3c3910700f60ac413782f11e95034e0ea813f1bbe0cb499e40a9866e01a42b4833700d2052c3fb90f30add01fe05780a90da601fc76a81631a82079c0b680d3027e377c02388e481a7058c6a080e51e960b647ae807f1daa034c7ac80cd051a3d2410a828b28e90a360d88591096657ac3e682e703d108560b18d4101ca3d2c16c8f5d00fe3b540d880d31eb2164425980a90dae1b4c36c80cd016a319410f826d06920d0c7448f5100d20e4c87341e782c6079c6a0416385b23d7403f8ed501a63d642c884b3051a033410a84e310661e1c0b1803700f9058e16b8ddf00fe3b540b180b302da05c41e2421581a63d6423c82151ea50b5e0698f5905b23d7403f8ed50b2212cc14680cd007e05d425d8f53042a5acc03e421582c6034c7ac80b708de11cca298f5680ff0b647ae80a9016e02cc05a8b7301d235047a582151bbe0b5c3da807f04de09cc42e8f491d1206dc10f826d02e603d490e407f85ae1e2405980b5016e2dcc6a0803702c6034c7ac80cd254a62ac03f8f531eae11bca2942d7842a377c05980b5016e2dcc6a080a9051a1dfcab8813b0ae2391a10ac0a905ae0854074947485af03a42fd41638a5a0b5c0b18e8906d235040b881731daa377c07484590bf70134a3a4459815214b416b81631d120da46a081731bbe040c9124369815214b40b18e8905ae05b40718ed502de377c08196f282c70b5c0b680a90166043417d816285af034c7ac82d91eba12cc05480cd03ce350403383691daa03a47a5803708b215c472382d72f623a2442e85fb00f63d44a41878485af00dc03390f30f1602b416b807a8bf703a47a580a9051a3c5c42e817d116604ec6ef457182124a0a22cc2d91eba02a40dd81bd1bb10da60f38d4101a63d6416c8f5d096602a414680cd03aa16440d884591ea20c6472384bb1ea60da42b887ff0f9e4cf40f2436985b23d7405b851906d23d5225dc4792d6648e222cc2d91eba06c40698f590b2207540f38d4101520334059845903ca4cf4084813688b30b647ae81b101a63d642c8806709660a3406687c70f9e216441c857309c61d042398f611eae195415d882083cf034c7ac82d91eba12cc05480cd01ca038c7a58ed508b20c647a883930562079c78587c688b3034c7ac82d91eba038c76a859101ca3d2c14680cd016e391c99e92310f961f1c3bf907b1db2) (ReplayFast.packedGroup 6 0x8544c58032806f008c2ad816d0b1e01dc0218f53017e3b5401b8f5902c6107c08e984b0e560f3420a95e082c7033c013957106d21e047ae87cd11b500de01b8e89030e010c7a9802318ca3d6c22094b9092a0fca03ecf4929a23d2a01bc0bf1daa00dc06780431ea6008c0b6858f004e536c3e587c90efe1e1cab8807d083e11bcbb7411d8ab61704a0b950f309502fe0b6802302fa3a2472080bf01523d6406780270f0a1dec9b595711eae107c831984a8153009c8784043819e008c7ad80a91c8e010c1f0816d0b1e009c03f92731eb216cc76a92310f961f243bf87872ae2462c03e94071ebe11bc262912681533d6c011816d0b1e009c07f91791eba49cc7ac85b31daa06c40f287cb0efe058cab84023804e0d4c20f8023075a3d4c054811d02da065c23784871a82010c0fdd571019e49c20cbc02303f602a208ec0a9004601fc08e8487201904761a98d41004602a4261811d06a6107c01380230152130c03f84f908de45641379276823b107c6a080272ae21df43c3807f1e1e13e4237915928f209bcc178f4b23362df2054c02306a602a407f8f5b088e065c08e804d1cad065e1d68f53007a3d5c1a9841f004e05b40cb8d412ae2033c23a9270832f3d6c7ab802306a610ec7aa84b7088e3d7c1d68f53004e063c76a80d70c523b32054c02306a602a42238f5a8153391c7ab8f5b00460d4c20f802708763d5411a80a91c56350440d8de51cae41b40cb910e846b008c1a9843b1eaa12dc7af806d075a3d4c20f85191eba131c11a816d06ca3b548f388ad0a490d96263803d1eaa0bb4013807f01ae06b4bd2918b1d9a1dec7e087b110425a6c1558f5101960d940e593671d1108d601184c706a610ec7aa84b7075a3d4c1e4841f00fe0ecc3bd880d046a13e21d9c0272ae2379472b910f1a810eb6011835308823d6a0cbc185032d008e0118f5a86d3037c01380372ae21df43c087870f9a01f49b594db08de216a0b8c1b101be009c41a88371a061dfc3e695712f6e40246a082db1e1e443c7a540059ebe0ffc01391030efe55c40318d41000a379472b88871f820b1c89840239eb2008c08f802702e23d4c76a8353083e05b49398d41030a3a2403481ab06d105c676a8171075a261c72343ad86a610dc7aa84b1088a037c20f8027035a39c428c85251eba22b41d687812ae2018c6a080011bca395c05682ab22610eb62c1852d035a05b487997b12da63a220b8c353086e3d542588445009e3b5406f841f00fe0474a9380f1020a03fc7448d291c8e01a473885190a4a3d7445685830a5a0eb4879814902e23504965848d259d0eb60138781015a0aacab88d411bca44c472b40239eb20d4c20f802700fe0eb47a9804f086e3d541d991ef023a413c7ae80f11c8e146401194b087673d6406d8f55004e05b40c7817d1a823a2401b95710ef61df43d8878700fa4dac2378f572e02261c0788e47036641ec0a497a71eb90eb608f802702da063c9398d4086d3037c013807f007a600488d877b0f020e443e681e509b2208415582df05ea3d2a1a9c5231eb508560828103079a319410a41fb80fe07ea1a1c0270b06279c7ae41fb898613e20f3c4c709f1065e0978e8881534704ab840279eb6065c6a080cf00ce009c7ac80a91daa01fc2d981e703f647bc0d481c303823d747a88e470686107c223843b08823d7c7aa914f1ea614641e384072206441c15882bb1e9622ec726434381523b5403f80271eb216cc0f3988b03f5079e0548ed5004e3d642d981971a8200dc067807f02da079c27d84f3095a1314261846f1eaa3d5c03e83cb299907bebcf8f5483cf009c7ac84411ea610ec7aa83c7088e3d7c176841f01523b542d981971a82033c033807f273e3d2c726993324ce079c45d81eb1ea23a2415d80ab02fa060c7b08ddf084604ec0de8e4706863d720f3c2ed1eaa065c6a080cf00ce009c7ac80a91daa64cc93381eb1ea202ac0da8f611f820afc8824197804e3d641b484871eae126c0f780a91daa079c0bf8e89031e377c07a819702da319409d8e471eb656fc1a983431b3a4a247ae8f511e9612e429782b101b21dba1b4c1ef004e3d642798f5b004e3d64223836905ee395a1b4c0271eb23d6c2238de483df02a476a8027017e3d620f3c0271eb202a476a807f03ce07ec05fc5b31eb5009e01380bf01523b5403f81ef03f616b47ad41e781523b540e081e71c8d009e03f80bf01523b540f7802703f107be05483691da9009e1d680bf004e02a476a81ef07664334ae28ddf003204ec09b8e468767319403f80a91daa009c05f83ad03de1d9c91794d3053251d21d6c0a91daa01fc05f81fb06d30704723802703cf04ec0f340bf804e02a476a807f18ca063c0ca8ddf0276391c7ad81c1017e08041b4973b0a490da60cb8195253a0eb48899474868707048bc810b2fe20d0a1a9c0a91daa01fc0e08201036e06d47ae8f5122f20dec0858343b072160a05fc02701523b547ad8195032e01fc63285b50e7a02fc7a9804b2376127c9a49474817f009c0548ed502fe3a247ad85a51eba16d42c780bf1eae14bc2d340bf81523b54013819718ca065439e80db031e377c0bf8e8901ea05b405f8f550962124432796471e9251d487792671ea10c6626783138cf63d8205fc02701523b5405f81e7a3e2377a05fc0bf1ea602a476a813b1c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4013807f1eb2036c0a581731eaa132c5139063087e3d7c0da8e4701a6032c0d493b681a701fc01380751eb63d640b98f550996289c831843f036a391c12e8f5330021dfc0628f5901b601fc0dd8f51037208240698b7d30ee3d22104cf5f0ace3d620ddcf5f1eb20b4c16b41b5853a47520b9c02704ba3d4cc00877b102a1dfc06d8f5b00fe1fd40b98e47051a07047448069037606dc0da8f5d1ea21334676838b23d106ee258807500fe441c1558319019505ce2588f5b0296009c12e8f5330021dec3d1877f01b601fca588f5d0b4a339c6768e89055601a40d991068297008c6ef80f101e6052a067c25d019e107c8319406819f008c12e8ddf019e3a240b98f53008a009c0fd846f0759033e0338f5b0046377c013828d1c8e03cc1048f5d03760ecc66482ab07763d548a78519019e1e521ddd8b31eb50ece7ad828d1c8e08247ae81bb0046377c079806704ba3d4c013807f1eb200fc06a816d077612cc7aa84cb20c64a3420f843f0556437c1d943bb884212c418ed4b10a321eb440f925484bb3d6c0118ddf004e570c6a083c51eaa09747ac803f01aa05d40b98ed51d12612cca1877b051a391c83d82091eb90a36083928284bb3d6c1e284c308820eea0b1c04b07f505262d484f880fb13441ea903b08de01d40118ddf00fe418c924841f00fa0b740e581c503a21f243e387cf1d123b547a88787107205bc18e825d1eb23d2432a84e3096a3d8203ec5c7019616142c697af16f25db2021c0231bbe07040e38a811da900fe01f8de5007e3d2c1fb807d00a2009c0218f2d1165010e906984a807f0fdc0b1826f007e107cc2583cd235a41c201fc16304de0fdc03e80510046377c02180f51d1201c40798e4701e23d6406a803f004e01fc0fd957108de11cc3bf8f57079e2e543f582131eba3d2425981491daa0a349428f611ea206f4252407da8ea01f40b1c0231bbe010c0798e4701ea3a240e380f107ee01dc01388b3083e612c1e6841920e24a0c37e91ad234a5764bc3835f30f5010e0218f5a80fb09bc03b807f28ea4e1cc1740439eb203540118ddf007e009c0218f5726d61e243d0811680870fdc7ac80d50046377c01f8077004e0f147aa984b329607ec3bd877d08de1e8c3d887d70232058c76a84dd00863d74a588e4723b24a0a021c023004e035403b83c51eaa652c3c1883909620f3c03a85a50086339c03e41639eb2009c0118ddf007e07ec23d83f707c205240b18f5d0b1e339cafc8df91d110fde7ac8f5324721e243d080270046377c01f81170046377c07980f51ba501f6296807d1d110f1621b906286d316cc1b48ed48777120c06e919d1da905260118ddf02ea16440b1407d8046377c0b980f50ef61df43d8878700fa05221d6c0231bbe3a240b9802700fe3d4c9398f591eb6130c097c5b309f101f60118ddf02e601fc0db81b51eba3d442668b8316ea01f206ec0dd1eaa008c6ef802700fe035c097877b0f021f341d6816d02ea3504487954728761514a038f5d20f6391c0e392ad21fa099c1ab95de875b130c03f84f906d3009c2c785a103ca06c47ae412f81ae008c6ef80390986009c03f8063083e13da06ec0231bbe009c74480f502de06ac01c80d701ba1f2c3e4877f0f66018c0a48369280d03767aa80d70046377c01c8e89035605bc26184d708aa009c03f81e50b1e13d420f844100c63da47a9877b0efe583c40a87a301ba04bc92a8e47039e453a18ec0231bbe11bc24382c5a946350206ec07f21fa130c0118ddf0f6a47dc06e8f4b16fa0b1498440dd8046377c07a81ab0f6a0524296807f21fa0eb47b0802701ba3d441658f5b063a3d541ea843b26c2171c943431d835601a425f831c875b009c16382d31e9603747a843698a5a161a06ec0dd23890c8e28c8d98806f00dc7ac83cd05b258147b0907109a2032403f8c650d3a3d2c1b483f30ab20c8cae64369879a012c9ab83f50ab2406c17a42dd8046377c01381cf038a072c7238ed51d1205bc91840378b1e3d640118ddf004e3d4c7ad82dd0352600406d82350f023d5c3e69063087e00dc2598f5d0b4a072c76a8e8902de079201bcf5f004e3d64c0087831072163c11a8f57117a1a942378f4b006e40ea16ecf5b1ea6163c7ac811d804e01fc11a8f5700ea418c513843f023a3d7a14ed2611bc908d6c009197328108562689063144e151421f8f4f0b19047634c94151ec1010e266975128aa11bc6a080d509c500de87f913e8047047c011858f004e05b401b8d41031e061476a8e890356010c7a9811d1eb2037c0f281978f961dfcc00411d80863d4c01b8d41031e3b540c28e8903560664011816d0b1e009c03f8c65007a035c0f287cb0efe018c20f94071eb6131427b849b2971010e01b8d41031e3b540c28e8903560664023816d0046010cbcf858f004e319406b81e50f9a0474787824f1e963d6c90a94b8823b480c24b8c65309e0a2c14e8f4b1e92453caf54043806e35040c78ed5030a3a240d5806902da008c2c780271eb2037c0f287cb0f9e1dfc41c80431eaa12c4874984b2f6e02fc16e8f0f05ee3d2a021c0371a82063c76a81851d1206ac011858f004e05b47ac80df03ca1f3c41c87cb0efe06642ad807f00865edc78791bb2aee02fc17b8de50872191205fc46f091a1d342714043879a00dc6a08f59008e01bc20f84331ebe) (ReplayFast.packedGroup 6 0x17c25c81b100da01fc27984fb08de131406b91071026501c1f540a3a94237e2021c0a30046377c0568f53008a01f47ab805f0972009c07b841f00c61dec06e8f551d9a41ec7ad8e47088e034c0218f5f1e960bb40558fc081ef02b47a9807d00fe03dc21894071ebe131420d85f7000e449a07bc0ad1eb6028c0118ddf1ea6011401380630f021f34291836902da2cd2021c07d1eae071ca36804281bb10ec7ad40d380fe0ac415682b31ea23d247b0807323f502b602f81b10046377c01380d3015a391c06e97770f4e1f2c07c82ab014603da07cc05f015a391c06e80231bbe03cc03e8f57097206c4036802701ae1e5206ec51903dd02b606e841f01a601f47ab805f097206c4036802718ca035c0568e89038e03e47af8f5b2f3e04747aa852d079655a40b5812d145e63cc2c78561220610342ef86430e1a4b04279412d80e201fc15580cb09923d8415f82b91c323d4208ed79f1eaa02b474481d5023a01f47ab80dd01ae107c069805f097206c40368027145e43b42c7882311ae11bc279411d820e071c038802300fe0aac06584c91ec20acc15f82b91e963d447a49281068e4e641ae801130f503e621581ee815b035c0118ddf01a601f47ab805f097206c403680270a5e37e487987b1015a1f1c15580f783c60e4416d92811e95037606980dd1d1201c407b81c700fa3d5c02f84b90362008c6ef802700fe00e406b80630ef61e0440a880d028e1f3415581e5019613147aa83cb1c56158422e40f780be008c6ef80271c8e00e406b80630ef641ec0f740dd80be01f47ab80231bbe14bc7b440d38046377c0b681752a8e350205fc16d017e4b2a04dc4750b29017e7ad8f5d01360374c258f5d01a601fc02f40dd9eba034c0118ddf004e01fc06e803901ae018c3be878701ee131c2d084f508de125c16240f7804e008c6ef803901ae018c3bd87a301ee391c07981ad025903de7ae80dd007e3504025806f01a62b1404d8f5500fa3d5c25b83cb004e008c6ef803901ae018c3bd881508121bc4036807f18ca318c63381cf023a06ac6f681af1d123d440838b6506423d841e985e7006608143b580f701f21b144ab411d80de01f47ab84b707962054204806d00fe208415580cb09aa0c4a01fc0231bbe05d401f40dd80fe037426380d3025e13ea06ec07d1eae026c7aa84b70796034c7a9812f01ba0474204806d1eb2037c11785df055619ec7b084d501821a4a097cf5300fa3d5c013858f0b4208d47ac411d81a601f47ab809b1eaa0f2c25b8817220620d406e858f0b423d6406f847109c50376411807d1eae01fc08b8f59098e13d423780dd08ad045e411849301bb14b4060858281a7034c20f807d1eae026c7aa83cb096e008c6ef802700fe11042228f591ebe037c01c806305da00143bd88150f4610247e08b651ea206bcc3b8f49002a072c0e78e891c8e03d409640d3883e01f47ab809b1eaa12dc03680231bbe009c03f8f5301a6131c2238f5f01ae3b348c582ed1f821dec72c88210556032c0e581cf1d12391c0b7836481a73d4c03e8f5701363d541e584b7004e034c7ac409b80fa3d5c013807f2a1e3d4c1e4809b1eb212bc069c4710f226002067d53b0b05026e26885a1231901f60118ddf1eb6033c76a807d1a8205d401f98b300fa35040678ed50046377c0ba803f04ba3d4c0228f5b004e0374237940703f501f60678ed500fa3d740d8809b090e3d6403e811d02da026c2438f59019e3b5403e8f5d0b2212cc06f846f025e05c4271407d81a63d540678ed50136121c7ac80df1eb6008c6ef9063022e107c21f8a271d123da4296807d0b1e3d3c2c1411d819e3b5406f80271eba05cc2c881e4822f072c10a40d38046377c0678ed502b63a240b781ab01ea01a408e80d30136121c7ac825d1ea601d4013807f022e0aac06581d11ea20afc26082ba822f12c406f804510421e7408b415b823a026c248848f1eb631940ad818b0e7a168c673415b81a601fc03a811d0396032c2a2951d30ae006404a815b070e163208ec09b090e3d6412e8f53084212c40678ed501be11bc0118ddf004e3d740b981b10b220794271816f106a3a24881832322ad034e04d84871eb209747a984210962033c76a80df08de008c6ef8027099a117c7ae8173036216440f284e302da05bc4188e8920f655a4723409b819e3b5412e8f530046377c013807f01a63d6406f809b018e12b426584cd099e3d547ae81731ec206c42c881e502da05bc04b8e890032600476681650ef614b442c86790ae5026e04d80d31eb2033c76a80231bbe04bc08e8f55207650f42968a80823b034c7ac812f0136033c76a80231bbe04742c78ce70f3e3a2208ec02701a63d6412e8f5330021e043e684b10136033c76a80df1eb601d40118ddf00fe0b7406582ab023a3a2467385450fd6168c2c6802f003a0f74c68875925ca026208ec069035605bc517409b819e3b540698f5901be09747a980231bbe009c03f8c6318ce3d7425981b10b2205cc0f2816d02de025c04d8e89003a10bcc00817108da138c3bd852d30d2205442c8573202e04747aa907b0fea391c9ca994f255904767ac825d1ea63d6c08e81c9038e0c920b9c25d1ea6009c0cb412f84ba3d4c20f842120c63d52069c0cf1daa3d6cc5980dc819f3d6c03f80cf1a82034c2618487025d034e12e8f531eb6)) (q (ReplayFast.packedGroup 6 0x28c3348a5f023e024c463811f17fa5ae2051c66515d226e40518a1b26022bd2051c66513ba24c4574866914be198c2ae835f01264d0c0d281d5037e028c0548ab906ea53dc3c640a98cd2199452f893113ba18d438388a9115621a4405839d0d46166c5838883144a231a051c09306be24dc30f8f8301d22df460598d108c261ac82c87610401028631a870681371ba443085ec8077023415240138026026c051977b0141004e6b782e7002602b404d401385de02fc054841f0142028c04d86650dd64dc49b984b50e022284a9f82ef06662da47cb8c810c7a111421f85df1f163e3401d85d1078e102440b8229044e240c00981290a0e394444c945101fa3a6a054c0a305de191405440bf86663e4a056c22914b1026eca480a305de026c31e80a986663e5a04dd9490142028c38388ab1016026c6b7839d05de177c1998f971f261914222843f088e3e2c7c68f91301a12c46af977d027e04f46f4832d1ca1026eca4822d0135028e31a80a1b19a08b4061809b85de0ccc790409785a60e34065409580fa2dc203fc38b0ead01f62bb905505a6347a022c52519a9010e3b082f119b65b6201fc37b078100e671e813d1d9100de3b094fc804f1ce439592a9318d008e05a82c7303500167ad8005004601f47ab8027087610dc7ac80951ea5001601b8f590072001476a807f233e3d6a01bc07d1eae00dc7a98027085e600411a877b0efa163c40681170182124c5bf8f5c807300dc7a9802300fa3d5c01384c509a23d647ae842f300208d4562877b0ac264f201bc353007200dc0114039af3e008e7ad8039000a3b5401f807d1eae008c6ef807f25060a3408591ef1d123d742a8852f19e100e60028ed5007e070403e8f570046377c013816d00723d6c941814b051a042c74480430b4a16cc7ae8f59309606dc29780db1e0d010e0028ed500fe0804bf893c1068500fe7238f5500fa3d5c0118ddf004e00e4021803f008a38aa01fc0231bbe00fc72380f300fa3d5c7aa83cb096e009c20f984b012e3d74a58949b0f49025e002904b1da9010e04b803f1c8e3d540028ed50a323d747ad8043083e412cc2540438046377c01c807d1eae3d541e584b7004e010c7ac80db0f22018a021cf55000a3b5403e8f57004e415c021852d092e235c6a088250efe55c204bc0231bbe00e401f8e4701e601f47ab8f55079612dc0028ed5004e3d4ca03831d1eba07147ad85a5012e3d6482b92950a5a235c412910310265e741f686231ebe111c060409780fa3d5c0138095b0021dec02fc80d2ba9010e0028ed50b4a01fc0f3403f8046377c72380f300fa3d5c7aa84b7000a3b54013807f08de00fc7ac80431ea6501c18e8f5d098e0522022c81b103e41b43c180a11ef1010e723803f1eb211bc0028ed51eb61104947403f88de01f47ab80051daa11cc2388d411ea6012ca648e8901b6135c0118ddf004e612c01c806301521dea002c05f00863d642c880df00fa3d5c25c81b100da008c6ef8027000a0a4488390ed21d21f1c3d3910d02da05bc0f48e89017e010c01f8d41008a3d4c03f8e2d009602547ac807d00be157c6318c67079a025c723809b1eb63d84966869d0d2e031c7a590392546536414b8b62812f01fc021803f1a8201147a9804b012a09bc03781072ad24ab4019905d066a0d1c102914d1e9100160228f53000a025c72380ad017e54f47b082b301463d2a05fc04330961dfc0218f5901be008c6ef80272e0502b6021803f1a8201147a9804b00de017c7ac859101be06c42af807d0046377c013807f0f9607940f4816d02de0b7c04a8e2d1d123d2c1428293020e55a4b2c82230a91025e155804300be3d642c880df0362009c03f80971e96028c7b0809b0f4e1f2c8c4409b8046377c07980451ea6001402f80270135028e1558043007e35040228f53009601fc63282bf05723d447a4939b050a127c24e83a105e5025e0218f590d3a025c7b0409ba96254f47aa40978046377c07980451ea6017c0218f590b22037c0d880270d4a0b7c7af81e906d61f2c7aa87a72961001602f80431eb2164403e8f57004e001411a8f52800b001416c8f54800b01147a980051eb5011603e8f5700be010c7ac8591004e08d2002c41f008600fc6a0805f1eb2164406f81b1004e01fc22280050f9620d405f81e48087017c0d8807d1eae008c6ef8027015a3d4c02280431eb6025c20f843b01463d5204bc043015a3d4c02f807d1eae008c6ef80971a82034423a94a3028e1e1204bc0ad012e3d54a0380d2812f025c04d8f5a81a7010c0118ddf015a3d4c022805f036201f47ab80270147035cc79877f00c5026e03e807f18ca48d41eb801d005e131404d9385093252f4397818b02d24bbc04a409b893622e498f4097812e01f47ab80ad1ea60f2402f80231bbe3a242978df90f76209c88083e31ed1025e0118ddf015a3d4c022805f00fa3d5c01380971d1203d40b7852f0146046204bc0d701a6025c7238f5b0b56163c02180231bbe02b47a9804500fa3d5c02f84b90362157c0368027145e441c0b6877f2ad2018c2a494070a1248d204bcf5b01a616ac2d8858f0086008c6ef80ad1ea6011403e8f5700be12e40d8806d004e01fc63280f321c2026c3ca816d1a8214647aa9235005e00741eb8169012e4ebc04a40d3808601f47ab80ad1ea60f240118ddf008a) (q (ReplayFast.packedGroup 6 0x4fa40ba958703565f1ca94875f2aee0dfc32497e9110106b603e809511de147c58f4173afd2154c03e97c70aee0254bb081750a9a1924abb86552f1e142c36c803527d254a4477851f2b0e06ac06580e7033a46d437186f3045602ac496836102e609bc14f93ad1a7d06ae0e489d32f2d01f604a976111de4fa4b0186fb00fa2ce429341979b02364a0bac5770aa6130c264833a806b047c01a86d10d8e1bccbc78187125a1d7c2a983fd002500d604a97610aa615dc9f4807d20aa00d42a4978f1e36061c59c84e7264611ac324896d2aee08ec31d95e1018204866608425196500d604a976120aa132403e85770ebe1d5c0b688ef0aa65f2c9f486cb0db264dc090818703920614a408b3909ce02ac065928b019a192c8ef80c10a4e14f489b8035035253a46b38f2f23fe01ec3c287dd269a3dda090c6d90ebe1b2cc9b86d5012a5d8482a85770eae05b42a997cb11de24b42c7854d0caa119c324896d06be06649358175016613c4945822b024244dc29380350182065c0d4c30b0e263c320cbce2113fe53a46b391ff1a3249320bac07d012a5d842a985770a9a43f43af87572a620d7c82a892d012a5d8426493e90aee154cb1884f71342004a04ac09502ea18f206ac0d509750256be386fb27d2065c3458094832f05d4bfb85b32f8e15dc3af959f2c0624b42a981f9110203a407181970caa477c00941978aee1d7cacf85532c0622049ff97c70df65fdc49693e90e6a0d84c9b94410caa0a7c51298ff0a4d05d637d807d2fee16ccc3297c70aee1d7cacf9603125a4fa42a986e30a3e60ac8da868b31a2289404a8b7516e64ffc44086db0caa1924285957702e60fcc5cf41738e262f0c9d6829f06c1051e1ad83fc825b26e4068c0bf01ae03440a589bc817f051c4d580d71372199405f40d381ae26bc4dc80d10cd626f40a589ab017f02fc069864081e757741c282fb2966042c60840d781ae26e406889bd137e04b4b6289bb0dda19e443f8f150e8a267489e80f31355035e4d689b101ae26bc4dc83e909b618b433393151366222c828824f0d5d05c6173898281af035c0a3c9bd01a226e206bc9bf01ae051c4d689b913621c7c84e4147937e26cc37796c52a8a26ec2af89b928c226fa097d5cb0ac64c12096c9bf01af26e439f8b55136226dc068946f137a26b406b86392eb626ea06bc9b113661bbc39f8b552f7a26dc4dc80d1137a5d6c4dd80d71092230c73395bd07fe19dc2e3955881af199498b40bf81a226f40a5812d017e03444de8665025e147c4d680d7136262d44df412f81a226f44d58559028e0b9c09741478e3e1c844df89b50de64232097c0d1137a199436f80dd8e4e4c8440584d7073a075452540d78cca26ac06889bd01ae03444de89b3135a03744d8412d81a226f40a389b681af034c4dd40d182e203444da87212d5903464d586ff01a204b44df899d0cda18ac09782e5135e28dcb5e86b5316e4dc2068c171283a26fc33280d71462163c06841718c6a1994a0e89bf2fc653ec4dd86770dd243749c7852081af26dc37f88d301ae26d4a0e89bf2c06220c512817081af18ac0b488a101ad05c609789ae82d3199436f815b8e4221aa097c9bd0c5626c448b89b2817f02fc4dd89af0cd6034c4d540bf8dbe056c4d680bf133a04bc379851f211a26d411487212cd104be09789ae817f26bc05f812f825e26f205fc15b135a26bc51880bf1351056e4d58621135e19acc3388711116136c17386ae82970cc4a7d97e30eba0decbf889d92e2505262ac93ae81af035c38041478b1e26ac36f8147133a19b40a4937506c6428c33b86850c82598a0a4c99d13560b943908723136a26a4aff81fd13220bbc61a41479462163c33280d0825b04b44de412fab420fa44d8412d8c6a44ac450871f2ba62672094d72b23b504760ea92b2823734ec1238d4682330bec9e7411796d226e2083c0c31e7103f6a0a893c81f31bbc2b285010e3e1b84ace8f2510f622dc216905f035e037c42684b5057e5cb428e40f789de433a023c0470202061408d40f5aafe5d7a079c36306ce60b44d440d38d0a034a068c9ab01a226a2069d0a306c6503c2af86f31372034c4d689b101e641544da8721213903ce4d689b128de26da069c75d0dc65b144d989b701a6430206ec6f30eba100206bc6eb1365034e06889a92f7a26c446981d51322034c1ac89b529021c2c0ac85572afa59dc87a802d0606193c60040d1936e5ef439188b1202e03444d9925d137e035ca5540d38e42034c4db40d783c25ef44d8899103aa1c8c45b88b110d6210c4349017111603444d9925d137e034c7929089136a044c1f080d716d626ba06bc72310d603444589017136649744df86f30eba222c9a1899d212a135c3558df081a722dc42b88432bf2247c1f081130ac2455480791a70286115426b8471033a26bc04780890aba4b42068c9bd0c6a44bc4de40bf8dee44f4ac296c50c36199c29d80d1017e0b9cc4689831625034629d8ab115722aec3918912817f1c8c173988d13062bbcb9e8b1681531c8c57383e9116e210c8448af2808746b402140a38cca19a452f89dd014619945748b1325f2228441e80a92852432457a40a9a5f22284428883d0dce24c41af809301522bfc5af94110cee0f8480c97810a1d02a638285032989028e332866914be28c43328ae913ba) (ReplayFast.packedGroup 6 0x59f443284c50986214465f8cc71ec60f2c8db979c8313163c279841f03b607740eb8189098a130c65f8cc7079601b4882418989e6107c27c93a501ce324c5f495710efe5132097c33b064605b40c4812f046a4ccc13e834110ca57cc1a989f684fb19c439f871f0b1e155423384e527f60f841f886d503f64ba414e95e926322d5c5a186652c8508d69998189025e18e437a83230ce2495c2e3816d066a1c7c11a84672a06618c3ea902b0fa219dc12b8615086e10d4ade8715294e230c3b280770fca4844c5f8a6f329209f211ac189025e18e437a85c7046a05147b1912910a619dc425860f07fe5c6a11ac6390aca1c7ca018b4d25c22722097c5650e3e0cf409786df0cca484411a88650b26137c563412f83120cf409786f5064600242e3873f0b1e160c33883350aca2b2c26f8b23112e164c1b3867710ca538c9af86592a262144838946922a63d8c5a68331208612147e4412f86760d0443295f306a62f145658bad09be04ba1a9c9350dbe199411a80f917550d0619d871f10a248447b18bc4867b062437183230ce205b419a873f0b1e1554233833d27f61b5436b86cf25d256c4824911e867b119c2aa86e30ce2171c00486f52ff61b6488f84fb311662820c4c3230ce20cec196873f0b1e2c542e38189067a155423398632ff619dc36586d10db2447c26b8896867b0cb42b2833d10ca57cc4fc86df0cca08d48538b8683130c8c19d832d162a05b42b286ef03120cf443295f313f21b7c332823516050cf6196871f10a248447b18bc6831319c492b98632a0619dca9f8188867719e4b2f954905be232443495f30bd62792191c33b067a0c8c1a085650e3e0d4c0ed934706862e821a9c9df068718e4a0143418e3e0d0492e8b3b24222194af989c286831c7c46188cb2422202cbe48b3a867b2b042b2871f09be164c432921115b50cee19689630e3e2e8cc37921110ca57cc07c8b9a865b159438f86952a3d0c8e20f86792a9217ac5cc43218dea5b0a18ec66515950c662b18748819f119c06792e886270f94c03430386be0ff2179c533109e316216fc4df32410156282856b2c262354461887110a20154ba442dd8e561c2415a42db83c23b7216cc13b12e900ee1af803a85af045454242c58ce63e0a113c6cf044d0aee1af957483df1d9c0f7400f81ce003a15cc5cb29090ac60d997b085570d7cb6b429d805a398214bc1c9327d0026343800885271c7c79242918dde4c0a146c6d532010976bac98de846b1c84ae3422f8c3a39e2113c6c92f81088e1839656842b19a4975420f8b9a103a0fdc5c70ef107be059877283c7147c82641bb837606dc0f18b070dbe19941b99509154506ee0dd81e9961606dc0f1837303de2c24bf18b0d03d22c1a0f7c1b70bbe07bc58341bb83c606dc0dd931902ee2bf450c8721041e2c341b98aa3028a07ec584867922522bca0fdc1b7280618e40fd420f836e078c49582098662609a0ddcb0715b2078c43a86730c5e079c0dd8ac883cf199c3ba882d10ea371c1f285c3291d06ee0db8331211e2b9c97e8b08836f008456c866703ce2a8c0dd8b0b0dba4f3445081b6837708240f38aa3156e085458481bb160e616440141fb83f62c1a104c1e72b5e2a8c391802115b2199c55b8ae70dc242ca0f3c021042a2c242e38ad90cce078c840835725ca1fe41338e27161a19dc107896516161b8c37a82fb2bba56d41ed4021804218bc5834021956e0084583866503ce2c2c1738209042a2c2484081e283cf00840f38b070cca44ba010cb0d041e008433b8ab705ce449440387750d5219945834021842a2c242e38ab703c624f401088df1546095c57e82230fde200c89242238e3e2adc0f1833d13de050c0a286b314320d7ca158b0703aa474210ac66f015302a45868ab7139a083e0f18363305a56ba104caa30e462b9c37095d12bea5fca054c1e3146202a458586e915461c8c1a08b0681532c1c2e281e314622adc33281e705ce04b436f81e3154602a4435966b15b2200c2eb8b311431079e0f1872314622a8a0f1c1e703c62c245868a5d1e2a2c1a0f3c209156e594452e866903c62c240f38b0b0c5259aca7c8b068413083c5648209046e078c584862914ba0b8c58398170fb508260f38b0b0412078c58494032186001421f9817045a51d479d97f12d25083e20f81e303ce6534585420983ce0cc458541e383c659440f38b0b05de605c11698ad2ca22c1c1779817045a4bb20f1c1e716160cc40f38b0b0eca1bd438b908f160e605c548861b03c62b220fdcac9213a2b9a0f3c6ff14ba2c1c33681e7002506de31a81b70e0107be58481ef0cca53ec33b85c50dd218d49b9809b03f3091486e41ef8c6a591445086651f3a2a8a0f4c6650dfe4b7458541e79616002c55187230c6a079c6cb8b0883cf18d4bf18e3316190796338909301ce50420f1caf320a22b9a0ddc6852ee2428a0dbc6eb15e506d633298ce83631c8439387f30d765cc4986856d041e1f7a0d6c72f0e5a411a0d5c669116d05d6ab0971c82e7469489f80ed25022df4aef40959bee1c4c708407d8cf21894b03400d9c0a00346d04035806a15dc3af8900806b15dc03e9587012a23bc28f93e90aa61bcc37197c72ec246d40d580ab02e606b438980350e720c1418586db0a8e197c8428f0c806b01f404a88ef0a3e154c2bb9761006a)))) (q (q (ReplayFast.packedGroup 6 0x259c4c4820988fe1b7c104405580d201544aa894912f625cc1b396a680ab40ec145875d29ca4c9439586e300d6015449a86f50b8e5afc87d84ad0c72113202ac2250dda01a4035849d00aa15944a69145128103f6043808d00ca05440aa80fd14f260a4c16405580da019c2e285db07d225a402a896a836b12943ae820f051653943958087011a024c13786e3013e0294053806500d2254c4ae8985036a260436f845f12f206c4551815101fa24d402a897088bf254c034806b2dca05642a38b2f1fde2a8c10b86770dca5482107c4a50eba1cac049806500d201ac1ea820f12a610564c281b513022a8c38f86df26590f56043808d01262d740a8815504ce527c07e843903f660c2107c065094a1d74a72872b011a024c1ea84150eba4c94395820f079e1134386844a87ab12943ae94e5264a1cac0bf835f095e00c401785cd08d60f54869816b0966195422f96490c7e38d222fd5590e1e1c3422f44b3a27e5c62257c065094a1d74a72872b011a024c20ac4af2e32105459791a508d910560438093082a388c0a9846913f640f2257c17f031a02341af86e304ca195c019901f174d12b62918f8116ee3e1a252c18d0dc60c0a24fc27b0e7912665248498893b25cc4a2895912d20fa465844998356245413d89032dfa0d64488891d0e461b84033806b042a19a481141ab835624e448e86e3093209ec84c88f2893305ec3df883f025a5004491417b80d2019c0bd811502590cfe33982672c5906ae0d58939124a247497f812d022a23cc19f817712310cfe0368069107624ba0d5c1ab1272282448887650dc606ec49f827b1246641c09788f2832f24d4033806b032e126469e8d430caa17846a44197926a0cfc033806b1ab619540cb449980ce178c2f28d830caa354219fc06d00ce48dc6a24209905e4f2a0d5c1bb127201940d58209120506ae371876104f6641c479806900ce01ac09681db02f21ef43e187ed1412244419f86b3035512562fc9712892709eca4044918dfe004a247c14308aa33e2245c35f0aae2f34b3a8b2e890b1a9cb57859288f708a431a866d277911d66f4813b1ca111ce1bb947088cb19a452f4059a186147c02c950102ee3eb2230c7e72d0902ee0398075017602f4c26445f916a04b222ec0ed09e619d4aca4459a8e636d2216c0170859115e8b882a8887300c420a442d8052106a20ac6730b9e099420a442380660c04bf544219dd63bdc2e98ec888371cdc1189782882b196cc28865e881f367c096440d837602fc4c881db1419102e2e286231da11026a1482291401101e0f5831a8803047c17688f51bf90fde8ae83c287cb2fe439e43ddad8e4a921ebc2111c3d0f2ec0b811703b653821e4c44b23310eee1dd923e8237046c128824d1a610f1637186f3326d0eee26892490c7222ba1d9c0b522f50eb62d4967c873f368c096437f8b8e17dc81d8658841b083486c8b6686eb1c7c9e1437387de11921b5d4f7226d0d8638f90d510d6502a16fc5650cf20b7cc8f84dd2a9217aa1a9cb75242d0d0637d8d1e85a71bec1ab95fd070a57ecacf81cb31d61d52157c7231465078e3158b1481c31bec2ac84eb083e11bc3af80350b1e078c36683410eae1d4caa285bd052e499c18282d32f7218f47548f971f963f54c8a80e10966001427182af235e20c21a0c1e30ab213ac3af8341285e0d4c07182fd05fe19c4c3c94eb30fd0d4e0f186d70ab213ac2bd8369006a2ed41a0875f285e49bc5138ced0896122cc3043418ab213ac1b481e30d9a1b5c115851f0b4a5ee431e834106660c145b099511da64fb4338947b11050d066fe8e651dee04e409641e38ab213ac1a9873917921cd41b4875f006a0dac0f195850a3e4fccaa2861b03aa0ec42af857b194e0f841f8836123860d04c8a98dd22fe50a422a86650c2e0dcc437887906c60c341c2884f1016059c08884ff072e14c455a43618ab21ce45e492f103e60e2cc9a434186d6078c1a993f30762156427587390a3e329c1f895450af61d7c39a8bc906d200d491591c3322a63741b98751070a0d84711823106810dce851832f0ca208aa1b5c55909d61d7c1a98735326e1ce45e48369083e163cbdc863d06d60dcc1f083751c2a38246fe84b10666530c1cf83b129f637bc7018dcf06fe03bcc68437f88de123470780db00da2eba1bad7db22fe50a4051942086e713acc71436b8e6a1ce41af909900250d4e1a998c086cb04e408b435386a613ac2ac875f06ca15ecbdc863d0eae16f48bb8ca086cb1564275873117920d4c1b2836906d61cc43af97b90c7a303c650833306f607dc0f78c45045a316c09f811686d71d7c06597b90c7a328419993e306f653ec2d2935086d31d7c2be8e2923e90d9627585590ebe16dc2bd863d24450d4e37198c08683377412782491ba10cf62fb923f281d0cee1638e308647311c61f86a518690a76c9c911483571c8c0d5427d82fa047a11ac62f2d1907760ee898f133e077c4d141dd940e29b450141d79c5e04ec6e2418993c62712097c5650e3e04bc599812f08de137444b867f0cfa163c39f81890b064ea4296823503b607740eb827d0b16072c0e78c2d1656308213ec4cd09a2331465b806d07961e6a11ac73f0b1e0624097846f275213740b687e118790626097846f09ba225c33f867d0cf2163c2b28ccd09e6107c0c48c430b32) (q (ReplayFast.packedGroup 6 0x346c01295872146512c3258653315d00963ae86f300ce01b40358d531a361b8c84b97a3043e3c646c397df1ad664dc1868d7d05de343428c8a691ac10006371806d00ce01ac0008025009e029402a8d531a36027cac3940f2e520a5c087874e813f054400080551a36019c036806b1aa6013c04f8d752e2e0eaa04fc06d00aa019c000809f1b16009402780a501fa361a04fc00100ce01b402a804f1a36587c6ba8151004a05ac68680a51b0e027c28c8d7d1b0a4b346bc81fb03622eca0fdc06700da01ac9ad8d528363019c036806b1aa6182c2fb8d451b12174c69c9381049635820a8c025009e000402a80a5163a019c03680c91a3605ac6868d872b0235d40a884d304c635f20a8c06d00ce361c07e8d8a80ab013c01286e300aa03240639639099e0e3c0d8815126b2539c32b95da80ab0294027802500021b8c02a9489036207ec37996992b0e0a5cc9841fb86be52240fd806700d6587c6a7828f281a44fc107428f80d6019ca44816b1a0a356481d8d5104c7146404f420fa1a600bc080913b268611b20fdc2c723bd06c60009489014a013c1af940f036245448ef41b180ce00040358d5d014a503c6ac804f004a03f46a740558dee029402780250caa503c371805525ee05449ac94e72e9d0546052940f009e0094000806900ce348469180fd1a2d0156052804f0caa503c000835f00d2019c02a855d2e8e05446908d231a2e1d0449f415186be538c711800100ca06fc0a794cf006601348194055814a503c027802500021b8c033903b28a611b4c98802f02a205acb9481b1013e083c5f48d0f1afe35ec28b81fb00aa254a0fdc06d08be218c2c981fb12ce25fc23b8258841f027c03380fd1b06146468841b180ce35dc6b98d0b0a3225c44bb856312dd0546052940f009e0094000806900ce348469180fd1a2e0c1468a40fd8e82027c4c2856112fd0296012800100d2019c03580a50396074468d8d130caa428c2c140a5804a013c00096890149029e18290a2814b41843718d1b21a64d64a25802d0db61614033806d0192135426885c7014a24d2027c001009e01a4033806b02a24ca2027c00100d2019c0359329014e1b8c960800100ce01ac02783471a9a1c446ab404f84c6029c0278269281a0b1ca18404f82aa0004053835f0dc64b0433880fd11ba5d8caa1804f05b903f60328155152a03f42ae848308ba33da07ec67100ca23449f740a7804a000437180a701fa1bccb1c993104ce06c41a2948881fb029c01280010dc6019c03580fd041e099ca448d59052e0a3c37b9930851f0004033806b09865be46aa8d25051716440dd420f8002009405381b19de650c4328991681fb01a4033806b29ca4ca2053c00100ce01b403582671aa5029695782431a8900965ae8025000202940a981570cea0d7c032806d00ce01ac233941116be4fbc6a982cd1e0202ac1328a95055255441fc40a588ce346a012c35f0dc600943ae8492804b155c000835f00d2019c0358915014a00940d18d132e8e345c1478d1b00d2019c26e84692cfa3472052c06900d6105202ac98506ce2a8a012c67302ae155c00080552b62009436a96ef0cae029a012c0552b6202dc3718557060619cc0ab815300020d7c0328067014a5bbc2359839014e099432a803301fa4a9c027848b01da06c437a95130db60c1c6b68d271a1204f401288e6836319cc5139201036103f623580010aae19cc0538655016e1b8c181835f00ce4464c938b532cda523407e8a27323a06c60cb870d089618fa07ec6e30dea544c36d83071ada35c434e8d5e814f0d7c15382a5226e649a052c35f0002054c3398bd50aae01b403385090a8e35d46c3865926ba027c341806d00ce343428c8d7d1b0a52543058d89049a351204fc94f12ee0d9c4a2405582ae054c2ab800106be08040d391370ce60aa416282f480030d7c37180010eba124c049892f123a2494034806d0e424b5c36f88572bda2462000c09304de027c05280a700d201b4035805501fa00040fd895312ba25e45518667261a06c43f886b125c507ee034806d00ce01ac22f882908fe12744a640fd930a03f44b34001800262c202ac0010126155c02a81fb012601a40358b5d122a083c2118e971d560a2c14282cb2e962f32211c06900d613744b38941261a1fcc465925d12b1083e049820f09ba0a3e4b383671281083e1af86e300d201b40358eb31d2e0a3c142865529023a7c760869b1d4a1c3c75f41fba64a43e4b9740558002023404986e312ba199c5ae8557130a015438f895300ca01a40358aa3261a1fcc46596eb126a11ac2e38bcb00d201ac1328c290e4d01564a9806500d201b4615854f0a9a142c284855f08461aec5514001894a1cac3ae80550002054c0ab8087011a07ec32c865f04ca0054597400180aa12943ae817f030a024c137816d00d201b4033806b041e05ac000845f105211fc4a68967093b25044ad909f2619117e034806b0fda117c4a8897f261a251a22fc7ed109e01a4036806b0a6a14dc97d894a8003027c00080a5014e01a4036895312ba26144bc8aa30cce06c43708c3b183e43845ff420f80aa12943ae872b011a05540dac1fb0ff103f6034806d00ce25fc4bb847f10aa455202ac20f094a1d74a72808d0dc601542a38b2f0dee085a02ac1b5094a1d74107809300da019ca8580fd00aa) (ReplayFast.packedGroup 6 0x2bfa010c0571606015450b8021023a4054578411d96062b9400988a110e218d433a809306be4bcc57f86c10cca175a010cb0300ae2ad468090a91156202c08e805700421d7c5818055142e13ac68090a9156a18d4c948a5b0df62d0202acab505ce340485488ab1016015202bcb0300ae04b40db8d01215222845788871107a082c50b940115c9082e62997e31c1506de31a81bb0e0e229c454877510d206ac05186fb27c60dec2af848509fa165c26b8a1703aa64a20d5ca5b08f62bfa02bcad7160618d438388a910d2229c3ba89270df653ec02b867703d23404c6298fb14b502a606080a903f62ad2054caff0c5e1994173839115ca1b840db8639160206ac518985b15425cf456b9699142e611c054851f0ab203720dbcaff07222b94370875d0de6561409681b703c2082c55082d30413578c5dd41fb86f6500c198863903a31d74379875713b2603cb7b41b185c60b9c53541ab9c1659ac55a4197843a2f6a0c6c66903be56da0c5c18b04ea09dc63e418b989609cc62641859e3a47fc13a8f2082ff59dc08f417b82f609241298f6a82f73d347d04179a40e44da0a8c6352fb5046e08d95991f31046e34c989481fb3f542f28fbc814b28dc31e407983c22b9a036c4c731dd01ae370872680d30b8c596406795be287c03c8a62804b4a845b640018002009445080a0804b01b4033891900d223c4012892e80cf01ac3f280a500ce09fc481406b8fca0294033806b01f901b6036892e81fb0854486406d905601b448e40a5800203f4050406d80da019c335931280d32144034806d014903f648a88a1125e002c012d859122100060d58915004a000448140a5814a2492000c00100ce01ac17282150fd2201c02ac09f0739000600088f2804b01a403680550f7a213c052802480ab0154000806900ce23cc0bc817b03b22382052d2d70a6e14144b44025804a249204fc1d902590096012893f127200040d5803511e624540dd92db03be1f0c40492e725b61f1443695870abe5d7a012c02500ab06ac48a402580d201ac02a802525b61ef43f6930d0f8220b43e2871f00da019c23f806512be23c44a440658dbe52a2012c0550e3e00040368067004a23c447d820911fd0096000805511ee009447e87f316b501560d589150ce61c7c49c805506ae23c4032895d130219ac36f806d00ce226c416848107d22b9a032c5532aed0156488806900d64c343f7880306ce4492012c001035601a403588f7261a23e2000c9390356126407e80250dc61bdc17d809f00ca0004a2081508003027c012818b068e09ec48a800106b21b8c036806700aa35ac6ba80a51a56060c39e87111b09029603680670309015604f802503160d1c13d811b04d203f448a800106b21b8c036818d02fe1cf43ae81ad2a1601547d38eef07263e3a02ac0670e221c3c8b5853b00aa368c18880a480ab01ac467811700aa2694812418b813e009417d806900da541c0c58d1b1d460c2c8b58e8b048e3a120c5c0650dc6009417d86f7288203f404f81518cae2412032c27b0236009404f826905f61bdc07e800106b21b8c0328019005e0554ab595fd0706160c0aa806500d201b4b19872d0aba0544c9880cb1b66346c75b80e313ce04fc73e415182aa006405b96f92892067208dc001004a027c13580fd02364284134891500da019c0a88d1b068e40a46ba8d2b030b0e4c1778d6082a301a4036818522c23a741278e848237009404f82fb0dee03f437194410cae5774b7d850c813f009417d86f701fa00041ac86e300ce01ac1a8959b0696027c185811b063e62946ab87110e264b04c98903b28ae065a08dc001045a00941ac82fb0696000407e809f061a566c1a8806700d6046c6828d3302a24d541278d4a82a3019c001806b06ca349208dc18d02fe1b8c13d873d0e220e7a04fc2fb06b20d44c8286f70dc601b4033806b1ef63534a20954102fe3dfc08d808f222e027a08dc06b00da3dec0338d4d009e027e04f81ba81fb00940ac800106b21b8c37b82fb1ce603f41a8830b04d65a1c85086e300d201b403380a50e1e5204177864f2a21029678680a5023503f617d835900ca01a403680670aae5e2c0ac838307023a8c68a835108d22dcc135865721ea49b2012c915004a0004034806b122224fc98683670fde200c1ca972105c2242c0f088ce814b0b048b0409f9cee3df202ac8cf05ca2362027c487263d00960129639009e0154ac3940f2a5219541c68065019601a403594891d1e039418597b280ab013c012800100d201ac02a9489013e029473a80e32e8a33b2052c06b00d23a44034806b05de3a341c982e3120d027e0128001009e01543a8806b00d23a6404f827b0cb5027e034806b0b8e173c49a8a271d2617a4b928e8680ab58e437986e30caa428c0e899252f45013e01286f300021b8c0278655281e428c78c97a2809f009402a8ce70de61b8c033806b2b0e503c0e494e71a9a0c1432886da804b1d7400086e3004a013c04f800100d201b40358e950596029413d8220814b01b4034806b1d2a000404f9097043e40ac74586851d463ad449a875d0de61b8c034806d326e1c4c75885e51d71027e000802500d201b403590a3013e3a54815983b0c96194c7458213197a3a141228e9c813f000401280558eba1b8c027c18b031a127a012c6f30dc601b4033806b1aa6))) (q (ReplayFast.packedGroup 6 0x7de3338aa50e465d920b3c723014202e445040a5814a1c8c54e40a58142228436e886b0cce19945cc405789be121202ac055014a0d7c02b855b27e1015e5189603006a015c44140a5802a124202ac0a30142228401a86dd00aa21ac3908afe80ab015431a80a111421d7c01a86dd014a19dca27838528d5029600a88a1114e1dd436e873f10d641bc390802107ce1aa45418ab080ab1d7c01a86fb014222845188055014a1d5c2af885103ee199c5088a9b15aa5dac56b40a5802a00d405088a1146201540b388ab10160d8c05281d503ee0e5cc65416792c207da052c0350142228441e8a310ebe1bec0b380551106029427880e70dfe047c29386332c99029644180b7006a0154318875f0df619cc37f9551291a11b4c29863d014902a66d7935306fa264a02ad3ed0ce6220c04584ef0406005401a80a11156202c450883d0c6a1bfc106836312420154277875f285e02a42934055806a1d7c31a801527da220c277808b0df60284450883d1156202c33982032c0602d482c83cf041a0d8c3aa87570caa194449080b716f60a9402a873500a208ac5c9966e841b0f8410a81d5286a083210ac3e109de08341ca82d531a908365588b3f0a1d07de36e946a83e3156c18141ef80422a3c5a88a4709be0b94a5b41eb8e4215843d592b11e4907161f98185842a366a044d7e301110536333876c828f3c740c28d371abd02260a58089029a5ee41bd81c5002a1d841de8ca1020e1bec0a3842d26c5071600a835b020f08b4083414d829618f2044c14b0c7a53ec34593e3075a1a3434593e3038a2dcc1d883b503d60534c70808903ee63420a6c22d27a25544a7b814d0ce6115c019805108a507ae346868b27c607145b986fb07620ed43b085a5011208b49e8955129ee19cc22b803300a20296b5d98e281131a34345814b27c607145b997b907620ed400a823901863d046778f0d27720b22021c75709aa1d52012d4f714750056012835d014a1d8437d951706f64f8ca7d801527ce07d4a12800b2c0607bc6d280432c290056012835d01120054014801708364fc200ac089004a4f8c10681eb29f607c400a9517014a1bfc617868f281a18f451d84f9029a5544a4684532106638a106c089004a53ec9f1837b2a2e1bec1ae80a50ec24f9418d81ef20ee072ca168a3b29ee44dc17b831281130284454886927c6157c01294fb06f6545c37d835d014a1d84b0a800b0aba06ec9f8820d063607bc021c55d06ba466c02187770112452c672420d83aa165a012d7e30dfe18f4012820d04660284451800b014a1cfc20f80210dba08ec16997e084774f8c05298c3039e1bec3b0837b266e11bc2af81670c6a1bfc1c8835b0782047c29282731cde386c784828512363642119d7e30151083605088a1014a1cfc012841f00421c8405cc6dd13ba21aa012c02529f500fe051912e804b5f8cbd0803f004a18c405c814daaa2517c92898e2817313248f24025807e5f8c37f823b004a0d6cbd0867501720ed46509445077102e60128675007e0d6cbab80b9209613240759567029a3fc205cc03f2fc65e8406086ff27c6275c2d28528807f0834012868b017218c401f93d11b4900fe012835b0ec200fa05cc68b004a19cc10680b90ec20d6c1198da5007d08ce1ad8029002e106c5e4420d81725f8cbd080c10dfe4e24b018ff881731d84012835b017207be163990a8173132401281ef004a0d6cad193eb056d0096bd0863527c6083405c8233004a55e41168f0907963d0a15bd3e306f61d8401283c084670834bd086ff0466007472a80c084670304bd095172fc6105c37f820d1ff102e610680a50172630a106d7e32f420834014801704664f14c70420dafc6580ca7d97a101825854a63820d0d1a139a0f7c37b2c0607bc06593eb2f324f720f2cda505d60792139c6351fba39bc76197111f1203ec551812d056e13f48b641e58afa3fc2052c0350dfe079431a82730aaa2d8429280a519a909cea7d837b03ca0d6c13993e30b0215fc01a86ff0ec218c4aa893d11b4a0f04012948d0a4a46643f183c883cb002cb0a93e30b0253ec1db98d103ca0f8405180a1114220f431a86dd10d641bc39186bf0a1e2c9a1dbc07100e649921d5c76128b5098e1318da484e7155c1ae93e30b0215fc1d582730ec219cc9ee954f31a2336c3aa4273a7c609ccb0a43aba7c609cc1d586732c290eae9f1876103e209cc1d5831b0ea2155c01a99070d92196467396e72c290eae175961484e7155c1ae85810afe00d43b0827308ce19c4904868d052e27c4065960d01120eda1c9c0d3142204545694365b2125c1a18fc6fb071a463c3ab41f988c228ca04dc3592aed01f633c861d0b8a199404d81f900f90c4e3ab93372dd10b861c691cd18210b4e33284648557028445086350dba21ac7198721160903e63fe82aa8003000407c42cb80024642160c0012dbd0aae0008798852f13543a8885e851f0b8c1738a7484ff199436f939084f704b45a481d9148109d62bd8bb484e7301481f4263a7a20aaa125cb592dc62d12110c313235506de39f81b6843f07240e59586842b1c4c475420f81563f9a105cb050042107c08e41b795ca00841f386650c5a107c7f993b0823b500cbf1863e8153047c0704057816a02dc5c6405599f618c2010cb0501522b1c581863500422b5c5818ae51636) (q (ReplayFast.packedGroup 6 0x50240938aff050b0cbc16194ac83f35a849a18c4104b204f46124135826a04b20bfc7330e6a6054ba0413582fe04d2055c0ab025a047c39987350e521cc40fc8bef07ca04f410ac31117d907e609d813f03f230da055c12d023e1b8c10a80ab0a4a310409f8c08842b1b1c36686e31b3e457c19940ab80461ccc394811f0156170421f85bd31461b8c39881cf22f204d4016801904620ccc14282c709aa47246d280e519d628ecbed8214850b1b2436386e32a5502ae01187330d921b1c39486e3088e16ec6d181cf015654b212cc7330e6a5144b17417f986e1ccc39a87290e6208e409f81c707ca03fc0bf4135986e1ccc39a87290e6208e409f915b07c90116371804480471b8c09a916504b2008a13cc1f52e1104d60118259026a008c31a8c4504f20c4409b8c7929ee091c62d41358046015420f82d50e661cd43948731227e02d412c83a50c6a02846548c45114e1dd409a811f181e50a481a8285039e33743a09564850b0b6461341358c6a31143998735026a59dc0e38279984e097609e812c826b18d4622913f004a53dc0a78135285a316c613813d022d096631a8ca0816b031c06286c70d9a0962011c6c70d9a008c06280c7227e02d412cc3b50752627c194423b98621ccc39a813f04f22fc40e3813502fd02d601180b504431b8c9a040b58dc604b439987350e521cc4622813d184e071c09a9677023e5f6c60740238dc602d439987290046030c12c80cb05ea08eca8b825d2f720b241108cdd056e16f4313425d8e661ca437184132b8213241b78c9084771b8c12e40238dc602d4011825905ea08ec12ec3b52682328211dc0230476096637182c305d20ccc12c423b8dc604b405a87330e6a032c11d913129ee44dcba0813704b65f6c139423b8e661ca43718c5b18ae5ee4292841306de5702011c023016b1b8c05a80b3016e03a4072823b05d60a1412e812d018630c4179c279027e456c5f8425d8e661cc451d825d05e6045c31a87330e6a1ca43988c45027e04f46078987184d0bce31a8c5a847703a4059812d0dc60ccc61b813f0472456ca3e40238d921b1c371919b235a0bc411d80232f71088606380b701921b2439880ab04410b26364873130310ade36486c70d9a1b2c234956e850b4f446d2822c84f304fc09e8bed06d6305a11cc239183909ce09e8bee84d305445f7425b8dc6309c0a88bec84b31b1c366918083ff03a40ff423b8dc609e211cc13d186d08ce37197b8844343f432c421581862fc20fcc31118290496130972b23bd02e6017957d0f19026e08a98d680b35ea4561809b155a0c5c56580b9158a199409680590dc6096c96a9099141d026e56180b9013615642a98ac70a062b0412d95cf1595026e1738ac5158604b404d8a0f280250cc598409b862e02e45618ac50dde0e4402c809b15325d4ca2391472c1215ac4018677158e20f40928acd15962244c318ac081831594a5d40b9837603045688ac3042a088456581f916de2b1c2b185030172096c02c85030cca08cc54c85630f56123c12c423386ce158c12c831908aa19dc95d40b983f22b1c5658b6f062e2ab45049403153202e4332941f02ee283a10acacb03f22dbc02c83171586294c563866d0ac608545568a0928062a6405c87ab028a532c50742158ac62b2c336825b2ba6219485d82148443049456641f9818207e210ac001158907e610a81f91596096c0dd8aad03be08320fcc215062e282456881bb03f22a6210acacb16de016418b86e315a2283c10a8765320d0856332825b155a05c454c8e7306c608545ae8a5281730fcc11084f301725bb2106c20d2565085636f866d26e908369088802824b5ea418e812483f304bc562412583f2049418b81f90c520d6c3b286790dda2dbc198836083f3096c565840b14a507deb489038824b2ab44e68363305a5d4a02cc1250ce20162092c125062e29f4568405980b22ab4173867314a60164556825b16de07dc3d48b6f1596294c560812505f60c5c37b87390cc61b8c12d834b069a095c134864d02860d2427f94ff141e39cc1798ac683ef2b2c3178b6f00b22ab412d81f70e82598a0fbcb6f00b22c8455641258ce6294c06081251596096c54c8ad11ee219c4401936915810496556805981822b4456583170ce60cc412d92111186049402c811f166a08b4c7a8dd6824b2dbc18b87370e720494a01861b06621cac331825b037607e45604059862e0cc4a3b8ac506c642ac02c4167810e0234c1682fb2ac24c2c7138155216d02e6b1e81ba814b147c06080a380c204b202ac055002a029405180b92efe2ae4c648b0e81731bfc31a8015002601540dd80a50dba19940508a310d6a228445480b907c24844a358869212a1c8c26b8a9728fe282a05cc631044a028405c88a08147028c0608167014222a44348055014a00540dd81f71562562c50941f78142504c4504167814222a4434805501460304052801503765dfcac440a3814a028c318822d0142228405280a30c62089451880b982ce1c9405c4167977a07dc56d40a38142228420f873f146e008439086dd014621aa052c0150dfe02945188012814b028445080a5153a1c8c9088ae8814b029405088a10dba059c169886b0e462a9423d8a4e82cf01540dd86710c6a059c35f86b901461c0a0b3c6352af5029605281671535029605286351636) (ReplayFast.packedGroup 6 0x31b42fb869d18f501de90695c3291a31b463780932346048c40f809717e5011602780090046009400786e3191631f4630824d192e191403b80451909025e3c1970280ef177c0048077190e1fd4098881c80ef002404b404f8046003c00486e3009e08b4109916b04de08c40288077191631845f18c85049a4a942178c972d8e01646438097887e323a03bc04f042608c4028822d04de45ac0128023001e1b8c129824918e22f7c6358c79254a1914b638c6d0d3a17dc21f8cd8809f008c014c029049e09246244029801231341238c60804b008c00486e30c7a5ee4056402380121b8c011863d2f724ee464b802500121cd4398821101a9008e11080ab012e01dc011800f009e00a204bc00f0dc6107c3229824809f08b402785f90049013e02c822d0d921b1c3078445009e1a7466c40298dc602ac03b822d004608842ef800f016a17e43228029083e025c65c40b5b04a113402c40ab8046088400785ff0c16333c34e8cde80ef008c110800f00ee32e466085f90d3a330a03bc0230442003c03b85f9304a016422691d3004901de13780230bbe003c36486c70dc6183c322841f00ee025c0558cb50fea205c3c392a5049e2fac1eb8c5c81571a740114097801260746688cad05660b2c64e830b062232940dc8c2280ef474c014804f849e3152014c69d049e3172011c2210bbe003c0048c97191617fc2fc80db190e3264214802917c631fc18583111906306c15f81b9059623040118c848053002464b8c8b0052313421480590e661cd4371873100ee0aa400980c3147612ac022c445191d00a600486e323a60f5c1168c8517c609bc1ee4023ab86322200ec61d03c5003e04b80290dc653bc01482ed0c36008c00486c90d8e1b3439a87290dc61cc4365843b088202ac05c80d909920b4405a800f05520a84073821901965f9432a82672ade0f7c00e804f09d616cc09083c1008a05ac09a8631201a09ec13441358e66096467e40458e62002439a82a905da01140e9808d029e00ca090c0090e6a1cc401180ab00520bb415480e723f604b41858238808b186c371900d02a2011412d400f887602ac007902b0dc603de0058012809f1b8caeb401d8012094c64a400f887602ac06c82d1099200a417680230e661cd4398812124b204d407b80e7001e4c9402780cb0b66007487a8153314d04d601486350dc6634c01441218052008c00486e300aa030c1298c4c81ef00240c58be317ba09c45f040d9887600a430d86c90d8e1b8c30797b88173168421d80290c3602d4bf284c70e661b2c9d480cf0b0502d61198028815700a430d86c90d8e02d2022c273025900a60148097088e0112014c02300121b8c3228028812f008c62b8009049e323a022c023001200a664b8025849e316a011c025008a186c01186c90d8e02ac05c8029012e18549648214812f08cc0224029808a02ac014861b012e113a05cc2ed0c36002436486c70e521b8cbdc81512b821854264830b04820cccb068407019502d630a8232812f049c096813b027a02d404b811e816b1b8c5f785b30a49025e31a82ed0c361ccc36486c70d9a1b8c964913702f21854197810105762c5496184c9012e489a055c0450052002421d8253191d01160148045087a10ec66a40458052107c01187330e6a1ca439880ab089e02d46078045184e0c4405c40d5aa7208b205cc009015b02b464b40b58012325c96480ad849231e2022c009192e0364660813b2e061dec83d8cdd0b420112055c029083e008c00486c90d8e1b3439a87290dc6111c9e894f70c7a177c0558127066644dc05680b507ee0f0430c8cf506ee0de414b9505235102d636386cd074e61145b640ad9976302409d988319a502ae0118029088e3094004831118e60924647402980b2604c01484c52aa241c2012c05100121cd4398822d2aa208c41fd849708ad008e3718023194219142238c9e804700241298c7e801302b4004802301da131427b80ad0012418c39987312b9a00440cf4023801202b483187330e62008c01295cc8047008c00483f3015502b6004981300121b8c955800900b21b8c2158527197502ae00480590dc6149c657843119a900a6090842b195500968b784a08047604c004c009002e01cc014806f27b24f12004c7330d8e1b3439a87290dc61cc405580e90046047c05680b5076a0ea41f2832706525f6c16191b1026e00b40128009048502b60749184804702ac01180ad02da03a4371913f066608048e38ca301722f9cc0a8c51048e44d400240b98dc60ccc64f858f083e10fc22384450b4a64b464e80d5193502b637183b504f102ae055817f015a04b4618823b05e502b601180ab0dc604d419980ad018603dc09681f9017103de371863d0d9a1ca4a8b94fb04c617e418f40b9804602ac37180c3066603dcc37863d05d20bac0bf861b05aa1ccc36486cd0e6a1cc43658aed15be572444598550d52341c44e81bb0cee004432c98e9295a068c05c87ea81ef1b8c58840ad8dc605b40bf81350142227c42388a110a220f41998a3b00aa04b41d283910e661b1c36687350e521cc436581f909121b9c15b8229015a6044280912d0376628cc7480f70abe1474a048127050a296a15bc6e70142227c42388a110a220f41c8816d0e661b1c36687350e521cc43658af515d2140489681bb314663a407b855f0a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc3b18207043509ee37990a30bde17e410497fc840f0c1449041a98ce6038c044828502220a7c15582a28223038c044867509de0a1410140e38112038c28f805901120a7c01a801b0de604442d985a503e6347ca0782070caa06a445698fd29223a842978fc308523eda088c089006a1bcc07785a11a3e09ec389811084f75f7c21c983328e90446456810986163c32071c4ef31aa33ec73d4089854a022439b873b0542156c2ac96190576580c07182bd0af6503c4ed827a81c70a94b0c80890576580c39b85590e760a842ad82b30de6038c041811f0222428c14681370212042c32980b8851b02242ac855b054a038c08f80d39b46034a088c5b9209a00d4379820702220c348264111860a0a3408842bd81962de4b4742bb8de6039c2cf8d1f281e1324c6d42b3ad8a487c1f98dab05575b1402c908b006a0dfc77042a5811215642d582a50a3e016437987631e620712152c0890b3a5f7a044d6190112022c4414089854a292428f86f30ec60acc1b480890b7a15ec1f98059030a60ac37981b905565cfc38985ff28e90ade3b1973e85571bcc15585f72f1a3c32044c0892fdd0ace28f85a101ce62a427b42ab80b218fc7988d9a854b1d8c0f896190ec6430c15280e711050a96bf685c0850b1d8c142805906420a7c151d3b91c910a5e39b98f0850b107c13d857b245a413414285c70d0a428c1859592850b422c20f863e84f72784a0742798d3a556a139d6c515ed09c601a801a8013002490d41f1801207c2134c0090605098e00497b484b70024b2941118012044212cc0092c1509560049378849300247fb423b8012645211cc009291508de00483fc84670024151422b80126392111c009217d088600498c084370024c4342178012510210ac0092411084e00483148417002484c4209801208aa100c00916c107e600482bc83df002496041e980124eba0f1c0092695074e0049290837b00241d041b9801247b20dbc009223906c6004860c835f002487141ab8012585a0cfc00923f9062e00495b482ff0024bd6417980123c8a0b5c00921d50576004924a82a30024a92414980125bea09ac00929d904c60049030824700249774121801241d208cc009043503e600483d881b700249a740d9801248ba06ac00907a503460048216817f002439e40b980121b6a05ac6df274102b68ba8a0a815706ec50f8aa91ec62be2051c30729e5025e930928080fb5734262961c80ef155400d406580125b72012c57902ba0d92011c8eb00b1006e00d80218146016200dc06515fe006c28f90c300465b145a7841f0042009478a8a4914d5019657f80d1083e008439f9635083e0084011801b00ca2d1c198908f2eb62bda032c023156a107c010801b0662423c5728065275606ea032c6791601008e57f81b7160a199401196971112405c03281bb2b7a2bc2032c00905ce006c0db8b050cca008cb4b88951016451c55080250ec64b0456b8a490cca008cb4b888b036e2c1438f936914b5008e00d81b7160a19e458080650c72008a032c01b036e2c1433c8b010cee18bc1738391004a0824524893d03762a84c918af080af059c779401b95fe006c0098057160601545828b0300fa0894332802506be028445387750c6a006c36e8ab5160222740b882671541015e58180a1114e1dd43ec88a110e218d400d8025002619cc02b8ab516021bf42e382e71db6199435782550cee177426b82370cb218641f088dd2075015e58190270141006e00d81ab1605006e00480252dba2c0c00d81e8808b136c02c4025808a009405f404f87ce0162022c04f008a340450b81d922c501160128ab500c2285c0ec805700b2011458196c5004a06c41ce880310e2382a02bc06100b2011458196c50042009402b8a431452291433286df0dda19e40328a2306ce4352032cb0300ae0114030805900425b145228a430c3a1d8c38f802914725cf451e4057804a011403080592d8a147c0108ab5160207643768679237e5b241b18aa106ae1bdc6b48223023101160128ab50376011450b8aa115e204bc01084df05ce52da022ca17008a015c582871f004a0bec0dd8a5b156a099c3398aff2b4a019202bcb050e3e00940dd8ab5031a1b84572404583760114027873f070a009402b81df00ee60b40f740778e7e008426f8385004a561c2af859910da202c1ce8a310361015e0db8a42809f009455a4045808a28c40228385066a1cfc01080a1115221a4012804f14d62a2cac58a04809f1cfc01086fb014222a443488a70eea18d4334804f00ae2d2a027c021014222ac40588a70eea18d480896552292586c25a84e1057e06bc07c836c808b028445188a10dba2c1438f804524224e9c546404581422284582871f008a22ac17d82ab0cc600949088b4d100a2f02022d211148500a60048148804b2bfc0128b030142228400a93d71609006e00a801b160900960128a0928060cc43b28a17154206ec578812f160a53ec1bd97f113b21252012c20b0e7e44f4011c05900c2035a00dc32d15e1003e26992328013013c0128023001e00a4022873100121cd4116953900360a94aa894f70bbe1b8cc0e8253049231c463c800518be191403b836b06662fcc09f813b18e630cc60c8445087e0e9c8bc8c6b18da31a463b84b10fea06f4ac64077883e31e42ef807718d660043bd88150fea) (q (ReplayFast.packedGroup 6 0x16213dc501040d055e0ab801a802b005458840ab802a02aa083c015020d019e00a806684eb005458a40c3802a030a029c01500a5099600a89d084c30054c11425b802a61ba11ec0152fb508ee00a95e68453005449d420f802a2ee2103c01515f1080e00a8b9a83cb005456f41c5802a2af20dbc015155106d600a8aec83530054539419f802a2efa0c2c01517a505a600a8bb082cb00545334129802a2c62092c01514c5038e00a8a1e81c30d1cac140dbadca006a069c2fb0171033e2ac821481930b8c1738a70814315640db409186ae0bac6d2837100ab057c1a7403f8172389c3fc83db06ae1fe4133818a802b005402a863516261c7c01f408b8ce60a8409482a680af036c11c4025811606ea00ac63500ae2c6c02b80150cca1c7c05095d11141005602a8015317a015c05088ab1016228431a80250cca2c9404882fb2ba203848658d2e8123015402b8635004a2c6c59e405780ae009456940578122032417d80e11b62199402a80a11142214443886350ce6002c985805716ba050c01d822500361154a8c85d88193199402a80a111421b74594886a8123009431882250c6a34bc05088a10dba39b2045d25d15a9013633a84a72ae6128201ac267001600d2012c0a11146038400a804d004a199469a81650352006c2aa8121011602442e38a370a165fea045c0e10242155433281650122006402a85552f7e496cbc892e92ff6033c95690c70d9e0324124832e804b156405088a110e218d407086750cca04941ab8025044a4f4414d85dd07c2034c25584ef1105009600a80e1024a0d5c02686650142228436e9835004a048407140258dba028445086650116156407086750122006417f81690a160094233979125d208e413092ad17020614bcd865c824b19942ac80e10cea067c0b280d282430994763404d802a028445088710c6a038433a835f012640cc33282250bae17742e183e1024a23745679281009a45ca00ac0150016028445086350cca38cc09040d38142228431a80d283531b74bf041858d9e1bec9fd41698dba0284450866502ca51aa048c6dd0142228404588a70eea18d433a8033012251ac2339733094e1b5426b97e711bd022e231946a804b006433a846724b6009482c808b2b65059605088a101c223c40b4801a82b71a747ca4121b0b22aaa070c4910cca038405088a10dba002c9e68a4e8223152400d40e181c219dc24886350142228433688710dba585411485d90b86237c071c15b0035038605088a70eea18d485a40d38dba21ac719973881a30f8c02c40b3a7ce11ca057c55d06ba0852053c0d104610296385801a8077055413381b50ff2197401d85c72f25027622b82a92a8653dcbb1403586ae577c8e7402b8cea1564090400f814a413484580a72c061bcc05790a3001e456c09b82090612006401785ef02ba03841fd400f801e430c05782ef2b0e029cb01802b022200d407185590b3e027484580ef016500d608880af2146422c86180350de6470c06985f90475034e82680af2146546c0694111815e428c826908b2c0600ac2ad80e32a3607cc059ce4921465a2c2fc80b281c702bc851904d014e00ac861800f006a1d8c2e0926b01c664ec076c1171e55038e7248da32e86098a069c02b1c9102be00790c3209a0c2c01582ef1c91029e826908b0de61d8c05780d3014e3cc2069c0af001e430c177904d00561d8c19083c5060e3922057c00f21860bbcb01802b0ec602a40578059064213c427480b31c91029e90f85f7014e06e2059d80f047a508a057d04d2116107c724830b060e09ec31f402b845a003e007802b014a413484580350ec602bc851940f0616167caa880b32ada19cc11b863f0512629c32e40af814a422c05786850c7d02be007802b27a202bc34694dc815f02bc052800f0992430c37987631a3e16ec39b873b27aa034c27898da81a7029484597df0c7d02be052800f005616a42d793d12569003e05780a50056422caa880b3001e503a059c763077502be05280a90056014411880350de6096a054cee108960162044c35f2e8100ae3b18089005602cc07480ed01ca02bc054855902f219d410180e32fea047c28f80590c6e18fc5c78137017b369c09640a9815e147c044802b01ca03b407480b701661bcc05e982b245a418c0dc9071249e00bcabe80a90ab64462054c03502ca034c38980a881a71a1415b40bd815e147c02c8089005603b40e240af811200ac07280ed01d202dc05980af06761bcc3b189c1285e02f419081112d76112c8ec943901a50446017907f01a704dc06940bdaa6a1d8ca1780bd305648b415540bd80b2292c3b1942f006a006c3908ee1210e5dccbe9813711d2368c4c98995114a265a015c089067600ac86182f48057022401587370e761674bc1940f017a031c87b40bd8e6e1cecbc1833b0de63fc489f80ca805700ac3798763017a031c2bd8043041e04442de83a306be4dda015c51f00b20cec0d48017005641c40f283f509ee06120f2c20105e906a619d86f30196079489f4111aa52503c3798d1f0ec602fc28f81110196116c45c91f48223503c3798d1f0ec6031c933836e81c70a1c141819e81131bcc044829f01c6044458e961901120a5c379829f01c604449108d1f13420af45c191f52db613da088c0350afa09d2071c1a909e2038c845904d0222) (ReplayFast.packedGroup 6 0x2be0af8fc28133056415182d4810326644f995a71395006600c802b002a09d404081251e2a04a2040d7b90c7a0064061822d024a0b8c0839683075e088200cc08104ea02bc00a827504b65ee4061933b0c7a21c4445822d024a0b8cb3d968301320062057c67729f619e40944099a27a5ee48cd8011025a030c0838ddb076a456c721408180ca54fc0454027939e2752008c011004244f411e401182261d9c0fa855b06ba5d3401383310ece156c0fa80110b7a044cba680650416126cbe8835d2406068404c98e928a204b46d380810029026629393b48103044c09f813b03ae174c7124019808a0792008c11303ea156c1ae81a10ece5d3400880e52c1a0f0c1d58081016e072c9f3800b061e0c14a25822305d6055a008c11303ea156c1ae81a12e9a01940e5876700220adc00582d9003202bc04c4011816601940fa876706ba0f0417881130ab606840e591ad0416058416382c32e9a0044a2882eb055606143678660830b044c1ae81a103960f048d682eb0556004419786d70cc1058637d9120804f0f0c05f80e50532009a0afcfc90a5e3a920a2c35902b20d4205dc61b21a25ee204fc3151f95021611d81850ac2067a033c0670156038c04f808481571c7c39082710251021604580bb0249020e40191490249019e0dd80e300ce022c0ef80ab036e020c042818d024902161c8812504521c7c390812900ee0c6c15f867102c2057c08882e50daa0a949378659059a09acc688ccb00660214253408381c606ec0ef808b024a079496c87c310124522033c1bb0722022c0928143028a1c84172831b03ca019c26e8083191a50ec5f2431b80ee0afc16a41458116049407181bb03be02ee0c595b68157038c0dd81df011604940c58723279a1c9c40187c501565c8409440ab8e460cd40dd81df031605a40f2839905ca53fc19b92d88117038c0c5808b003a06dc05581c5279a200c05d831b0e46062c1a0836319fe04b205dc01d00fe0794071808b036e1c8c05581c530d2213c2af80bb037609c40a29849040d0c6e59b81ba815701fc04581b7031602ac9e6886503ca00749f18271311e06ea055c01d045263ec04581b70e46062c458884f015501fe04581b70e460074071818b1162213c03f820100ee06d40a288cd26f501fe04581b7031601fc07193cd100606ec59b81c480ff007404581b70e46038c0c582290ab21d7c138802b038a081c282941f0abe1bec1a0960300fe0d8c2738a7a8633107c1f64317883e0faa031c41f00c501662128058862b10a402c4313885e0162184c43300b10c0e215805880c3018402c43018862016217bc4df00b10bce31b805885d714b42c642e98a5a143216cc52d21a5006e2a5801a85ab153400d42cb8a9e006a164c55100350afe233801a857b11a400d415382a6006a0afc15f00350aee2a0801a856f15d400d42b38b02006a155c54500350aa629c801a854f150c00d416182c2006a0acc15900350a96284801a8547155c00d42a18aa6006a0bac6390679059e17d817480df01bc0b3429b8eba0f1213cc6652d2d09960078bf484b3003c987406d80e201b211cc62f0e9508ce33298f882eb5cd40ba41ff823e65120f3c2ff04b105362e68372824360f49b740bb83be0532045ca310039015626e81ba803b062c094871f2a7e226c0ff80150ce6022c00e80590c5a079c0f28555054223c4233846327be135c026401d803a022c07186732a7e04a40c581ff024201540db8171038a0d6c11980ba803b062c094871f2a7e21ac445887d002a09d400e86ed0b8a19e4a4c966904f21aa2090c08b031604a438f953f10d6230c0ff822911e20484231946324b64ba42af823911aa09d2045c18b02521c7ca9f81ff01160a84233879309ae4d049ef408b83ca07fc5ae81b70ce654fc094871f0316226c416886b1006005404586770cf209d495d845504c2464c23e81bb0d3a01948a381c4811707fc5ae81b7025254fc045818b04c907fe151801b025254fc38f818b1162213c33981ff0cf209d414d92ba854719dc0ffc01b025254fc0c581fe854304a433b867930c609d2045c065037613740948897040d015666b8357025254fc38f818b0ce60154435823311860714103808b2c010a6e22a9591040d09960b881c483ff4c4410340bb817606ea0c5c665002905a60b48275002a06dc391840a82d309bc13281b70e46171ca6f861b2a7e030c0344091836e1c8c458884f202e19c4048801b0ac6572ca6580e28123024413a9549040d0246c318677012102ee0978206806f1a1437c8036812356f4103408b86c60d9cc1681b6810743940718067038a077c94c81ff2ce634b202ac3570ce6099c041949f1de65e0c0728b5d01160154b1198d1070e1d6c065405587120152045c0831de619cc1ab9783293e099c05d8e270122022a05dc1e505aa096c00a82670ce61b5c2e392df04ea00741b18a3f08d2197433b86a911162224ae49017272a05a2041ca3116ba0a8433980bb044a005413381e50cce0d5c97287f90cee11ac462948d00b20a6cad491df01063f840738301031617d4303844c8543089400a86d70b8e4b7c13a8363222204a214dc6730176099c3fc8e2701221da4091853f31610a3631680588513047c0fe977f2852372a143ceed0e263bfa142ca5f2cce2ae205acab1016a295a141c449084e))) (q (ReplayFast.packedGroup 6 0x418c5c78106804700ec09f8e5f1bee261c011915b018e55f4838403b801600ec778813f1cbe37dc07f913722b63ccc89f824f1f2100ee000800b023a070437b9451292e04dc104802f1f8e147c0fe96f92e8a64cc7c8803b1f7210fc20e860102363f2a01dc00100163f1c28f802f02425e2401d9610824300040168120823b002c0008ce91f8e147cba2993324763e4408e81218c72090caf2411d8002002c7e3851f32663e441298fca807700047e588ad0e5a0a8c2ae8717077e1bd47e480af02d200ec2f08fcc81ef35a400040f5801608b4244828f05de313a072c00b045a122414782ef1e55033e0058aaf004a2a6a050cc3d2b1d0116179866700890196096800b15620b9c598880315d209fc332862f30b21c7c9dd8a9d15de28c4c0840398cca526201bc6ed0dde2bda015c03702b1005672e8064802308b401c80cf1265002e0508001001600ac5698011004204b489e81bb002a2b849d5908f322100ae000802103f6000407a80e50042500c31c802b162d03d6000801101ca008489e81bb09ba1594c90950d10ca20f44488343161d03960008021227a06ec26e801115de64841a18aea80570004010913d03761374008992129822c4a00ac14b00010046571800b15aa00441f48af480230004010913d0376002c56a84dd2186500c0008445088e5bb2005c00102ee002c0088001025a44f40dd8af515d2286c04d81fb16250046072800b002214ec57a8ae914be2c4c17986690e3e0b8c7928015264100460058af5162600ac0dd82f700222c8cc89889681cb0474000401195ea286c0978aa480170004005812d023e44f40dd90c30cca0044050862f01ca076c08a8bfb1b8237f411c92a120e610fc22284471bea37cc6fb92d514b24b1c53b800300ee2dcc16b993915f50396000908f227a06ec50a8a1d2a9207ec51040a186620002008c0010016284c198800115c604b489e81bb211e2bac008933115dd00460fd800080170a3400090c30a461564050800f0022013c0058aee814329dc000400b8e3e199436f981114ae565c2e1800a80230004861852300021564008800f0ce2410c05080e51652604483340e58cca1454119884130165b2a071c0011e0a397c389813d1cd5022e04589f31666277a067c4890ac6605a060cf4106023cf204fc309013d016602c8ff4816702cc060830906023f942978eac81830c241808fea816728d41898120813f0c4c18a8fe28107027c0418fbe81570564a8340918002186c31481bb115a024457b8b1701822aea048c0010c3618bc45686f50e2e1cbc5898ab932362bd499a82db06c6238c552408b93e627f42b28af680d301a44f689f480d315ac034408386123ee203ccab100f2062203fc17d03f901a62b189e8808b0114a9b4067883a02a2032cdfb22b624ca00ec6b70c1d00667d980591f75004e06290c480171c7c0344001801604a438f81b50316081c00080e325aa04b2000c01306ba06d41038501001604a4a9f818b272620fc00080110ece033c0de8512800354fc005812903164e4c42582070dde06d428081bb00ca159400096a300cd00560088156801700740da953f0026062c0598761002a06dc1aa800b040e038c00c81bb03d6020a00ac0910029007600e801301660804a9f855d00fd020e03b821480cf3c9438f8128802706d400980e3038a1b84009818b0116019c092855f05ca068407282070a02059404195d1015603d40dd408380261b84045808281cb1b84045812500ce157c0c581290e3e574440180f7229205bc3d580e483431b8400980670abe062c10381a1205e06ea0d0c0ab1e4905960ef81bb02de3b5c138406b809e0682009c013016604a4035800b031654fc0f281a902c9079600980b3003901ae0e2800b036e06d47b8880b0e3e062c03541a982e206a2009c00b036e0714009818b0e4654fc45b884310d6200c0da81e5044a477408990c9040d07960f283e111ba135ca9f818b268254da0f2c0152682419a0ebc2bf094d001e33882bf0b8e001c32f867704ae0ce207bc1bb2a7e062c07181df00c900de08782e8803300dc00c40b381ee1c8c0f281b504f602ca0dec2610029068614693b081ef068407b81b6834328c40db4043a52e010c1df419f9c7a04ec6eb418daa720844b8c418587e6418cbcf83cd009901f603e84f282d32bdc2b58bd0813f0c0c04f416186fa04b20afc077057e12820abc2f70375048675f90030a5e3fea083cfb100b23ee2061c7af028102460838013066a04a436f818b018606ec04881b481871c8c00c85c70dbe04940c580c3268201a2083c125066a05a2072c271036a081c072801d00250396280818b00224af2059c1b52b9e0052042c2a3003501be17980450d5d019609481bb271a081a029c3e9045d00ee26791328017002c07b401f8dde4e74983963a801728c41ac800b00ca156c00f98b102b20554c1680e1068a19cc01d8053070201bc67b913b2cea42dcc2086fd00ae085c17440538ce6007c1ea8ef28017002c151815906b2099c67c8269069e01d415e833f0ed1002ec5881290286002c00a8085041e5d6c8948cd704e9002e00a8053001604a438f86df2bdd002e0a181290a6a1154339800b0075014e0a1812901660bec2b1820326f6215c46480530dfa171c01f40b384ce19cc049855d03de50343b481bd0241) (q (ReplayFast.packedGroup 6 0x58a20e9c00b2c410716a078000837b577400041b7aa8a00020dad587000106ce00591148357002c89d41a9915a00020d0d08b0001064ea0c8000831f002c940418b8016483a0c4c00b218d061e851800082fb414c00041778a3e00020b7c71500010596387800082bf1d7400041578ec600020a0c6f5000104f60058ab0820f002c55740e980162832071c00b071d033600582f48187002c0fe40bb80162aea050c00b157102560058abe80f718e4000406780160bba031c7130001017638d800080b71c6400040418016294201cc711000100360018039001a0dac05d8f11049a3d02006c001007200340018023025a017437b830706220c2cac28e531f3e3e6c09e87111dce047c0c9818f02fa06440b680bf258a358c74f950726da3dcc020805a80bb000400580390006008c37b830700ba018cb2780d503621144ab18711023e05e417740638002008c0018039025a017437b83110586114c22686050292002c001913705ea03a407182511c7e04f4765405d858648ec121405ba5923ca201cc001001a000c01187130c7200e402d8f9f0016469416181ab0486593c018806680b7000401187131ec900e600182470002008c389836b1e7d0036000800d0046094c1278f410e263cfa00fc5c7017100361b580038002025400580031c2a0bbc06140039c2a030c00580010072007c3ae800d30be5b1437a810704de3854176835323b60bd46e48003019a47e4023816d06be096403d987b0f1211643bf8062808f002cb4e401f8016000401c800d2d8a041c00f805b1c2a008c129805d1bd644fc2c58e13008e384438880a102670a8c097c35f02f2069c05f808d269100360058e15025e094c6f5913f00020034083803921a2162a097c001026600342af81071c2a0bb4379875d001e05046f58353025d050602d8e151806301c3508f25234e2b9a099ce1500460c441268de0801b041c00f8e15004600340998e170282055c70285e10c5e2f5a0abc1d3083905060008e150072384428f805d025f1164320400d8002016c0119587025e0c1414d800c8267041c70a903d018504be000830d2b0d041e0058e15234a030e1298dea8143002c0fe899b1b91016e0058e150072016c2c7805d1b922acc0f0862f13d501760058253326637aa02dc62f176e18a41398000808f15ac2b0862f179d00e60978000803f00e4023801f001604b455881e125ea21b4405972122922a74c168a56803f04b4023801f00720284591805d03aa166c432886d10a2202c0058ab32e42016a050c00b0072011c2c780c30a46028455985650b262194433883d1096041a050c0c306ce04ca02dc00b025a163c54f80a1142a07f402d4133825a4bd4436880b10ce212c4328851107a041c54f80a105ce2cc450a41078002008c38986ef0aca422473383e107fe1132080c00b20d1030e005812d0b1e1cfc01080c306ce078497a8f0310ca07f4b7c885123ce02847fe8565153d030e000800b0b1e1cfc5598565112e64847fe86771576004cad8863905ea3e8a050c2fb2a0e050c9e4815880b7076c08a8dc8808f0d8c01c8b23001604b44768ab2803f04b40058039003e0d8c2c78b23023e044c39f8ab315c64bd485888650546011c41e95ab020d007e005812d023e044c01c805b0ac642c42c98ab110da07844059721153a0bec1ac801f15c5016e096811f02da044c01c80470142016c02e80c3001615942c9886510da20f440590c915620b6c0f09149153a519c52b40c381e20d9c0f092f51cfe219c8c180c281e3002c559405d80162c8c77d81e11565016e00080230e22011c08f82a302da044c01c858f03aa06440c7859b017e21944338663107a1ebc0a0805d036603ec158805b0f6a2c8c3d3813280bb002c01c858f2df200e42c781d50b36219441e873f23ce3af400d856509fe1444571405b801600e42c796f90e7e1c7c07d82b10f6a43cc3d3878b286e159486491e7156233346c7805d00b6599c03d40a1801604b4023811f054605b408980390b1e1cfc7ed8ebb01420754b7c859b10ce1ebc0a080fb05621ed43d394370aca479c7fe40a180163aec91d811f1e060784050835f06b2066452890a1152e363479f833704ee3e149c1826c81433c0c08f816d2cee03c407f91431cd1011e08f82a3004600e42c78187008e040403f81532e82028479f8f03027a39a41888e36814300040118711017e198c050813d026e038c1288e3e80ff002c03f414b80164a6a05dc24704a23d9a01cc1bb0042000401c87630a3e0c8405d814b0ab6292c2db81d50abe0b9c0ab86ad161d055e17386652379052e000800b024a047c28f8763064202ec01c873f05ce052ca148b0f1bd619e4bc98e1682970b9c38f86650d5e04a6ae8888a8073002c0968ab12f8604a408f8a0d022a000401c812f85e6025470a40398002002c3b1851f06422aec55c80bb007104a60058ab90cca156c09680610002002c3b1851f064216dc55d80bb212104960328a12824319c40af411d801659e2085c6f70001041e00d82cb099a217a057c00100160bfc01686f704860cacb8596fe80770d7c1519676804704b401d810b19d2008c8318e4f020d008e0118ef1021633a47e38193023a169413e80af05a9047601d85231f8d042e0118ef10382514409b810b1f8e008c778803b0a4616942d6801b015e) (ReplayFast.packedGroup 6 0xa8c2b181ba80f3033402f8037022603f419e8019088e008c03c828b2eb5000602f80cd006e044c0ce80fd067a000477c813f0259000600c843f0c3a19dc33c80790002035c2f4828d056e46cc00240fd8e5a622206bc0191dee501422380228117022c06b867701fa370491d915b01fe0314146913704863b1207ec0190472525c0e082710d21035e06b82ab292e37fa06bcdc11df2056c8ad408b80f219e40dd812d03c203c49d5813c80f306ec06b81e1012900de08f80c3006e0bd46e0403780be047c045861d018640d45ec81bb006e01e477c8f7511260bbc18d839280f306ec03c82df04410206066801900be0f84222833d0e5a1cbc040898704b207fcaaf808b818645fc08e408180320334222833d0e5e1cb41f0805f0116593c1e88ce106c6020417c81d3005609fa040c6df018607fc1be86652abe0202045c08b063e03f417f9701081d03f608581e2811700640668445067a1cbc396872b0882042c081817d27e2022c1e7818d182603f20c6c33d02160fec02582b5049204320bec3e100be030c0ff837d031a1b7c0be418d80320334085844508020fc41f780fd9726078a045c10301fa00640668445067a1cbc39693f103a606341038d9f01162a4c0d680f681170064066844100460f8402f86df2eaa21cc38f808b0c3a60120c6c019019a111419e872d0e5e4fc439584410216162c065811124be476416c88e301c26132081c10b2e02040c0f140fd819a006422280fc82fb557c04540fd818a042c14682491bc902c619c8b6880bf2bd402f8019161e04041778b13037619e413b8ef880bf017c58985650375017e58981bb161e03340be8fbd080a100c00c80b1088e11140118fb5007a017c7e2965f0cf213744648fd7063221a411484cf244e203c7ca8fab0582165a042ce6328a21d0c27f85050109017e01e840308e20c6402f880e81632c3c066817d1f7a0cf407e8fd50e5600142f080b11fad05f600c853b087e289c2fe8437067a3f547e280231f6a1cac396847109422e945ce869f2ffd02ce05982d482b703140638692823b0cd46e040abaa0e02ac0a19552822f019c1169817050e3c8204ec35f0cea024c04e40f7845a045c1528f20808f030c6fe80471b810336291801880fb056c7eb405da9ee51d200cc0f70031016e2058adc803301740a0817d00b601ec395872d019a0474c4d802300fa0064b9391d31e69047602e817d00f60adc13d8023062a64ac0eb40cd80ba05f403d85f71f7603340fc83150045033602e817d0bf25c9a02ec21700ba3f3cad8801305de0334b6a82172b62004cc1f92950f2e073c139405d80ba2bdc10b81bb0aca2c5a058c1972e25017602e8fd1023a02c2095c32d0aca0a1a08ec217023a08a4b93411d842e4ee424a82d102160874095872b00b502c67e98301016219e408e872b0319047610b811d031b042c02d411d8e5e4ee4072811d27660632180c55f042e042c02d872b0e5e0c0c20e830100625544b92811d1f520392181c2b7098a5b52180c41d2aa25c3a02ec61b00b901ae332806a85df004c99341d786263eca086c32b064a0bec12640c1821e043405c405d82160172013c07703ad003600680270a460bba02cc059018106c618381b085df000c011800d05de0c041a4816f1c9e02a42ff836b0c360d1a180c00d00060c04181834b01510c0e001800d1c9d0c06013800d0a450166180805881833fb41818fde804f00340018e4f004600341a780630006047c1b580c1004e09447f6402780c2009c46e8116869f0034001834f1c9e02a40ab811f2afa156cb9185b6869f393c0ab836b028205bc30d80a90bfe0d1a1a6c6d903710d2eabe8418868f38dc1a343498046059401c8003001a55f47ff83011c723fa21a3c0231e82018c79f43458672045a1a1c07b2ef206bcb27844c812300e4134400b8016024203cc00b00f10a1e005965080030a1c00043418016473a05ac00b016902060058080850b002c142428980160a22007c00f00010cee19d8000867f002c69a40c98016032219ed78900010ce6005962a812f002c04b42e185c200020fbc1f700010cd60058a2a843f087c00041d183a20002199c00b3121092e005824a8663002c84d432d801629a2070c00b01c10c9e00593d28643002c8ca431f80165d1218ec00b324d05d60ba8000853b002c14e800085370a6c000430f8642000217ac00b08190bce526800085bb002c16e428f80160a3a0b9c00b02e5077600581dc835b002c0d640f381e6000206ec0dd00010bc6608800084cb0004005826485df002cca342ed80165cda175c00b2cd90b5e005992e859b002c29542c7801664ca161c00b23b50af60058bba852b002c14a42b780164692158d69900010aae005954a854b002cc9d4299b2720002146c00b227d09fe00596aa84fb603c000427b8016624a13bc00b323509d6005868284e75174000427180164d52135c00b20650986005983484b7002cbba4259801628b212bc00b26ed094e12c8000849b002cb7a423db15a000211dc00b238508e600595be8467002c6b7422f801660da114c00b2f25088e00592788443002c4e34217a09a0002108d5850001083e00596268417002cb8b420780165be2101d6ff0001080600596f083fb5b1400041fbad1600020fad66b000107aeb1c800083cb002cb1941db8016)))) (q (q (ReplayFast.packedGroup 6 0x50a439193468077006c50081dd2f8900de19d818e8013000414e8063001e516401d82f50002018c786829d021600dc0fd8009033a087c01582a3011208b2004c00f0216039c02484f90562002201bc001061a00da01dc10b0daa1b641708209006f22fc096402f801e148a015c00f02be00aa011c0010616098c0c3401b823e09bc00d8023025a019c1728bf7006e00bc0324037845a53846ea402f8cd20764ae89694804704b408f801b04de008c030800f012a07f405d8f150141008e00080c305ea372c03180672f89006e171826f00ce006ca1484090c5e08f415e401b84de08b200cd667037500561168e48802700040548063013e0162008c4cb018e02dc33891d6800304b40118019000206a400a807b0026006c6cf8011253d004e00c80010352005403d81d107160e3400981368047006400081a9002a01ec0e8838b071a003c1038b728033006400081a9002a111c0118445005e01cc03a982127a20c9c19f8faf028e2422017c02f13ba00ec0968037000206a400a807b03a20e2c1c2800f0e462a8c17381e1190206ac61c403b825a00dc00081a9002a01ec0e883630a76003c8e581e1037500de0838019000206a400a84470046003c02a402f800206a400a807b003207441c5838d001e111c222810b094607ac065802f252e07143388651219e08240618160805f00040d480150032111c22281208057010c0da401b800206a42f98226802b000400780cc8003000400c817700410046016810b02a25c940f3400b809e034456d400582f20fca000c0050002030c066807b023e04b4023800b027e3bda002c0cd025a0004002807b0056006ca288011002a0b1c03f812d02365d9a00dc00100f60cf4397872d005600bc00d81c104e9006e00c802b000201ec19e802f02020014008810b045e1cb43958ce10652006c74184111726304c35b92ba805f1cbc396810b2cee01e417f8328802301ec00c810b08763a0c194823928a200f2002c001021600dc264803b000a01ec19e80970e561cb42e3801105d643e427c820901ce4f1c07b80158016402a008c019006e00ec0028001099200ac27690a500f60cf4396872b0876025c29d8441005e076c26b810b0d120044b3b81d504720054111985d063605343908b93011e436c254893708aa51a40dd960f028e4d943328a868023000401b803b000a01ec19e872b09da27ec344872d012e076c264802b021601b40e3928d02a64084194814d172659d449b8010800b0004015802f0992042c00c84fb09e6622c9c585c701ce157410a867103ce0ad40d1970105b2001201dc0010e5e0d7c19e8067045a17e4a3a40378002008c01b872f06be0cf403d82f7022d00de015803b04060c9401b800100324a0c291803d80f601e419e403b806e0004015810b0bf208fc3058603067a020c22681e70e5a596cb809677250608c45ca8201058e3384164803d033e093c23a4037800200ac017803b018a06fc0e581c702a640840a7828d064a04d42fc860b067a020c2269701006e367c118803d80d23e541278f3680770004015810b007617bc2fc8209064900ee0158001007a08fc01d403d82160c943b8820880770cf43968001005600bc08582410c16180c041844d03ce04dcb8082d919c200dc5ca81112b6213542c4403780563384396810b00a2012c16e831d02fe03dc25e819f1b5a293c2448367046500be08588e280570004066807b067a1cb43978037007609d401e82fb2b7608fc01781af0c160d0c22681e507a200aa017c001019a01ec01b802f058e008c08d8fd8805f0004066807b067a1cac01780e12ff100be00080cd00f60cf4397872d007609d401e9677203e00ba01ec33d01c6062c12098712b7100ee00080cd00f60cf4117872f0e5a070c0e4967721ea0bfc80f8056806f0004066807b067a1cbc39680370662082c176818909f200ec06281cd03920be40d1942d2f9a0b541618010807701ec19e801901c6062c120952e806f0064066800100f60cf4117872f0e5a0e041c18b8b036609d494a85c700020bec0c7807b067a1cbc396810b01a6407cb3b803f02b2004600880f6805f171c0de401582160cac19482cf0499001615f84a88003000400a800529ee44dc20740058002089c00a80810216033400c805f005e111c21f8023000a30e47758ec91dda00f42ea812d078e392c1be8d9f02da052494f8d2708f248e43c491031026455c7928316800b017c0858001002a089c12e8e3d016204b46cf923b02924a7cc198247000900be72d825d08410056085831f00020434061822704864ee4016803105fa0ca405c82ed05d20512009c02d04860b0c02e4001a8a200dc0178001077e004c8bc917d014a02ba000c019019a514401b802f00f20cf42238001002a05a406d813700760a3408b80c92aa9005600c80cd28a200dc0178079067a111c011800115ee049c0408fb5002a021458b40798e5a1cbcb1780fc802b3bd400c80df0d3212d434e8fd51f2a10fc1468fbd002a3b32017c00128a200dc00c8101055608e494181c10046036c138816900f90006a2880370032022c0008101063e081c155928303822dcc016802f01b61074a7b80af048662e47798005022e12242b194928003044c01b808101fa0004177822900f23bac7728ef501ae0a3c173942d0495035e095835f046e) (q (ReplayFast.packedGroup 6 0x161f992cd27ee0042001c0010282084401680390146004c0ae83f3002e000c0f681f3000a010a001c0010282084401680131c9e028c12a800302ba012c1f980d50b5a08ec00d8a01009a51a40d5829e8007000c18483151c11011e03880750165010ea0a81ef317500fe95980f0807b05042e3861080770dac12d402d805a05040b781570e5e1cb439582c727b6030c18f803b007a096c049809d06d606940df8b8a807b00ec0a0816f02ae030c016872f05d61144229841104be5234a1c808d05b900ee0a0816f02ae0b5c01682c7018602741f98283040e0d34000814102de055c16b802d058e030c04e83f3050606c40bd403782863c7c0ac40318cd257da017c2e7027900b60a0816f02ae019c01682d7005e0184152402f9f3e0c247d0402d800205040b78157018608bc103831f0e56068401680a30572114422782eb01d6120c06a83f123aa052c5cb955d20566132016c14102de055c061802d028205bc0ab8207018608bc18f845305d603ac8ea814b251a050401786d92966541cb2e98ba805f00041168067005d00b60008067045a00b4017c1b11e1900b61168067005a0a94076402d828205bc397872d02ae593c12c843500ce378cbc68fa2804f1c7c035402380f6018200ac009206a02b408a836701d10026096802704ca03ac00782c703aa008c0048015001e06ec0178c75134e1b8401589dd295d00560168027001e0b1c011800902be05e400a4027804e00b401180091b46514401f8e4900020c340da94f722f100b600080270012003c061802d061a0e7a016c1b5030e00b4329803b22f2003c061802700120e7a016c1b5006e00ec0169795006100ee000802302160bfc109832e806f061c00780c3005a009c011810b0daa1b5c19792ad008e0bc4a7b801b0d1a191c32882cb0e760d040338a0103ba36fc6dd82451b7100c600780c3004e002439f812d024a0bd47718dcb1d023bf408a87b8805b008c08582fb070a03cc0c3832f0ca61a02013c11f04a600c40078009005a06ec08f81130342057c01d855d042a066401382d3006d009e33882bf0886009a01dc031001e00240dd81a10c3600ec3918aa515360bcc54e403b801200b453f812d0a76057c18781a10c360a1405a82f300b6295201bc12d0a761c84bf08285107e247c05a4031823e0ac40af82692afa0024016836b03360a5c085830f28720d7c162818f2d7602a2016c0090342393cabe815f005a02a40ba8192805b00240d0811f2476003c0af83b309e619c40bc813104da5fd431f402b89ba041a011c001001206841858187092a48ec000810b001206841858187092a04640da802304a6512c10e8219006200b400782e905760acc154865f0e72074a011c00106160c4408580090342061c24a8119036a16fc00780c31c3a47ac10e8219040a00c401682e900360aec32f867300ce07745008da91b7a36fc6ca8dc301f60cdc15687b6801300040318009006e00ec0158047001e148c2208043007a55f4b279439004664a40338f0c80570004007810b058e0a64786830b005500f60008063001200dc01d80470086094c0af810b007a00ac146821f1e1a0674bae83070046035436a82e907f600b481b848d310100f6000830b071600f4786873b0aba0b0c8ec987c8087003c061811f0085011e000815f02160c345c2802a80770004004800f006e018c01d82c7008e008c76f82f500760cec161800f058e019c004815f02f20d7c15191d92e02069a023c28d001e0b1c033815f02161b54b2782090266010e02194290c5e02f2021c0491b9e09446dc403b8002018c0048037001e148c220810b1e1a0c2c183802303f6061c0da80d52c9e0b4415382a905760acc01d82610196010c06180ef31aa058a021c35f03a500ee00080370012018c786800f0046593c36a803b04a6074c81587390cbd00f6000800f02be0c2c7868067058e04bc01e4037845a0024007815f0a46110401b83d1008619d4a7b82e900ee03640134043801200dc1e8948c807f003c163833b0586067201bc0510216029a017c13d15a6078495994b512f9002601b822d0002018c017803700ce0024226803f1e1900ee061811f007500de518800f006e0bd40008043005e00dc004806302be042caa8804705020a5422697f52d75011e000811f001e030c00480632f8a06eca148047046a0c8c9a380f10ac20482021c001005e00dc00480630085012600782f4808f003c0dd80ad28521c8c908886507260bd44be4043801e030c226803f007b0bd476f403780020024017806302be113401b803f1e1a09a4000800f058e0a341af815f02f2042c151802b060a00f40af810b2afa086cb5d403f80020c2cbc68186807b0004007810b056e0a3419d82c300564a5c0ce830530fa0714087822b053500de0008009005e018c226815f04d2057c0bc810b0e6e0a8c35b955130a65aea004c001005e018c007815f053a10ec01b8009023e00f40bc835f21f200fc1b58f0c807f000408f825302160c2c01181b500560414a2582a92ced00f6000923b006e018c8508f0d2fca09f2004c001006e0a74007815f00120c2c01181fb036a1b5401e825328960674073932509f240dc24d902b0cbd00f6000803700120c2c0da855f00460c1c14e8063001e16fc01d946505ea000401b829d00c6003cbe281bb015a) (ReplayFast.packedGroup 6 0x1ec0018b172e9221e4438880b111609e433b912506c650c46588aaa801b0014000800915de0fa45708013004201ec58b85c50cca003430d80112b2e2884112826a80271c84391807703d22aaa008c665000a0004005861b0dbe000c990820d09ae07540ef8012800f01ec00240038012028400380950e3e04f400286650006013c03d80bb02524cfa001c0a10cca00140038095000601ec05d9749111a4cfa001c0a10cca0014000800b0c36001c31f80030022222c03786af020e135c17b8013a85e06ea008c0050c3621c441e94f50d82143c09e40078142025400380bb0e3e04f4002807b00d5001e05082e30082199400480950e3e04b4008800d05c60b9c0208005000208dc003812d0bbe0014bad863f0abe004c0dd8563054600b2009c13d036e0a840298106802304f41af80f125aa03a2006c2e70129001e17380a0800b04b40088363000a001c092800d305a0052003c0090022001c0dd83630026007c09e801703c2006200fc0090022001c0dd80050026042c00f80950aca4eac37786770cf202ec2e3860f07fe399c4258867027e165a00fc0090022001c0dd801306c6078400c801f000e06ec2808011021615949d586ef06ce42ec33b867910ce2a9c42596a90a35007e0048aab0e460834589401985f602aa009c36315f603c4571836703c22a7c01b82fb2a0d00460048005000e06ec0089035024a045400f8a148023002400280070022004c0dd8019027a03c400fd12302724cd200cc71f03c24cd452c8df10dc22b8a009ca6515de025433486e101ea0062008c009000a001c0dd811306be004404a82e70026135c26e8ae10aba024c18e809c8023001c0dd801f09ae0044c9482c70139007e59188ed01e1004626e802b0e8e2b52006c01b1401001e085821100c1001601780070046001c006871f000a00bcc16801106c614ec112801d2222199405d82cd2395007658789cd014100360048b13003a163c004862f000a00bc58b8aef012a07841738d65001a2b8416380c3007637ba00ec005000e00bc00481bb162e2bbc0ab80291aca2b82002c00900c200140fe81bb03c2000c173800d0c5e2ba4589829115e90036017800706ae00246e78ee9023e0adc146817302ce0034c94808709ba007c56990af15c1001e004810b00c208440dd800503c2005c370801d007e2a7c57d880310021c8c1b390af107a405c51989cd0a22009457b86b90d86001a00ed0c9200a211200bcaef153a0b6c5714005821608440dd802f001202540168031000a05bc70d813d01e24eac00b867922fa02ec0018f12800b04f410881bb000a03c49d586770cf202ec33982690b8e4aec0bc801d054500c609e829101e100b60dd813d005a03a2017c0610012042c108802f027a03c402080950cd20a4a017c1bb03c200bc5778a6515f630348a4402f85ce06ec0f0802f1b6e2b8a017c71f0dc242e40188a58805b026c078402386ae0bec0ab801104ce4c2c11b94f72b365f4a00fc1590546068a00bc001000a1594803401383c20e6c97a40118ce600d2000c1650001002e0318000800b00e400040038006008c0964003800205040ea802d0072000c2d9829d0366088c11c8321037e00140f7855d0b8e09a410a867131760ccc18d816b271608b40c8843b0882028c15c84a9037602e4c1d845509fe00ba002c02d000616cc17540038006030c00882a30e4200142ae8a7f03aa002429d80130376002c9fa85630a064efca57824a80270004001800500220c7c9d180c3045a060c17d81092a0d0046001800501860504008873906b2007c43b800100060c7c00293a3002200240618359032a064400f80a3040e41940d781bb09fe1ce415c826d24b211541888017030208b40ea801307c2479c017831b14fe4efc005402f9ede01a42b18561097a2a2200fc00100060c7c00293a3045a3c3400180c3002200141ac87392056182cbfc4011800200b401c80bf00020504008801f060e03e406a8013889a004a00fc5c9005a000c0a086150822148a008c00100060014116831f27463c34000823f0622198c00180c3041e0c7c00293a303aa0044019853b045a002400b81bb005e4fd42af80db2432158c14784891c7604ec09640118002001400883070cc6000c061814103aa14ec00b802f003e06ec00b9365045a13fc9df83e1200252bc015402f827a00bcafb4017801200f2005c009001500460168003000a075400897010a46000429d81130cc6002422681b109fe005c01ec71f01e9005e43592bd100604f4017839c802305042e38148800b000c061800505f600440c1930a8023000401680030122030a002c001005a000c061803902f20012005c13d1652002c1068b9880170024594801715cd0016001853b03aa0014008800a802f14ec51940118e3e28cc0dd400b801214ec0dd82af155500160048ae113ba1c7c4589017019d000e000802d0072050410885a50b5a000c8318005030a02cc0df800b03e24a8a005c001005a050410885a50b5a000c8318005030a02cc8f9803903aa0bec091835701f206e4331825702aa056417481b1293a0d8c390853b0022140c00593be80231c848e5813c800b00b40a082110006418c2d685a50b8e001402380b30182004417d80d301f206e4174809904ad00462e38141018248a42e381ed03e600f4a0a902b0cc1))) (q (ReplayFast.packedGroup 3 0x297c0bc8ada801b0014008800d001600240724011800a186c006800305ce19940088015004e01ec38f86df111e004c33c855b0036298200ac71f0cca000c17380050016186c36f80dd0027000c38f800d00ce08b41738005041a0d1411e4011801a019c116800305ce001400598111e550036332800305ce003438f80050c361b7c4478665001a1b7c00186770cf200440b8866500060b9c006871f000a000400586df20720d8ca188a9b154e0c3c0224011801a19dc332800305ce1c7c00280010dbe05e40b8903900220d8ca188a0a801b004c002800d0c36000c36f82e70cca07d40fb86bd29e9004e00680050042) (q (ReplayFast.packedGroup 1 0x600180010376003c2ef800d0a762c4c00e837506ce297c0118aa48003001429d858f001a000c30d800b0002002413b828916261c7c33c96631126) (ReplayFast.packedGroup 0 0x1a00040108007161d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38940 : (runProg 6 (evenMask 217) (s38940,get4 s38940 0) p38940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h56 h64 h68 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z7845 u44 44),(R u1 Z4 1)⟩,⟨(R Z809 u76 76),(R (R Z4921 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1773,Z6146,Z1773,Z1773⟩,⟨Z2651,(R Z7141 u44 44),Z2651,Z2651⟩⟩,⟨⟨Z284,Z3789,Z284,Z284⟩,⟨Z1103,Z5266,Z1103,Z1103⟩,⟨(R Z1949 u46 46),(R Z6495 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2842,(R Z7303 u44 44),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4190 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5392 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7471,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z681,(R Z4651 u114 114),Z681,Z681⟩,⟨(R u91 Z1590 91),Z5680,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,Z7020,Z2443,Z2443⟩,⟨Z3355,(R Z7663 u44 44),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R Z4951 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z6213,Z1819,Z1819⟩,⟨Z2669,(R Z7178 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R (R Z5332 u26 26) u90 90),Z1124,Z1124⟩,⟨Z1971,(R Z6562 u28 28),Z1971,Z1971⟩,⟨(R u56 Z2891 56),(R Z7355 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1386 91),Z5530,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6929,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z701,(R Z4772 u76 76),Z701,Z701⟩,⟨Z1634,(R Z5738 u114 114),Z1634,Z1634⟩,⟨Z2485,Z7048,Z2485,Z2485⟩,⟨Z3415,(R Z7728 u44 44),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z961 91),(R Z5027 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1855,(R Z6334 u44 44),Z1855,Z1855⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7211 u44 44),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5352 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6646,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7391,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4379,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1475,(R Z5609 u106 106),Z1475,Z1475⟩,⟨Z2332,(R Z6961 u28 28),Z2332,Z2332⟩,⟨Z3231,Z7559,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z736 71),(R Z4826 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,(R Z5817 u114 114),Z1656,Z1656⟩,⟨Z2506,(R Z7072 u28 28),Z2506,Z2506⟩,⟨Z3455,(R Z7753 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3757,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u117 Z1053 117),(R (R Z5203 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),Z6406,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7253 u28 28) u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4011 u76 76) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1193 20),(R (R Z5372 u26 26) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2049 56),Z6884,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7424 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z644,(R Z4532 u114 114),Z644,Z644⟩,⟨(R Z1547 u90 90),Z5655,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2402,Z6986,Z2402,Z2402⟩,⟨(R u126 Z3294 126),(R Z7596 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z777,(R Z4858 u76 76),Z777,Z777⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨Z2619,Z7102,Z2619,Z2619⟩,⟨Z3522,(R Z7799 u44 44),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R Z7851 u44 44),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4935,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u3 3),(R Z6154 u44 44),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2657,Z7156,Z2657,Z2657⟩⟩,⟨⟨Z288,Z3826,Z288,Z288⟩,⟨Z1107,(R Z5284 u107 107),Z1107,Z1107⟩,⟨Z1955,Z6510,Z1955,Z1955⟩,⟨(R u117 Z2864 117),(R Z7322 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4212,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R (R Z5398 u26 26) u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2126 121),(R Z6907 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3105,(R Z7484 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z685,(R Z4691 u114 114),Z685,Z685⟩,⟨Z1595,Z5686,Z1595,Z1595⟩,⟨Z2451,Z7025,Z2451,Z2451⟩,⟨Z3375,(R Z7683 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z877 20),Z4983,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u4 Z1825 4),Z6245,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7191,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,(R (R Z5338 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1975,Z6594,Z1975,Z1975⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7360 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z497,(R (R Z4286 u26 26) u90 90),Z497,Z497⟩,⟨(R u91 Z1390 91),(R Z5550 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6939,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3200 126),Z7517,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z705,(R (R (R Z4785 u26 26) u76 76) u90 90),Z705,Z705⟩,⟨Z1640,Z5752,Z1640,Z1640⟩,⟨Z2489,Z7053,Z2489,Z2489⟩,⟨Z3427,(R (R Z7737 u28 28) u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 (R u4 Z976 4) 20),Z5037,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1865,Z6350,Z1865,Z1865⟩,⟨(R u117 Z2748 117),(R Z7223 u44 44),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z332 71),Z3885,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5356 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z6666,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),(R Z7401 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z621,(R Z4399 u114 114),Z621,Z621⟩,⟨Z1490,(R Z5623 u107 107),Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z6970,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3235 u64 64),(R Z7568 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4830 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5827 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7077,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3470,(R Z7760 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5238 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z6414,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7283 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4026 u76 76) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),Z1210,Z1210⟩,⟨Z2061,Z6888,Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z7442,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z650,(R (R Z4555 u106 106) u107 107),Z650,Z650⟩,⟨(R Z1574 u27 27),Z5662,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2412,(R Z6994 u28 28),Z2412,Z2412⟩,⟨(R Z3315 u120 120),(R Z7627 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z783,(R (R Z4869 u76 76) u107 107),Z783,Z783⟩,⟨Z1729,Z6089,Z1729,Z1729⟩,⟨Z2632,(R Z7118 u28 28),Z2632,Z2632⟩,⟨Z3531,(R Z7808 u44 44),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z4941 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z6163,Z1794,Z1794⟩,⟨Z2661,(R Z7163 u44 44),Z2661,Z2661⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1113,(R Z5292 u114 114),Z1113,Z1113⟩,⟨Z1960,(R Z6519 u44 44),Z1960,Z1960⟩,⟨Z2869,Z7334,Z2869,Z2869⟩⟩,⟨⟨Z436,(R (R Z4259 u26 26) u90 90),Z436,Z436⟩,⟨(R u91 Z1375 91),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6916,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3116,Z7496,Z3116,Z3116⟩⟩,⟨⟨Z690,(R (R (R Z4735 u26 26) u76 76) u90 90),Z690,Z690⟩,⟨Z1606,Z5692,Z1606,Z1606⟩,⟨Z2463,(R Z7032 u44 44),Z2463,Z2463⟩,⟨Z3382,(R Z7692 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4993 u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1834 4),Z6294,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u20 Z2681 20),Z7197,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z319 71),Z3873,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5342 u26 26) u90 90) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z6615 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2936 57),Z7377,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R (R (R Z4292 u26 26) u90 90) u114 114),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R u91 Z1427 91),Z5587,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2316 u46 46),Z6946,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3204 126),(R Z7524 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,(R Z5788 u106 106),Z1644,Z1644⟩,⟨Z2497,Z7061,Z2497,Z2497⟩,⟨Z3441,(R Z7743 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z5195 u26 26) u90 90),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z1869 u68 68),(R Z6362 u28 28),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u117 Z2757 117),(R Z7238 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5362 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6686,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z7409,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z628,Z4439,Z628,Z628⟩,⟨(R Z1498 u125 125),Z5630,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),Z6975,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3257,(R Z7588 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4839 u76 76) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5846,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z7082,Z2570,Z2570⟩,⟨Z3500,(R (R Z7764 u28 28) u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5242,Z1077,Z1077⟩,⟨Z1925,Z6430,Z1925,Z1925⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7290,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z387,(R (R Z4058 u26 26) u90 90),Z387,Z387⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5382 u26 26) u90 90) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2074,Z6892,Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R Z7448 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,(R Z4595 u107 107),Z654,Z654⟩,⟨Z1581,(R Z5667 u106 106),Z1581,Z1581⟩,⟨Z2423,(R Z7000 u28 28),Z2423,Z2423⟩,⟨Z3326,(R Z7633 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z798,(R Z4882 u76 76),Z798,Z798⟩,⟨Z1751,Z6114,Z1751,Z1751⟩,⟨Z2642,(R Z7128 u28 28),Z2642,Z2642⟩,⟨Z3595,Z7815,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z4945 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),Z6182,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2665,(R Z7167 u44 44),Z2665,Z2665⟩⟩,⟨⟨Z296,Z3835,Z296,Z296⟩,⟨Z1118,(R (R Z5328 u26 26) u90 90),Z1118,Z1118⟩,⟨Z1965,Z6530,Z1965,Z1965⟩,⟨(R u56 Z2884 56),Z7342,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z462,(R (R Z4271 u26 26) u90 90),Z462,Z462⟩,⟨(R u91 Z1379 91),(R (R Z5417 u26 26) u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,Z6925,Z2207,Z2207⟩,⟨Z3120,Z7500,Z3120,Z3120⟩⟩,⟨⟨Z695,(R Z4746 u76 76),Z695,Z695⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5711 u106 106) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7040,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3388,(R Z7696 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 Z921 20),Z5004,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1847,(R Z6311 u28 28),Z1847,Z1847⟩,⟨Z2700,Z7203,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),Z3877,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7386,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z547,(R (R Z4307 u26 26) u90 90),Z547,Z547⟩,⟨(R Z1469 u30 30),(R Z5592 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2322,Z6953,Z2322,Z2322⟩,⟨(R u126 Z3208 126),(R Z7529 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,(R Z5800 u107 107),Z1651,Z1651⟩,⟨Z2502,Z7068,Z2502,Z2502⟩,⟨Z3447,(R Z7749 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1044,Z1044⟩,⟨(R Z1894 u53 53),Z6390,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7248 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z3999 u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1184,(R (R Z5366 u26 26) u90 90),Z1184,Z1184⟩,⟨(R u56 Z2038 56),(R Z6698 u44 44),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2963 121),Z7418,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z635,(R Z4519 u107 107),Z635,Z635⟩,⟨(R u126 Z1536 126),(R Z5642 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),Z6979,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3261 u125 125),(R Z7592 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z770,(R Z4848 u76 76),Z770,Z770⟩,⟨(R u65 Z1701 65),(R Z5862 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2582,(R Z7091 u44 44),Z2582,Z2582⟩,⟨Z3512,(R Z7768 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z267,Z3783,Z267,Z267⟩,⟨(R Z1098 u30 30),(R Z5249 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1937,Z6442,Z1937,Z1937⟩,⟨(R u56 Z2830 56),Z7298,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4071,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1235,Z1235⟩,⟨(R Z2080 u120 120),Z6896,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3055 121),(R Z7452 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4623,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1585 91),(R (R Z5674 u107 107) u114 114),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2431,Z7010,Z2431,Z2431⟩,⟨Z3341,(R Z7645 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4892 u76 76) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6130 u28 28),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2646,(R (R Z7133 u28 28) u44 44),Z2646,Z2646⟩,⟨Z3609,(R Z7828 u44 44),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7846,(R u1 Z5 1)⟩,⟨(R Z810 u76 76),Z4924,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1779,Z6149,Z1779,Z1779⟩,⟨Z2652,Z7143,Z2652,Z2652⟩⟩,⟨⟨Z285,Z3821,Z285,Z285⟩,⟨Z1104,(R Z5269 u106 106),Z1104,Z1104⟩,⟨Z1951,Z6498,Z1951,Z1951⟩,⟨(R Z2851 u53 53),Z7309,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4191 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5395 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z6903,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7479 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z682,Z4668,Z682,Z682⟩,⟨(R u91 Z1591 91),(R Z5681 u114 114),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2448 u107 107),Z7021,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3359,(R Z7669 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z4971,Z859,Z859⟩,⟨Z1821,Z6214,Z1821,Z1821⟩,⟨(R u20 Z2670 20),Z7179,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z305 7),Z3860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R (R Z5333 u26 26) u90 90),Z1125,Z1125⟩,⟨Z1972,(R Z6566 u28 28),Z1972,Z1972⟩,⟨(R u56 Z2894 56),(R Z7356 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4279 u26 26) u90 90) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1387 91),(R Z5536 u114 114),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6931,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7513,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z702,(R Z4777 u76 76),Z702,Z702⟩,⟨Z1635,(R Z5741 u114 114),Z1635,Z1635⟩,⟨Z2486,(R Z7049 u44 44),Z2486,Z2486⟩,⟨Z3422,(R Z7729 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5030 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1856,Z6337,Z1856,Z1856⟩,⟨(R (R Z2717 u84 84) u120 120),Z7213,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3882,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z6650,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z7393 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4380,Z599,Z599⟩,⟨Z1484,(R Z5612 u106 106),Z1484,Z1484⟩,⟨Z2334,Z6964,Z2334,Z2334⟩,⟨(R Z3232 u64 64),(R Z7562 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4827 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1658,Z5821,Z1658,Z1658⟩,⟨Z2507,Z7073,Z2507,Z2507⟩,⟨Z3456,(R Z7754 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3758,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1054,(R (R Z5206 u26 26) u90 90),Z1054,Z1054⟩,⟨Z1902,(R Z6409 u28 28),Z1902,Z1902⟩,⟨Z2772,(R Z7254 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4014 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2052,Z6885,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7430 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z646,Z4547,Z646,Z646⟩,⟨Z1553,(R Z5657 u114 114),Z1553,Z1553⟩,⟨Z2404,Z6987,Z2404,Z2404⟩,⟨(R u126 Z3302 126),Z7615,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z779,(R (R Z4861 u76 76) u106 106),Z779,Z779⟩,⟨Z1723,Z6058,Z1723,Z1723⟩,⟨Z2620,(R Z7103 u44 44),Z2620,Z2620⟩,⟨Z3524,Z7801,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,Z7852,(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R (R Z4938 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1790 u3 3),(R Z6155 u44 44),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2658,Z7158,Z2658,Z2658⟩⟩,⟨⟨Z289,Z3827,Z289,Z289⟩,⟨Z1108,Z5285,Z1108,Z1108⟩,⟨Z1956,Z6514,Z1956,Z1956⟩,⟨(R u117 Z2865 117),Z7326,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4227,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),(R (R Z5401 u26 26) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2128 121),Z6908,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3107,Z7486,Z3107,Z3107⟩⟩,⟨⟨Z686,Z4704,Z686,Z686⟩,⟨(R u91 Z1597 91),(R Z5687 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2452 u107 107),Z7026,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3376,(R Z7689 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4986,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u4 Z1828 4),Z6269,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 Z2677 56),(R Z7192 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3864,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5339 u26 26) u90 90),Z1129,Z1129⟩,⟨Z1976,Z6602,Z1976,Z1976⟩,⟨(R (R u56 Z2902 56) u64 64),Z7365,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4288 u26 26) u90 90),Z500,Z500⟩,⟨(R u91 Z1391 91),(R (R Z5553 u107 107) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6940,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3201 126),(R Z7518 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5763 u106 106),Z1641,Z1641⟩,⟨Z2491,Z7055,Z2491,Z2491⟩,⟨Z3428,(R Z7738 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z977 20),Z5041,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1866 u68 68),Z6354,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u117 Z2749 117),Z7224,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z333 71),Z3886,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),(R Z6675 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z7406,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z623,Z4419,Z623,Z623⟩,⟨(R Z1495 u125 125),Z5625,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),Z6971,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3246,(R Z7578 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z746 71),(R Z4833 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5837,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z7078 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3471,(R Z7761 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),Z5239,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z6418,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2789 62),Z7285,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4030 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1222,Z1222⟩,⟨Z2067,Z6889,Z2067,Z2067⟩,⟨(R u57 Z3021 57),(R Z7445 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z651,(R Z4559 u106 106),Z651,Z651⟩,⟨(R Z1578 u27 27),(R Z5664 u106 106),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2413,(R Z6995 u28 28),Z2413,Z2413⟩,⟨Z3317,(R Z7628 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z787,(R (R (R Z4870 u76 76) u107 107) u114 114),Z787,Z787⟩,⟨Z1734,Z6098,Z1734,Z1734⟩,⟨Z2634,Z7123,Z2634,Z2634⟩,⟨Z3534,Z7809,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3635,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z843 65),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z6166,Z1797,Z1797⟩,⟨Z2662,Z7164,Z2662,Z2662⟩⟩,⟨⟨Z293,Z3831,Z293,Z293⟩,⟨Z1114,Z5296,Z1114,Z1114⟩,⟨Z1961,Z6521,Z1961,Z1961⟩,⟨(R Z2876 u120 120),Z7336,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z440,(R (R Z4262 u26 26) u90 90),Z440,Z440⟩,⟨(R u91 Z1376 91),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2161 u46 46),Z6920,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3117,(R Z7497 u44 44),Z3117,Z3117⟩⟩,⟨⟨Z691,(R Z4740 u76 76),Z691,Z691⟩,⟨Z1614,(R Z5693 u114 114),Z1614,Z1614⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7036,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3384,(R (R Z7693 u28 28) u44 44),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4995,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1837 4),Z6298,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 Z2683 56),(R Z7198 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z320 71),Z3874,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z6622,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2937 57),Z7383,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z4294 u26 26) u90 90),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5588 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),Z6947,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3205 126),(R Z7526 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,(R (R Z5790 u107 107) u114 114),Z1646,Z1646⟩,⟨Z2498,Z7062,Z2498,Z2498⟩,⟨Z3443,(R (R Z7744 u28 28) u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3737,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z5196 u26 26) u90 90),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R Z1870 u68 68),Z6366,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u117 Z2758 117),Z7243,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R Z6690 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z7412,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z629,Z4443,Z629,Z629⟩,⟨(R Z1499 u125 125),Z5633,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),Z6976,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3258 u125 125),(R Z7589 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z754,(R (R Z4840 u76 76) u107 107),Z754,Z754⟩,⟨(R u65 Z1695 65),Z5852,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z7083,Z2576,Z2576⟩,⟨Z3501,(R (R Z7765 u28 28) u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨Z1928,(R Z6434 u44 44),Z1928,Z1928⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7294,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4059 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R (R (R Z5383 u26 26) u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2077 u120 120),Z6893,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3045 121),(R (R Z7449 u28 28) u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z657,(R (R Z4599 u107 107) u114 114),Z657,Z657⟩,⟨Z1582,(R Z5670 u106 106),Z1582,Z1582⟩,⟨Z2425,Z7002,Z2425,Z2425⟩,⟨Z3328,Z7638,Z3328,Z3328⟩⟩,⟨⟨Z799,(R Z4884 u76 76),Z799,Z799⟩,⟨(R (R Z1759 u106 106) u114 114),Z6118,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2643,(R Z7129 u28 28),Z2643,Z2643⟩,⟨Z3596,(R Z7823 u44 44),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),Z6190,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2666,(R Z7168 u44 44),Z2666,Z2666⟩⟩,⟨⟨Z297,Z3840,Z297,Z297⟩,⟨Z1119,(R (R Z5329 u26 26) u90 90),Z1119,Z1119⟩,⟨Z1966,(R Z6538 u28 28),Z1966,Z1966⟩,⟨(R u56 Z2885 56),(R Z7343 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4274 u26 26) u90 90) u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1381 91),Z5521,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2210 u44 44),Z6926,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3121,Z7501,Z3121,Z3121⟩⟩,⟨⟨Z696,(R Z4750 u76 76),Z696,Z696⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5715 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7041,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3390,Z7700,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z5006 u114 114),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1849,Z6325,Z1849,Z1849⟩,⟨(R (R Z2713 u114 114) u120 120),Z7204,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z3878,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5347 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R Z6638 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7388 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4308 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1470 u30 30),(R Z5602 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,Z6957,Z2325,Z2325⟩,⟨(R u126 Z3209 126),(R Z7530 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R (R Z5805 u107 107) u114 114),Z1652,Z1652⟩,⟨Z2503,Z7069,Z2503,Z2503⟩,⟨Z3449,(R (R Z7750 u28 28) u44 44),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z3753,(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨(R Z1046 u53 53),(R (R Z5200 u26 26) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1895 u53 53),Z6394,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7249 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4002 u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2042 56),(R Z6699 u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7419 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z637,Z4523,Z637,Z637⟩,⟨(R u126 Z1541 126),Z5652,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),Z6980,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3263 u125 125),(R (R Z7593 u28 28) u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z771,(R (R Z4849 u76 76) u106 106),Z771,Z771⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z7093,Z2585,Z2585⟩,⟨Z3515,(R Z7787 u44 44),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z268,Z3784,Z268,Z268⟩,⟨Z1099,Z5251,Z1099,Z1099⟩,⟨Z1940,Z6446,Z1940,Z1940⟩,⟨(R u56 Z2832 56),Z7300,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4079,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2081 u120 120),(R Z6897 u44 44),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7456,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4627 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u91 Z1586 91),(R Z5675 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2435,Z7013,Z2435,Z2435⟩,⟨Z3351,(R Z7646 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z806 u76 76),(R Z4896 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6131 u28 28),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2647,(R Z7134 u28 28),Z2647,Z2647⟩,⟨Z3610,Z7835,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7847,(R u1 Z7 1)⟩,⟨Z811,Z4929,Z811,Z811⟩,⟨Z1782,Z6150,Z1782,Z1782⟩,⟨Z2655,Z7153,Z2655,Z2655⟩⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,⟨Z1105,(R Z5275 u106 106),Z1105,Z1105⟩,⟨Z1952,Z6502,Z1952,Z1952⟩,⟨(R u117 Z2862 117),Z7314,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4192 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1368 91),(R (R Z5396 u26 26) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2095 57),Z6905,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7481,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z683,Z4671,Z683,Z683⟩,⟨(R u91 Z1592 91),Z5682,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2449 u107 107),(R Z7023 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3372,(R Z7678 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z4979,Z864,Z864⟩,⟨(R u4 Z1822 4),(R Z6218 u44 44),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 Z2671 56),Z7188,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3861,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1126,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1126,Z1126⟩,⟨Z1973,Z6582,Z1973,Z1973⟩,⟨(R u56 Z2897 56),(R Z7357 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4283 u26 26) u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1388 91),Z5541,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6934,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u62 Z3181 62),Z7515,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z703,(R (R Z4778 u76 76) u114 114),Z703,Z703⟩,⟨Z1637,(R Z5742 u114 114),Z1637,Z1637⟩,⟨Z2487,Z7050,Z2487,Z2487⟩,⟨Z3424,Z7730,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z971 20),Z5031,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1858,Z6342,Z1858,Z1858⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7216,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z6653,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2948 57),Z7398,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z609,(R Z4387 u107 107),Z609,Z609⟩,⟨Z1485,(R Z5616 u106 106),Z1485,Z1485⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,⟨(R Z3233 u64 64),Z7564,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4828 u76 76) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5823 u114 114),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z7074,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3458,(R Z7756 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u117 Z1056 117),(R (R Z5207 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R Z6410 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7255 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4022 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5374 u26 26) u90 90) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2057,Z6886,Z2057,Z2057⟩,⟨Z3018,(R Z7434 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z647,Z4548,Z647,Z647⟩,⟨Z1555,Z5658,Z1555,Z1555⟩,⟨Z2407,Z6990,Z2407,Z2407⟩,⟨(R u126 Z3303 126),(R Z7623 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z780,(R (R (R Z4862 u76 76) u106 106) u114 114),Z780,Z780⟩,⟨Z1724,Z6059,Z1724,Z1724⟩,⟨Z2623,Z7105,Z2623,Z2623⟩,⟨Z3528,Z7803,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R (R Z4939 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1791 u3 3),Z6158,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2659,(R Z7159 u44 44),Z2659,Z2659⟩⟩,⟨⟨Z290,Z3828,Z290,Z290⟩,⟨Z1109,(R Z5286 u114 114),Z1109,Z1109⟩,⟨Z1957,Z6515,Z1957,Z1957⟩,⟨(R u117 Z2866 117),Z7332,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4231 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),(R (R Z5402 u26 26) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6911,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3114,Z7490,Z3114,Z3114⟩⟩,⟨⟨Z687,Z4732,Z687,Z687⟩,⟨(R u91 Z1598 91),Z5688,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2453 u107 107),(R Z7027 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3378,(R Z7690 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4990,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1830,Z6273,Z1830,Z1830⟩,⟨(R u56 Z2678 56),Z7193,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3866,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5340 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6610,Z1977,Z1977⟩,⟨(R (R u56 Z2903 56) u64 64),Z7372,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R (R Z4290 u26 26) u90 90) u114 114),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u91 Z1392 91),(R Z5560 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2295,Z6941,Z2295,Z2295⟩,⟨(R u126 Z3202 126),Z7520,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,(R (R Z5774 u106 106) u114 114),Z1642,Z1642⟩,⟨Z2493,Z7056,Z2493,Z2493⟩,⟨Z3430,(R Z7741 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 (R u4 Z980 4) 20),Z5056,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R Z1867 u68 68),Z6358,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u117 Z2752 117),Z7225,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,(R Z3976 u76 76),Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5358 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6677,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z7407 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,Z4427,Z625,Z625⟩,⟨(R Z1496 u125 125),(R Z5626 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6972 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3254,(R Z7584 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z748 71),(R Z4837 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5841 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7079,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z7762 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3764,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z5240,Z1070,Z1070⟩,⟨Z1919,Z6422,Z1919,Z1919⟩,⟨(R u62 Z2790 62),(R Z7287 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4042 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5380 u26 26) u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2069,Z6890,Z2069,Z2069⟩,⟨(R u57 Z3029 57),(R Z7446 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z652,(R Z4584 u106 106),Z652,Z652⟩,⟨(R Z1579 u27 27),(R Z5665 u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2415,(R Z6996 u28 28),Z2415,Z2415⟩,⟨Z3319,Z7630,Z3319,Z3319⟩⟩,⟨⟨Z788,(R (R Z4875 u76 76) u107 107),Z788,Z788⟩,⟨Z1735,Z6102,Z1735,Z1735⟩,⟨Z2635,(R Z7124 u44 44),Z2635,Z2635⟩,⟨Z3589,Z7810,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),Z6174,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2663,Z7165,Z2663,Z2663⟩⟩,⟨⟨Z294,Z3832,Z294,Z294⟩,⟨Z1115,(R Z5301 u114 114),Z1115,Z1115⟩,⟨Z1962,Z6522,Z1962,Z1962⟩,⟨(R u56 Z2879 56),Z7337,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z453,(R (R Z4263 u26 26) u90 90),Z453,Z453⟩,⟨(R u91 Z1377 91),(R (R Z5410 u26 26) u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6922 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3118,Z7498,Z3118,Z3118⟩⟩,⟨⟨Z692,(R (R Z4741 u76 76) u106 106),Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5696 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2476 u44 44) u46 46),Z7038,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3385,(R Z7694 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4996 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1845,Z6307,Z1845,Z1845⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7199,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5344 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6626,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),(R Z7384 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4295 u26 26) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1447,(R Z5589 u107 107),Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z6948,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3206 126),(R (R Z7527 u28 28) u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z5794 u107 107),Z1649,Z1649⟩,⟨Z2499,Z7063,Z2499,Z2499⟩,⟨Z3445,(R Z7745 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3738,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5197 u26 26) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1871,Z6382,Z1871,Z1871⟩,⟨(R u117 Z2761 117),(R Z7244 u44 44),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z3994 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R (R Z5364 u26 26) u90 90) u107 107),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z6694 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z631,(R Z4447 u114 114),Z631,Z631⟩,⟨(R u126 Z1530 126),Z5637,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),Z6977,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3259 u125 125),(R Z7590 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z758,(R (R Z4843 u76 76) u114 114),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5855 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,Z7084,Z2579,Z2579⟩,⟨Z3503,(R Z7766 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z5246,Z1082,Z1082⟩,⟨Z1931,(R Z6435 u44 44),Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z7295,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4060 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2078,Z6894,Z2078,Z2078⟩,⟨(R u121 Z3046 121),(R Z7450 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z663,(R Z4614 u107 107),Z663,Z663⟩,⟨Z1583,(R Z5672 u107 107),Z1583,Z1583⟩,⟨Z2429,Z7003,Z2429,Z2429⟩,⟨Z3335,Z7641,Z3335,Z3335⟩⟩,⟨⟨Z800,(R Z4888 u76 76),Z800,Z800⟩,⟨(R Z1760 u106 106),Z6126,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2644,(R Z7130 u28 28),Z2644,Z2644⟩,⟨Z3606,Z7825,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R Z4947 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z6194 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2667 56),Z7173,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨Z1121,(R (R (R Z5330 u26 26) u90 90) u106 106),Z1121,Z1121⟩,⟨Z1968,(R Z6550 u28 28),Z1968,Z1968⟩,⟨(R u56 Z2888 56),Z7347,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4275 u26 26) u90 90) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1384 91),(R Z5523 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2212 u44 44),Z6927,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3123,(R Z7502 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z699,(R (R (R Z4768 u26 26) u76 76) u90 90),Z699,Z699⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5732 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z7042,Z2481,Z2481⟩,⟨Z3412,Z7715,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z954 91),(R Z5013 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1850,Z6329,Z1850,Z1850⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7205 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z3879,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5350 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z6639 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),Z7389,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4310 u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1471 u30 30),Z5607,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2328,Z6959,Z2328,Z2328⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7541,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1654,(R (R Z5806 u107 107) u114 114),Z1654,Z1654⟩,⟨Z2504,Z7070,Z2504,Z2504⟩,⟨Z3451,(R Z7751 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3754,(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨(R Z1049 u53 53),(R (R Z5201 u26 26) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1897 u53 53),Z6398,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7250 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4006 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5368 u26 26) u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2044 56),Z6702,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7420,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z638,Z4527,Z638,Z638⟩,⟨(R u126 Z1542 126),(R Z5653 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),Z6981,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3291 126),(R Z7594 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z773,(R (R Z4853 u76 76) u114 114),Z773,Z773⟩,⟨(R u65 Z1704 65),Z6046,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2586,Z7096,Z2586,Z2586⟩,⟨Z3517,(R Z7792 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z269,Z3786,Z269,Z269⟩,⟨(R Z1100 u30 30),(R Z5252 u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1945 u46 46),Z6450,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2833 56),Z7301,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4087 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5390 u26 26) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2082 u120 120),Z6898,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7457 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z679,Z4644,Z679,Z679⟩,⟨Z1588,(R Z5678 u107 107),Z1588,Z1588⟩,⟨Z2437,Z7016,Z2437,Z2437⟩,⟨Z3352,(R Z7647 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z807 u76 76),(R Z4897 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6134,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2648,(R Z7135 u28 28),Z2648,Z2648⟩,⟨Z3611,(R Z7843 u44 44),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7849 u44 44),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4930,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u3 3),Z6151,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2656,(R Z7154 u44 44),Z2656,Z2656⟩⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,⟨Z1106,(R (R Z5279 u107 107) u114 114),Z1106,Z1106⟩,⟨Z1954,Z6506,Z1954,Z1954⟩,⟨(R u117 Z2863 117),Z7320,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1369 91),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2099 57),Z6906,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7483 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z684,(R Z4688 u114 114),Z684,Z684⟩,⟨Z1594,Z5685,Z1594,Z1594⟩,⟨(R Z2450 u107 107),Z7024,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3373,(R Z7682 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z868 20),(R Z4982 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1824,Z6226,Z1824,Z1824⟩,⟨(R u56 Z2672 56),Z7189,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z309 7),Z3862,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1127,(R (R Z5335 u26 26) u90 90),Z1127,Z1127⟩,⟨Z1974,(R Z6587 u44 44),Z1974,Z1974⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7359 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4284 u26 26) u90 90),Z493,Z493⟩,⟨(R u91 Z1389 91),(R (R Z5545 u106 106) u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6936 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7516,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z704,(R Z4782 u76 76),Z704,Z704⟩,⟨Z1638,Z5745,Z1638,Z1638⟩,⟨Z2488,Z7051,Z2488,Z2488⟩,⟨Z3425,(R Z7735 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 (R u4 Z973 4) 20),Z5034,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1861,Z6343,Z1861,Z1861⟩,⟨(R u117 Z2746 117),(R Z7217 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z331 71),Z3884,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5355 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6661,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z7400,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z620,Z4391,Z620,Z620⟩,⟨Z1487,(R Z5617 u107 107),Z1487,Z1487⟩,⟨Z2339,Z6969,Z2339,Z2339⟩,⟨(R Z3234 u64 64),Z7566,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4829 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5826 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7075,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R Z7759 u28 28) u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),Z5233,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),(R Z6411 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7275,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4023 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5375 u26 26) u90 90) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2058,Z6887,Z2058,Z2058⟩,⟨(R u57 Z3019 57),Z7439,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z649,Z4551,Z649,Z649⟩,⟨Z1557,Z5661,Z1557,Z1557⟩,⟨Z2408,(R Z6993 u28 28),Z2408,Z2408⟩,⟨(R u126 Z3306 126),Z7625,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z782,(R (R Z4868 u76 76) u107 107),Z782,Z782⟩,⟨Z1726,(R Z6062 u28 28),Z1726,Z1726⟩,⟨Z2625,Z7107,Z2625,Z2625⟩,⟨Z3530,Z7806,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),(R (R Z4940 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1792,Z6162,Z1792,Z1792⟩,⟨Z2660,Z7161,Z2660,Z2660⟩⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,⟨Z1112,Z5290,Z1112,Z1112⟩,⟨Z1959,(R Z6518 u44 44),Z1959,Z1959⟩,⟨Z2868,(R Z7333 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4258 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6914,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3115,(R Z7491 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z689,(R Z4734 u76 76),Z689,Z689⟩,⟨Z1603,Z5691,Z1603,Z1603⟩,⟨Z2454,Z7028,Z2454,Z2454⟩,⟨Z3380,(R Z7691 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4992 u106 106),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u4 Z1831 4),Z6286,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7194,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u71 Z318 71),Z3868,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z5341 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z6614 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7375,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R Z4291 u26 26) u90 90) u114 114),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u91 Z1393 91),(R Z5566 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2310,(R Z6942 u44 44),Z2310,Z2310⟩,⟨(R u126 Z3203 126),(R Z7523 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,(R (R Z5777 u106 106) u114 114),Z1643,Z1643⟩,⟨Z2495,(R Z7058 u28 28),Z2495,Z2495⟩,⟨Z3434,(R Z7742 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z5194 u26 26) u90 90),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R Z1868 u68 68),Z6359,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u117 Z2755 117),Z7227,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z3983 u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5361 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z6682,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z7408,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z626,(R Z4435 u107 107),Z626,Z626⟩,⟨(R Z1497 u125 125),Z5627,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),Z6973,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3255,Z7586,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z749 71),(R Z4838 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5842 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7080,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,(R (R Z7763 u28 28) u44 44),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5241 u114 114),Z1076,Z1076⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R Z7288 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4046 u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5381 u26 26) u90 90) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2071,(R Z6891 u28 28),Z2071,Z2071⟩,⟨(R u57 Z3030 57),(R Z7447 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z653,(R Z4591 u107 107),Z653,Z653⟩,⟨(R u91 Z1580 91),(R (R Z5666 u106 106) u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2418,(R Z6998 u28 28),Z2418,Z2418⟩,⟨Z3320,Z7632,Z3320,Z3320⟩⟩,⟨⟨Z794,(R Z4876 u76 76),Z794,Z794⟩,⟨Z1739,Z6110,Z1739,Z1739⟩,⟨Z2640,Z7126,Z2640,Z2640⟩,⟨Z3591,(R Z7813 u44 44),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z4944 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z6178,Z1814,Z1814⟩,⟨Z2664,Z7166,Z2664,Z2664⟩⟩,⟨⟨Z295,Z3833,Z295,Z295⟩,⟨Z1116,(R (R Z5327 u26 26) u90 90),Z1116,Z1116⟩,⟨Z1963,Z6526,Z1963,Z1963⟩,⟨(R u56 Z2881 56),Z7338,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4266 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u91 Z1378 91),(R (R Z5411 u26 26) u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2204,Z6923,Z2204,Z2204⟩,⟨Z3119,Z7499,Z3119,Z3119⟩⟩,⟨⟨Z693,(R (R Z4742 u76 76) u107 107),Z693,Z693⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5700,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7039,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3386,(R Z7695 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3692,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,Z4997,Z917,Z917⟩,⟨Z1846,(R Z6310 u28 28),Z1846,Z1846⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7200,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3876,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5345 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6633,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7385,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4306 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1461,Z5591,Z1461,Z1461⟩,⟨(R Z2320 u46 46),(R Z6949 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3207 126),(R Z7528 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,(R (R Z5796 u107 107) u114 114),Z1650,Z1650⟩,⟨Z2501,(R Z7064 u44 44),Z2501,Z2501⟩,⟨Z3446,(R Z7748 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R (R Z5198 u26 26) u90 90) u106 106),Z1023,Z1023⟩,⟨Z1893,(R Z6386 u44 44),Z1893,Z1893⟩,⟨(R u117 Z2764 117),Z7246,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z3998 u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u20 Z1183 20),(R (R Z5365 u26 26) u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2030,(R Z6695 u44 44),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7416,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z632,Z4466,Z632,Z632⟩,⟨(R u126 Z1535 126),(R Z5638 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),(R Z6978 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R Z3260 u125 125),(R Z7591 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z762,(R Z4844 u76 76),Z762,Z762⟩,⟨(R u65 Z1700 65),(R Z5856 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z7085 u28 28),Z2581,Z2581⟩,⟨Z3505,(R Z7767 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z247,Z3782,Z247,Z247⟩,⟨Z1088,Z5247,Z1088,Z1088⟩,⟨Z1936,Z6438,Z1936,Z1936⟩,⟨Z2825,(R Z7297 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z395 1),Z4067,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5385 u26 26) u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z6895,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7451 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4619 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1584 91),(R Z5673 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2430,Z7006,Z2430,Z2430⟩,⟨Z3337,(R Z7644 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z804,(R (R Z4889 u76 76) u114 114),Z804,Z804⟩,⟨(R Z1761 u114 114),Z6127,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2645,(R Z7132 u28 28),Z2645,Z2645⟩,⟨Z3608,(R Z7827 u44 44),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R Z4950 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6209,Z1818,Z1818⟩,⟨Z2668,Z7175,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),Z3858,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1123,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1123,Z1123⟩,⟨Z1969,(R (R Z6554 u28 28) u44 44),Z1969,Z1969⟩,⟨(R u56 Z2890 56),Z7348,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4276 u26 26) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1385 91),Z5527,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2285,(R Z6928 u44 44),Z2285,Z2285⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7510,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z700,(R Z4771 u76 76),Z700,Z700⟩,⟨Z1633,Z5736,Z1633,Z1633⟩,⟨Z2482,(R Z7043 u28 28),Z2482,Z2482⟩,⟨Z3413,(R Z7723 u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z958 91),(R (R Z5023 u107 107) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1852,Z6331,Z1852,Z1852⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7210,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5351 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6641,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),Z7390,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4311 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u30 30),(R (R Z5608 u106 106) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2330,Z6960,Z2330,Z2330⟩,⟨Z3211,(R Z7557 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1655,(R Z5816 u107 107),Z1655,Z1655⟩,⟨Z2505,Z7071,Z2505,Z2505⟩,⟨Z3454,(R Z7752 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3756,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1051,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1051,Z1051⟩,⟨Z1899,Z6402,Z1899,Z1899⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7252 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4010 u76 76) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1191 56),(R (R Z5371 u26 26) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2047 56),Z6710,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7421,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z641,(R Z4531 u114 114),Z641,Z641⟩,⟨(R u126 Z1546 126),(R Z5654 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z6982 u28 28),Z2401,Z2401⟩,⟨(R u126 Z3293 126),(R Z7595 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z774,(R Z4854 u76 76),Z774,Z774⟩,⟨Z1706,Z6050,Z1706,Z1706⟩,⟨Z2613,(R Z7097 u28 28),Z2613,Z2613⟩,⟨Z3519,Z7798,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z270,Z3787,Z270,Z270⟩,⟨(R Z1102 u30 30),(R Z5262 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1948 u46 46),(R Z6494 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2834 56),Z7302,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4099 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,Z6899,Z2083,Z2083⟩,⟨Z3071,(R Z7470 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z680,Z4647,Z680,Z680⟩,⟨Z1589,(R Z5679 u107 107),Z1589,Z1589⟩,⟨Z2441,Z7019,Z2441,Z2441⟩,⟨Z3353,(R Z7649 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z808,(R Z4903 u76 76),Z808,Z808⟩,⟨Z1765,Z6145,Z1765,Z1765⟩,⟨Z2649,(R Z7136 u28 28),Z2649,Z2649⟩,⟨Z3613,(R Z7844 u44 44),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38940 ok38940)
