import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33521 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1035953265466703912) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 972891876976427088) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 893029) (lf 1044942876427452448) (lf 893029) (lf 893029))) (node (node (lf 86321394720901) (lf 15435874315) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 14630764634) (lf 16040452263) (lf 16040452263)) (node (lf 6510223377) (lf 7231799298206673846292) (lf 6510223377) (lf 6510223377)) (node (lf 136905775456441) (lf 1044943976341749798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3557007381) (lf 819740897712603164) (lf 3557007381) (lf 3557007381)) (node (lf 11585104751532957909018) (lf 1035927976699035702) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 8781343815899115896854) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 1044957172092092478) (lf 3408153) (lf 3408153))) (node (node (lf 88521223348365) (lf 8486511165991677591580) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 136347495612488) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859747) (lf 6125039693076896153626) (lf 1859747) (lf 1859747)) (lf 3195211))) (node (node (node (lf 1204359) (lf 85764591550475) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 105565330604086) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 8191020978444014092300) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449747505) (lf 7305658340891777351716) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433745) (lf 918834384642424843) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 102259413696564) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 7305631310497920057364) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 1071957878195994672) (lf 893021) (lf 893021))) (node (node (lf 100066162565254) (lf 10469572636) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559197) (lf 8486484158687564480566) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 7305649325995941199894) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 8191291226307494019142) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 1032232) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 1026932871938097228) (lf 14161600707) (lf 14161600707)) (node (lf 1044961022799544484) (lf 891813891624452122) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539287))) (node (node (node (lf 2483134469) (lf 1138728) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 12483280954) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 828750301761896460) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 127555698196516) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 112155286896651) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 136347495497780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 7305703368091958116372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 936853188446388286) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 85770363109404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911309487) (lf 8412634134196832010298) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287299617) (lf 7231916392896497319958) (lf 53332287299617) (lf 53332287299617)) (lf 3359031)) (node (node (lf 2214846493) (lf 100064014286888) (lf 2214846493) (lf 2214846493)) (node (lf 125907840311429) (lf 1026943867054456918) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 828752502127362080) (lf 128108608413863) (lf 128108608413863)) (lf 3424613))) (node (node (node (lf 598033) (lf 12214951990) (lf 598033) (lf 598033)) (node (lf 4228259887) (lf 16643981384) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 7674728317161321299980) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 1044931881713664038) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 119852807929867) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1117018059967332404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189211) (lf 8191246162823429537812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195149) (lf 936859785516154954) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 981870486714122268) (lf 1286173) (lf 1286173)) (node (lf 106115691421857) (lf 8412634137495366893632) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564909264) (lf 7674728322658879438870) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440961)) (node (node (lf 1008911880453079196) (lf 112155958018088) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457193447558) (lf 1117015861346893920) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093924) (lf 1044931881311010848) (lf 136355080093924) (lf 136355080093924)) (lf 3539313)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 55528894275619) (lf 12482723892) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893214411) (lf 5903624713299868942348) (lf 13893214411) (lf 13893214411)) (node (lf 1941709) (lf 1044943975939096608) (lf 1941709) (lf 1941709))) (node (node (lf 7526974222789667537028) (lf 100064886702132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477609) (lf 15033417824) (lf 4362477609) (lf 4362477609)) (node (lf 123159329751244) (lf 8191029990041315360788) (lf 123159329751244) (lf 123159329751244)) (node (lf 141303956054201) (lf 1044957170481479718) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85771907383428) (lf 918820090991149084) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399583387) (lf 8043699250522946633782) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 828750302432985110) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 8191246189211708604484) (lf 3293467) (lf 3293467))) (node (node (lf 720662262378037388) (lf 426024) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 1035947767908483144) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 7453205266386399789082) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391821))) (node (node (node (lf 1335435) (lf 85771235524636) (lf 1335435) (lf 1335435)) (node (lf 10847144907794660253730) (lf 123157516910646) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 100344827939109294114947140) (lf 6272568601973985820684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 202317387923504) (lf 7453250307880231714852) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1695883) (lf 1008906381418037302) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 1035930175722176564) (lf 12550824083) (lf 12550824083)) (node (lf 14161584277) (lf 1044923084412551188) (lf 14161584277) (lf 14161584277)) (node (lf 1941693) (lf 8191237171017337569328) (lf 1941693) (lf 1941693))) (node (node (lf 270359) (lf 123155772080156) (lf 270359) (lf 270359)) (node (lf 69823350956091) (lf 1026920779055136822) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 6494001593950499291158) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 1044957172628963398) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 112155286732840) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 8486484170782192386124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 999900282681540634) (lf 56631493189671) (lf 56631493189671)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 100064886702120) (lf 11074117765) (lf 11074117765)) (node (lf 3288670245) (lf 119859653066816) (lf 3288670245) (lf 3288670245)) (node (lf 1062962225558880396) (lf 6493992581253686394892) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 7674737337554715590692) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 125353386082376) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 1008918473160097844) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 891813891221798932) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 1071961177267748926) (lf 3293443) (lf 3293443))) (node (node (lf 120407194837147) (lf 8264961085922410414108) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299327646) (lf 8265123232001670463546) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738332016672) (lf 8191147084731138834454) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359035)) (node (node (lf 53330676293661) (lf 102260353220648) (lf 53330676293661) (lf 53330676293661)) (node (lf 47833655337027) (lf 125352782102614) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941383) (lf 1044925284241145888) (lf 135805726941383) (lf 135805726941383)) (lf 3424615))) (node (node (node (lf 106507) (lf 1105992) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 123158993305676) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 7969930265536739541004) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 909828290939273254) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 123154631229526) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 7527109351664846848054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 8191291198819703324692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326221) (lf 127557308973136) (lf 3326221) (lf 3326221))) (node (node (lf 51129237069845) (lf 1116978477548503068) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691323553) (lf 8412724209487914467392) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214162190496) (lf 7674737329858134196246) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3547567)) (node (node (lf 1335331) (lf 1035940071326973992) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 936830094205911060) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960203) (lf 909828290536620064) (lf 16040960203) (lf 16040960203)) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 10773348921001831055364) (lf 704564) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698537163) (lf 6493920523659648335884) (lf 14698537163) (lf 14698537163)) (node (lf 7449927727) (lf 8191291205416773091360) (lf 7449927727) (lf 7449927727))) (node (node (lf 253969) (lf 5771788299) (lf 253969) (lf 253969)) (node (lf 105564995960976) (lf 15436071014) (lf 105564995960976) (lf 105564995960976)) (node (lf 123159329751184) (lf 7305604288900155785236) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153058410315055288) (lf 127555698245674) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3691241495) (lf 1026906483658653724) (lf 3691241495) (lf 3691241495)) (node (lf 102816351084699) (lf 9150503894947532996662) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 7674566193072293806102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 8191291225207982391364) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413179532) (lf 589864) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5570617411) (lf 1035951066443415624) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425509) (lf 828753601236353050) (lf 128108474425509) (lf 128108474425509)) (lf 3178833))) (node (node (node (lf 1597603) (lf 837755301926486044) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 105565599039546) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306155323595) (lf 7969669056758351577100) (lf 130306155323595) (lf 130306155323595)) (node (lf 974899) (lf 7453277329477995986980) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 918836587893719098) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703188) (lf 1026926274868150324) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 118761350267028) (lf 7305649324896429572116) (lf 118761350267028) (lf 118761350267028)) (node (lf 14093884496544902529086) (lf 1044943977012838448) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 729109) (lf 10470015004) (lf 729109) (lf 729109)) (node (lf 69823216672815) (lf 8486367067296275890234) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708908190) (lf 7674593214670058078230) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 8191327260602071187536) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 8456142888) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 9150593979034708475980) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 8781541976481743814682) (lf 131407277777123) (lf 131407277777123)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 112159246352424) (lf 13221798021) (lf 13221798021)) (node (lf 1342097980609806346) (lf 136352327729216) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5436465223) (lf 7453250294686092181516) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 1044949473765752868) (lf 958517) (lf 958517))) (node (node (lf 11879456909) (lf 112155958018059) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 123151745466420) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 127555698065428) (lf 8120901719) (lf 8120901719)) (node (lf 3482023) (lf 972885284000301124) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820755) (lf 8043618171436002656284) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581121) (lf 1035930177333149754) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 936849887629803542) (lf 123710025179297) (lf 123710025179297)) (lf 3506491)) (node (node (lf 123705863954589) (lf 102263037575208) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 9150593986731289870426) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 7969741125347505913888) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309935))) (node (node (node (lf 1155211) (lf 1106006) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 13691240524) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 5682272796012252938260) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 127555698212902) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1008926172627337306) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 864791188845625398) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 1044957169273520148) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 130857454469230) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875818004) (lf 8412634117704157593628) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557171361) (lf 112155958018120) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 7674755344256643710998) (lf 15504023779) (lf 15504023779)) (lf 3162439)) (node (node (lf 6644097059) (lf 136347495612456) (lf 6644097059) (lf 6644097059)) (node (lf 5973286983) (lf 936836691275677728) (lf 5973286983) (lf 5973286983)) (node (lf 16040681643) (lf 127555698163744) (lf 16040681643) (lf 16040681643)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 15435874356) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 7305577262904345001996) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 8781623044573571514400) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593105864873607178) (lf 837769590141796363) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3691421747) (lf 981884780365135924) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 6493974571253223391252) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 909828291610361904) (lf 1007707) (lf 1007707))) (node (node (lf 100615985488019) (lf 10469408796) (lf 100615985488019) (lf 100615985488019)) (node (lf 846779546229620890) (lf 1026920777310191670) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701903) (lf 8781370837496880168982) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 1044957172494745668) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 15033172008) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 125352782102600) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 828759098794573850) (lf 128108474179749) (lf 128108474179749)) (lf 3359063))) (node (node (node (lf 172037) (lf 981870486713761803) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 119859250413626) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871693) (lf 7305604284502109274124) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 882806693040783396) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 981886982677020730) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 119852807815220) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 828753600833699860) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018049) (lf 1044957171152568368) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738724379) (lf 918820090991247388) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405487) (lf 1116994970222919738) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690051153) (lf 7674611229068567592982) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424565) (lf 1044957173836922968) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 918834384642424872) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1026932873683042380) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 8781650062872800903194) (lf 131407277777095) (lf 131407277777095)) (lf 3490145))) (node (node (node (lf 1630343) (lf 136348502523944) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 14630469704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 972878683977744396) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 828755801064947750) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 1008926169741606964) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 7674728321559367811092) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 936857586492899398) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 8412580074508629049372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 1026926274868215872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345441489) (lf 1071957876451164182) (lf 141302345441489) (lf 141302345441489)) (lf 3277119)) (node (node (lf 123708011454621) (lf 112155286896680) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854519879) (lf 1117012562812010586) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9076870068535266164902) (lf 7453250305681208459296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441009))) (node (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 15435874390) (lf 11745452199) (lf 11745452199)) (node (lf 5436465225) (lf 6272568606372032331796) (lf 5436465225) (lf 5436465225)) (node (lf 206716307144792) (lf 7674728331454972461094) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7748434236364146507923) (lf 123154631475296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 918834384642572342) (lf 16644571321) (lf 16644571321)) (node (lf 122060489244874) (lf 828747003898052630) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227927) (lf 7969885257028256448574) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638235) (lf 85770363387932) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695649) (lf 1117004865827602504) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892579) (lf 8191327228716233981974) (lf 1892579) (lf 1892579)) (lf 3293511)) (node (node (lf 15235063971) (lf 1026943867054456872) (lf 15235063971) (lf 15235063971)) (node (lf 5973352521) (lf 101166210834470) (lf 5973352521) (lf 5973352521)) (node (lf 130857723052202) (lf 7305793446681575456800) (lf 130857723052202) (lf 130857723052202)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 125352782102568) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500821782538) (lf 999913474338046032) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 893005) (lf 7674737335355692335136) (lf 893005) (lf 893005))) (node (node (lf 112710479126669) (lf 16643981323) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 7305586274501646270484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905775325369) (lf 7969930279830390702118) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3556941829) (lf 837755296490520604) (lf 3556941829) (lf 3556941829)) (node (lf 11585104751532957843482) (lf 1116992771199664182) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321755) (lf 6051252714582900473878) (lf 6510321755) (lf 6510321755)) (node (lf 3490073) (lf 1071984267414585406) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638229) (lf 9150593952646429409308) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595480224) (lf 8456421448) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 6272613645666841002010) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 1335431) (lf 85771235426332) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 12214403126) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140421) (lf 1044916486805815308) (lf 51132727140421) (lf 51132727140421)) (node (lf 202317522370640) (lf 7674593222366639472676) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1695889) (lf 981884780365135883) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 102260353220660) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7674566191972782178324) (lf 14698569875) (lf 14698569875)) (node (lf 1711434936395595868) (lf 7305793455477668479024) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 819742003734659206) (lf 112160655638556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565801365660) (lf 9150566945342316298294) (lf 105565801365660) (lf 105565801365660)) (node (lf 105784551419033653416149022) (lf 7674584207470803320854) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 1044949476047454278) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 100059182432296) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 112158642454604) (lf 15235342531) (lf 15235342531)) (node (lf 1062975421309026468) (lf 909828290133966874) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 9328558120) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 12885491776) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027697860) (lf 7305631306099873546252) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 7305793448880598712356) (lf 2023603) (lf 2023603))) (node (node (lf 270353) (lf 9060401224) (lf 270353) (lf 270353)) (node (lf 11437512780695877238806) (lf 8456306740) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 7674638249566820237332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 972881985465417790) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 819740898920677404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 981886979388653626) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 7305703369191469744150) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408183)) (node (node (lf 4362346525) (lf 864793387331960872) (lf 4362346525) (lf 4362346525)) (node (lf 15369543813) (lf 1117015860944044118) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526599) (lf 7305649331493499338784) (lf 131407143526599) (lf 131407143526599)) (lf 3457381))) (node (node (node (lf 598057) (lf 12482723851) (lf 598057) (lf 598057)) (node (lf 7449485359) (lf 1032264) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 7969885229540465754124) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 855785095410728998) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 119856096297046) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 125352782102580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1044943975133790228) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 972888582535184458) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 1008892084880998428) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 8486484164185122619456) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976446263456) (lf 7969876227838769135638) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473729)) (node (node (lf 8265006124671624773776) (lf 981896874993221672) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457663250566) (lf 9150621013826612281444) (lf 126457663250566) (lf 126457663250566)) (node (lf 15638249700) (lf 855785095008075808) (lf 15638249700) (lf 15638249700)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 12885426228) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410282221763) (lf 6051198665889813790732) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 7674755349754201849888) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 9060286516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132681310224) (lf 136354743648356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322190992) (lf 1044917586854330388) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136904835801273) (lf 909828291207708714) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 85767678656540) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 8265060179407863906358) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 7010483406417541988374) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 1044943978355015748) (lf 3326235) (lf 3326235))) (node (node (lf 846764701413228692) (lf 12214255656) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4765294659) (lf 1117012562409111624) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 7674566195271317061658) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440973))) (node (node (node (lf 1597579) (lf 819740897712504843) (lf 1597579) (lf 1597579)) (node (lf 10847144912192706764834) (lf 125356540198966) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100344827939109294114947084) (lf 7231799293808627335180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007735) (lf 828759099465662500) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 1026920777309929483) (lf 1302663) (lf 1302663)) (node (lf 837769598262853778) (lf 102263037575220) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564237461) (lf 6125057704176870785044) (lf 14564237461) (lf 14564237461)) (node (lf 17181802684) (lf 7674737344151785357360) (lf 17181802684) (lf 17181802684))) (node (node (lf 5972959255) (lf 125354795368476) (lf 5972959255) (lf 5972959255)) (node (lf 69823350956087) (lf 1035927978309894198) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373646) (lf 828753600967917590) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 1071984267951456326) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 5771788328) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 9150566957436944203852) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1044942876024799258) (lf 61029808136231) (lf 61029808136231)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 102263909990440) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 123158187999296) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062963875027648652) (lf 828753600296828940) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 135255098540210) (lf 7969885242734605287460) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 125351037042699) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1026932871938015284) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 936849887495585812) (lf 6510288983) (lf 6510288983)) (node (lf 3318163) (lf 891820490707484740) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 8412535038512355262492) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 981886981804605498) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944727638820388896) (lf 855785094336987158) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391803)) (node (node (lf 6510092321) (lf 1008908577555300392) (lf 6510092321) (lf 6510092321)) (node (lf 56629748359235) (lf 126452293746774) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941351) (lf 6494001599448057430048) (lf 135805726941351) (lf 135805726941351)) (lf 3457383))) (node (node (node (lf 221195) (lf 589835) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 125358016593996) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 8191327223218675843084) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 936849888703545382) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 125351037157387) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8264979114614571089974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1044949472692011028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162383) (lf 999917876880851032) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 85770363273244) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744817) (lf 8486511185782886891584) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 7969885235038023893014) (lf 1859683) (lf 1859683)) (lf 3195205)) (node (node (lf 2617548835) (lf 112158642372648) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 936830094608564244) (lf 4899528773) (lf 4899528773)) (node (lf 16040960171) (lf 936849888300892192) (lf 16040960171) (lf 16040960171)) (lf 3252619)))) (node (node (node (node (lf 9518817198302440800260) (lf 3441023) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11074289796) (lf 14630469684) (lf 11074289796) (lf 11074289796)) (node (lf 14698504387) (lf 828743704692031500) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 1044949473497317408) (lf 8523735119) (lf 8523735119))) (node (node (lf 647185) (lf 9328836660) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 16644030584) (lf 105564995960976) (lf 105564995960976)) (node (lf 123159329734800) (lf 7453178241490100633620) (lf 123159329734800) (lf 123159329734800)) (node (lf 1121531562716496056) (lf 855785096081817648) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5838725143) (lf 1035913683047612444) (lf 5838725143) (lf 5838725143)) (node (lf 855787295844221098) (lf 918834387998048310) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701915) (lf 7969714098252183502870) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 1044949475913236548) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 13690830888) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 1117015860944044104) (lf 6644359235) (lf 6644359235)) (node (lf 125909316706469) (lf 8191102050933888303130) (lf 125909316706469) (lf 125909316706469)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 85771235688476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 12482838586) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 6125012663782550487052) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007715) (lf 7969786163542802956324) (lf 1007715) (lf 1007715))) (node (node (lf 1695903) (lf 102260353220619) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 1035933474257109044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14094467220) (lf 7674584206371291693076) (lf 14094467220) (lf 14094467220)) (node (lf 14093884496544902398014) (lf 7969930285327948841008) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 729121) (lf 819740897712701468) (lf 729121) (lf 729121)) (node (lf 96111964126363120197550110) (lf 1008908577555415098) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269275294) (lf 7969741119849947774998) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211569) (lf 1044953874765119568) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 837769590141796392) (lf 12819095707) (lf 12819095707)) (node (lf 11953832472922519257092) (lf 1008918475173527628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608643271) (lf 1044949473094664218) (lf 128108608643271) (lf 128108608643271)) (lf 3375457))) (node (node (node (lf 882795696851353733) (lf 9060401192) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11745452195) (lf 12885934144) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 7969759128750899150860) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8191327236412815376420) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 981896874993221643) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 125351037157428) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 7305766418486741418004) (lf 66526963769417) (lf 66526963769417)) (node (lf 3514795) (lf 999906881764573252) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 8412553052910864777244) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 918839882200711232) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 972878684648833046) (lf 141302345490641) (lf 141302345490641)) (lf 3522875)) (node (node (lf 123708011454623) (lf 1008911876090232872) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687883331) (lf 8486529214475047567450) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394278) (lf 1044926383752790048) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342703))) (node (node (node (lf 1269899) (lf 704523) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 14630469718) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 5903633724897170210836) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 1071957877524906022) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 1026940568519524363) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 8265006136212335362102) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 5903651740395191353366) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 7305793463174249873470) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875817996) (lf 8486421093999130017820) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115557105825) (lf 981896874993221704) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876195) (lf 7969930271034297679894) (lf 1876195) (lf 1876195)) (lf 3211591)) (node (node (lf 11208532131) (lf 8456421416) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 936838890701586468) (lf 48933703852101) (lf 48933703852101)) (node (lf 15235375275) (lf 1071957877122252832) (lf 15235375275) (lf 15235375275)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 9060024331) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 16643981364) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 7453151215494289850380) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911023) (lf 1044957170078826528) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187979) (lf 837769595577647158) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1008906378532012084) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 828750302298767380) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 936849889374634032) (lf 1007675) (lf 1007675))) (node (node (lf 819742003734659206) (lf 100066027552796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 100064014549046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 6125057705276382412822) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 7969903275824812474438) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 15301640232) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 126452293746760) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 8781442897289941483546) (lf 130307497435301) (lf 130307497435301)) (lf 3408215))) (node (node (node (lf 303109) (lf 1008892084880637963) (lf 303109) (lf 303109)) (node (lf 1035923583015338118) (lf 123157785346106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 7453178237092054122508) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 891813892295540772) (lf 679987) (lf 679987))) (node (node (lf 139277) (lf 102263037575179) (lf 139277) (lf 139277)) (node (lf 34638307581975) (lf 123151745351732) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 7305658332095684329492) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 1071984266475061296) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738740763) (lf 85767678754844) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405471) (lf 102263037689914) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 7969759134248457289750) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 1071984269159415896) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 1008906378532012072) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 1026940568519524438) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777063) (lf 6125057710773940551712) (lf 131407277777063) (lf 131407277777063)) (lf 3514795))) (node (node (node (lf 335877) (lf 425995) (lf 335877) (lf 335877)) (node (lf 1433647) (lf 15033172040) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 999900281742016524) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447))) (node (node (lf 936845490254913676) (lf 1026932871938015243) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015642742935) (lf 1035947767908483124) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 7453376399873705295892) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 972886383511928902) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539944263818) (lf 8486367050803601473564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 1035933474257174592) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709622460577) (lf 7305766419586253045782) (lf 123709622460577) (lf 123709622460577)) (lf 3309887)) (node (node (lf 123708011454609) (lf 125351037042728) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511682) (lf 9150612004428334268512) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870067985174806694) (lf 828759099197227040) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393))) (node (node (node (lf 9887580933094851559428) (lf 15033171979) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819226795) (lf 1032278) (lf 12819226795) (lf 12819226795)) (node (lf 5436448841) (lf 6493929535256949604372) (lf 5436448841) (lf 5436448841)) (node (lf 141303956299993) (lf 8191237165519779430438) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1220629) (lf 1117018059967332363) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 981884780365283382) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 7231817313704694988822) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 1044943977952362558) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 8265123215508996046876) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 119852807929928) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007363) (lf 1044953870872805398) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 11476983971) (lf 1035951066443415592) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 909820591472197674) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 129757540335786) (lf 7674728328156437577760) (lf 129757540335786) (lf 129757540335786)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 136347898544168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 5534689831825006821388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693645) (lf 7969885240535582031904) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 16644137080) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 7674521155976508391444) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956185305) (lf 1044949473899970598) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312403) (lf 864776894657396764) (lf 10537312403) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 100064014434358) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 6125039690877872898070) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 7674737355146901635140) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638221) (lf 1008892086894460956) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933327044768) (lf 1008926169741606984) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 828750302701420570) (lf 55531981545509) (lf 55531981545509)) (lf 3293515))) (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 112162400469046) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 8781316788803793485836) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522370608) (lf 7969741127546529169444) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1302667) (lf 981884783653765174) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 981886979388424244) (lf 12282388627) (lf 12282388627)) (node (lf 14564352197) (lf 7969714097152671875092) (lf 14564352197) (lf 14564352197)) (node (lf 2105581) (lf 7674728336952530599984) (lf 2105581) (lf 2105581))) (node (node (lf 2214780949) (lf 10469687324) (lf 2214780949) (lf 2214780949)) (node (lf 1564735) (lf 8412724203990356328502) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 7969732112650693017622) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408169) (lf 8191327255104513048646) (lf 3408169) (lf 3408169))) (node (node (lf 6375596055) (lf 102258474123304) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8265123241897275113548) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070777794724) (lf 936849887898239002) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 100064618266664) (lf 2483200005) (lf 2483200005)) (node (lf 2751782949) (lf 112163071557696) (lf 2751782949) (lf 2751782949)) (node (lf 936861435992506508) (lf 7969714092754625363980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 7674728330355460833316) (lf 1859795) (lf 1859795))) (node (node (lf 401425) (lf 123154362794056) (lf 401425) (lf 401425)) (node (lf 105015777091763) (lf 112155958018100) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 8781442893991406600212) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 999903583229689918) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 7527091322972686172188) (lf 87421711769747) (lf 87421711769747)) (node (lf 7084410014100092207262) (lf 1008908577555529786) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944728738600517664) (lf 7674638250666331865110) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424567)) (node (node (lf 6509830173) (lf 102259413696552) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878448541828) (lf 123153758814294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526567) (lf 7969732118148251156512) (lf 131407143526567) (lf 131407143526567)) (lf 3539301))) (node (node (node (lf 1188989886728896516) (lf 12483387450) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 3154468903) (lf 13690912844) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1044943974596919308) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 882806693175001126) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 123154362794070) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 1117019159478976564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 7674755343157132083220) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 972891881070067792) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 1026906483658915868) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564909216) (lf 8191237156723686408214) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3506497)) (node (node (lf 1008911880453079184) (lf 1008918473160097832) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177349128326) (lf 1117018060370149476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644907238) (lf 882806692772347936) (lf 16644907238) (lf 16644907238)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 589876) (lf 55528894275589) (lf 55528894275589)) (node (lf 13758980291) (lf 6124985642184786214924) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 1044946174962384928) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379338) (lf 4832264203) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12886352046) (lf 15301853284) (lf 12886352046) (lf 12886352046)) (node (lf 114912791199888) (lf 6125012668180596998164) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153058410315186392) (lf 936849888971980842) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3691175955) (lf 981870486713860124) (lf 3691175955) (lf 3691175955)) (node (lf 105015911276699) (lf 8412634131997808754742) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241755165) (lf 7231844335302459260950) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 1044946177378304068) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413228684) (lf 12482723880) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5033730115) (lf 119855223881800) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382180388) (lf 1044923084815204378) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3457357))) (node (node (node (lf 1335443) (lf 819740903416971292) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109426215) (lf 126456051843126) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100344827939107644646129676) (lf 7305586270103599759372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974947) (lf 7231916400593078714404) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 102263641669690) (lf 1433735) (lf 1433735)) (node (lf 29140480991253) (lf 105557948629044) (lf 29140480991253) (lf 29140480991253)) (node (lf 14497235140) (lf 6493992585651732906004) (lf 14497235140) (lf 14497235140)) (node (lf 69826438225983) (lf 7969885249331675054128) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 729111) (lf 126454307012636) (lf 729111) (lf 729111)) (node (lf 69823350956079) (lf 864793387868880954) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708908190) (lf 7231871356900223533078) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 1044949476315889738) (lf 3260715) (lf 3260715))) (node (node (lf 12819112095) (lf 125351036878888) (lf 12819112095) (lf 12819112095)) (node (lf 55530236715075) (lf 8412724216084984234060) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219142) (lf 8191246166121964421146) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 9060286504) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1044926382410612748) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 1044943976207532068) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 126452897726536) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 112158642372660) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 972878684514615316) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 909834889216999492) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 837755297430192156) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144030826654) (lf 8412724206189379584058) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025179345) (lf 882806692101259286) (lf 123710025179345) (lf 123710025179345)) (lf 3440955)) (node (node (lf 87046201075363972919820304) (lf 1026922976333217832) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 136347898544214) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 828753601639006240) (lf 131407143297191) (lf 131407143297191)) (lf 3260783))) (node (node (node (lf 352267) (lf 1138760) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 126457528238156) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1044953870201716748) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 972878685722574886) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 136348502523990) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 8412553067204515938358) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 8191327227616722354196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 127557845844056) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521685) (lf 8043699236229295472668) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744801) (lf 1008911878103760960) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 8191246163922941165590) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 2885984291) (lf 123151745466408) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 765696607303057434) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906463915) (lf 972878685319921696) (lf 15906463915) (lf 15906463915)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 15302172834) (lf 15033172020) (lf 15302172834) (lf 15302172834)) (node (lf 8043708269824413548682) (lf 7010429357724455305228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735087) (lf 8191327234213792120864) (lf 8523735087) (lf 8523735087))) (node (node (lf 647199) (lf 119852807651339) (lf 647199) (lf 647199)) (node (lf 12886352016) (lf 100060390408244) (lf 12886352016) (lf 12886352016)) (node (lf 1728595) (lf 6051252713483388846100) (lf 1728595) (lf 1728595)) (node (lf 1153058409375531192) (lf 882806693846089776) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5838921751) (lf 1116978477548240924) (lf 5838921751) (lf 5838921751)) (node (lf 855787295844221082) (lf 981884780365398070) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 8191075027137100775446) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 8191327254005001420868) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 704552) (lf 2214846491) (lf 2214846491)) (node (lf 6644392003) (lf 123153758814280) (lf 6644392003) (lf 6644392003)) (node (lf 130307766132933) (lf 828755800259641370) (lf 130307766132933) (lf 130307766132933)) (lf 3244369))) (node (node (node (lf 1089541) (lf 85767678558219) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 112162668904506) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 6272586616372495335436) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007667) (lf 1044931881579446308) (lf 1007667) (lf 1007667))) (node (node (lf 1695919) (lf 102263910219834) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 112155286896692) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14497120404) (lf 7969732111551181389844) (lf 14497120404) (lf 14497120404)) (node (lf 14093884496544365527102) (lf 8191327243009885143088) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1261056276323024916) (lf 864776894657495068) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 96114251522628260181950494) (lf 1026922976333332538) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610177917086) (lf 1044926383081701398) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375413) (lf 1044957173300052048) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 864791188308672552) (lf 14966579355) (lf 14966579355)) (node (lf 11953940559313576148996) (lf 8486529206778466173004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608643239) (lf 8781587012478017601562) (lf 128108608643239) (lf 128108608643239)) (lf 3408225))) (node (node (node (lf 1237127) (lf 9328836648) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 13690830920) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 1044928581433901068) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 1044953871812329508) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 981896878281670732) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 126450683002932) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 1044939577087213588) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 127556503666756) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 864776895194464284) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 981890277923422272) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 999900282413105174) (lf 123710025113761) (lf 123710025113761)) (lf 3211583)) (node (node (lf 106113677893777) (lf 1026926274868150312) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027664488512367419458) (lf 9150612001129799385178) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8781695141208057757862) (lf 828755800662294560) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375473))) (node (node (node (lf 1400971) (lf 1138774) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 15033172054) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 6051207677487115059220) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 1044939578295173158) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 119855223881739) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 8486367065097252634678) (lf 16644513974) (lf 16644513974)) (node (lf 122610245001371) (lf 6125012669280108625942) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 7969876249829001691198) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 9150503880653881835548) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 1008918473160097864) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 8191291199919214952470) (lf 15369789635) (lf 15369789635)) (lf 3227975)) (node (node (lf 11476967587) (lf 1008926169741606952) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 972867687720615972) (lf 5436416069) (lf 5436416069)) (node (lf 130857723248842) (lf 7969849211738563002400) (lf 130857723248842) (lf 130857723248842)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 9060286475) (lf 1597573) (lf 1597573)) (node (lf 15302172804) (lf 1032244) (lf 15302172804) (lf 15302172804)) (node (lf 44535388921869) (lf 7674512144379207122956) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 1071984265401319456) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 100064618414134) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 1035927976698888244) (lf 3557187603) (lf 3557187603)) (node (lf 1728707) (lf 7010483405318030360596) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 972878686393663536) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 102265050841116) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559227) (lf 8265123229802647207990) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 6493992586751244533782) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 1044946177512521798) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 15435874344) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 136347898544200) (lf 15235326147) (lf 15235326147)) (node (lf 1062977070778040516) (lf 855785094605422618) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424599))) (node (node (node (lf 565253) (lf 1105960) (lf 565253) (lf 565253)) (node (lf 1035927981061849222) (lf 125356808634426) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 8781343810401557757964) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 936849888569327652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 105562176553024) (lf 2214731789) (lf 2214731789)) (node (lf 65424633159703) (lf 125351037042740) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470535) (lf 7674593213570546450452) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303889002688) (lf 891817192172601406) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85231410240267290920763402) (lf 981870486713958428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 8043699252721969889338) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 8191120063133374562326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 1071984269562069086) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140627843104918) (lf 1026920777309929512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369609413) (lf 1117012562409111638) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288199) (lf 6272631663363885400096) (lf 135805324288199) (lf 135805324288199)) (lf 3375461))) (node (node (node (lf 598021) (lf 1138740) (lf 598021) (lf 598021)) (node (lf 3288719403) (lf 15301640264) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 127555697999884) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7305703377987562766374) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1035940073810214988) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 119855223881780) (lf 135802505322663) (lf 135802505322663)) (node (lf 16644833497) (lf 7674737328758622568468) (lf 16644833497) (lf 16644833497)) (node (lf 3227913) (lf 999907981276201030) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 864776898818342940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691421881) (lf 1116998268757803072) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441441) (lf 7969849206241004863510) (lf 141302345441441) (lf 141302345441441)) (lf 3350935)) (node (node (lf 864779649745649808) (lf 136347495497768) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263053914246) (lf 1026943868799320160) (lf 113263053914246) (lf 113263053914246)) (node (lf 136904835916005) (lf 7305703374689027883040) (lf 136904835916005) (lf 136904835916005)) (lf 3482023))) (node (node (node (lf 81000833945388945089052676) (lf 15033524320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 828744804740546580) (lf 6510223437) (lf 6510223437)) (node (lf 141303956299961) (lf 7674737338654227218470) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3556941843) (lf 10469310492) (lf 3556941843) (lf 3556941843)) (node (lf 34638576050203) (lf 1008906378532159542) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 7305604289999667413014) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293463) (lf 7969930293024530235454) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 9150566931048665137180) (lf 103914386186389) (lf 103914386186389)) (node (lf 7121298999747529801888) (lf 123151745466440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 8781623039076013375510) (lf 15504007331) (lf 15504007331)) (lf 3490121)) (node (node (lf 12013854883) (lf 1117015860944044072) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 114361558327376) (lf 1663051) (lf 1663051)) (node (lf 130857051963562) (lf 7969876233336327274528) (lf 130857051963562) (lf 130857051963562)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 12214255668) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 5682263784414951669772) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941733) (lf 8191246169420499304480) (lf 1941733) (lf 1941733))) (node (node (lf 702640716170477700) (lf 1032203) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719401) (lf 136354475212896) (lf 3288719401) (lf 3288719401)) (node (lf 123709085556881) (lf 7969669061156398088212) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 8191327237512327004198) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 85766739132444) (lf 10537312389) (lf 10537312389)) (node (lf 105016045559963) (lf 918834385313693750) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869853) (lf 6493974572352735019030) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 7969885260326791331908) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 1026906485403975708) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602263833815416992) (lf 1026940568519524424) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134604257418382426180) (lf 7305631313796454940698) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342667))) (node (node (node (lf 1204363) (lf 10470121500) (lf 1204363) (lf 1204363)) (node (lf 10846928735012546469922) (lf 119858981978166) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 51132727140365) (lf 5903633720499123699724) (lf 51132727140365) (lf 51132727140365)) (node (lf 202317522141232) (lf 1044926384021225508) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1433739) (lf 1008906378532012043) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 1008908577555300404) (lf 12550824099) (lf 12550824099)) (node (lf 14564352149) (lf 8191075026037589147668) (lf 14564352149) (lf 14564352149)) (node (lf 2105533) (lf 7969876242132420296752) (lf 2105533) (lf 2105533))) (node (node (lf 188437) (lf 119857237147676) (lf 188437) (lf 188437)) (node (lf 35738356244535) (lf 1008906380545622070) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 1044925283570057238) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 1044953874094030918) (lf 3457321) (lf 3457321))) (node (node (lf 6375858207) (lf 105557411659816) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 8412697194487219961932) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 972878684917268506) (lf 1892455) (lf 1892455)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 100059182333963) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 12885606464) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027697804) (lf 6272631652368769122316) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 1044942876695887908) (lf 1859763) (lf 1859763))) (node (node (lf 663569) (lf 123154631229512) (lf 663569) (lf 663569)) (node (lf 101717107957927) (lf 981896874993221684) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 882806691967041556) (lf 53332287348809) (lf 53332287348809)) (node (lf 3252619) (lf 127556101013566) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 8043600157037493141532) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327662) (lf 102263037804602) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12986944728738600452128) (lf 7969786155846221561878) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522871)) (node (node (lf 53328528777233) (lf 918836583665713192) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 1117018059967332438) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 8191093047033168429088) (lf 127008828350631) (lf 127008828350631)) (lf 3359079))) (node (node (node (lf 1138699) (lf 12885426187) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 119860458373196) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1044946173620207628) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 891813892429758502) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 123151745466379) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 837769591081353270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961290) (lf 7969930269934786052116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293453) (lf 999913478834339920) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 1035913683047874588) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 981890280339488832) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564843680) (lf 1044942875756363798) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3522881)) (node (node (lf 1008911880453062800) (lf 1026932871938015272) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453701) (lf 909804098797781004) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644907236) (lf 891813892027105312) (lf 16644907236) (lf 16644907236)) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 10773132748219717271556) (lf 13690830900) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14698520779) (lf 6272559594774731063308) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 7969930276531855818784) (lf 8523735143) (lf 8523735143))) (node (node (lf 918820095354028164) (lf 9328721972) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11879694480) (lf 136354877866086) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322190992) (lf 828747003763834900) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315186360) (lf 999900283755282474) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838659603) (lf 1008892084880736284) (lf 5838659603) (lf 5838659603)) (node (lf 105015911211163) (lf 8486421108292781178934) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7305631311597431685142) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7969930296323065118788) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 12885426216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 1026943867054456904) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 7453223280784909303834) (lf 128108474425541) (lf 128108474425541)) (lf 3490125))) (node (node (node (lf 1597587) (lf 837755296490422283) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109418018) (lf 12214845494) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912724082885) (lf 7674521151578461880332) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 7305703376888051138596) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 102259413696523) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703204) (lf 981890277923356724) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14497235092) (lf 828752501322055700) (lf 14497235092) (lf 14497235092)) (node (lf 14093884496544902529118) (lf 8191246178216592326704) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 270357) (lf 136349911810076) (lf 270357) (lf 270357)) (node (lf 69823216705591) (lf 8265006138411358617658) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269373598) (lf 7305658333195195957270) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309867) (lf 1044953874362466378) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 126450682724392) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150531) (lf 8486511192379956658252) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219110) (lf 1044943975536443418) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 9328721960) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 126456722931776) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 828755799320117260) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 7969930278730879074340) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 112159246434380) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 119852807929908) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 999900282278887444) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 7527109337371195686940) (lf 120409073885339) (lf 120409073885339)) (node (lf 860289795624386718) (lf 1008908579568877626) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490649) (lf 891813891356016662) (lf 141302345490649) (lf 141302345490649)) (lf 3473723)) (node (node (lf 106113677910173) (lf 1035930175722176552) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151028807) (lf 8412724223781565628506) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 7305658338692754096160) (lf 135805189808295) (lf 135805189808295)) (lf 3285391))) (node (node (node (lf 614411) (lf 13690830859) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 136353133035596) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1071984264059142156) (lf 16040714443) (lf 16040714443)) (node (lf 136356019617974) (lf 999900283486847014) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10403111059) (lf 8456421387) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 8486340043499488362550) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825607806998102042) (lf 1044953870738587668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244303) (lf 1071975470918910040) (lf 3244303) (lf 3244303))) (node (node (lf 10477894764999764770828) (lf 8265060165114212745244) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557171377) (lf 1035933475868033088) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806339) (lf 1044943975268007958) (lf 6778806339) (lf 6778806339)) (lf 3342661)) (node (node (lf 2886000675) (lf 125351037157416) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 909811795379175450) (lf 5436416071) (lf 5436416071)) (node (lf 16040878251) (lf 999900283084193824) (lf 16040878251) (lf 16040878251)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 15301640244) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 7231790286609372577804) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 1044953871543894048) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647215) (lf 119856096297012) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 918834384642424884) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 6125039689778361270292) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 891813893100847152) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044239291965458) (lf 85770363011100) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 855787295844155546) (lf 1008906378532274230) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690001951) (lf 1044923084546768918) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227941) (lf 1044953873959813188) (lf 3227941) (lf 3227941))) (node (node (lf 2214846487) (lf 14630469672) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 1117018059967332424) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 7453250302382673575962) (lf 130307766132901) (lf 130307766132901)) (lf 3342673))) (node (node (node (lf 106501) (lf 85771235803164) (lf 106501) (lf 106501)) (node (lf 127005875364007) (lf 12482953274) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 828747003226963980) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 855785095276511268) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 981886979388424203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 5771952180) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 8781388850795878055956) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018081) (lf 8781623053369664536624) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 85766739230748) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 1035930175722291258) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 7305676347593705472022) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1071984268622544976) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 100060390408232) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 9150611993433217990732) (lf 13758931139) (lf 13758931139)) (node (lf 135805726957799) (lf 1044953871141240858) (lf 135805726957799) (lf 135805726957799)) (lf 3440993))) (node (node (node (lf 1368199) (lf 123154362794024) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 704584) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 936849886958714892) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 1044957170347261988) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 1008918473160097803) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 8456421428) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 7305793440084505690132) (lf 8120967257) (lf 8120967257)) (node (lf 3383707) (lf 909835988728627270) (lf 3383707) (lf 3383707))) (node (node (lf 6862900449933387776138) (lf 864776896133988380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 1008911876090298432) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490593) (lf 127555698081814) (lf 141302345490593) (lf 141302345490593)) (lf 3244351)) (node (node (lf 123705863938193) (lf 105561572507688) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106405347394) (lf 1026940570264436826) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9076843046387410583718) (lf 7305676353091263610912) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408241))) (node (node (node (lf 1663115) (lf 14630469643) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 15301640278) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 6124994653782087483412) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 7305793449980110340134) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161240211) (lf 119856096591962) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 864791192469504054) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 6272586621870053474326) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7674737351848366751806) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 1008892084881113116) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 1035940071326974024) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 1044949472826228758) (lf 15369789603) (lf 15369789603)) (lf 3260743)) (node (node (lf 12013838499) (lf 119855223881768) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 101166210785318) (lf 5973286981) (lf 5973286981)) (node (lf 130857723248810) (lf 1044939577892519968) (lf 130857723248810) (lf 130857723248810)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 9060401163) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 7969660049559096819724) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976913) (lf 828753601907441700) (lf 7449976913) (lf 7449976913))) (node (node (lf 1302673) (lf 100064886849590) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 100064014286900) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 7231844334202947633172) (lf 1728659) (lf 1728659)) (node (lf 1007709) (lf 127555698294832) (lf 1007709) (lf 1007709))) (node (node (lf 100065692762246) (lf 105563585773596) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107357) (lf 8412697182392592056374) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451359) (lf 828752501456273430) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 7969930297422576746566) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 16643981352) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1008918473160179788) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 882806692369694746) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 327691) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 126456320278586) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323533) (lf 6272613637970259607564) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 972878685588357156) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 105562444988480) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 126450682888244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 7453250299084138692628) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 909831590682116158) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 1008892084880834588) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 8265060181606887161914) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332555735073) (lf 828759098526138390) (lf 53332555735073) (lf 53332555735073)) (lf 3522869)) (node (node (lf 1318945) (lf 1035927976698888232) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 119855223881814) (lf 13758931077) (lf 13758931077)) (node (lf 135805324288167) (lf 6493992592248802672672) (lf 135805324288167) (lf 135805324288167)) (lf 3391845))) (node (node (node (lf 335889) (lf 12214255627) (lf 335889) (lf 335889)) (node (lf 3288719399) (lf 15435874376) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 7305793435686459179020) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 7969786164642314584102) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1117004867103031372) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 123153758814260) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7969885233938512265236) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 127556637884486) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 918820090991411228) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421873) (lf 105561572573248) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345375905) (lf 7305793441184017317910) (lf 141302345375905) (lf 141302345375905)) (lf 3408193)) (node (node (lf 1008894837821505680) (lf 8456306728) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177349128326) (lf 1035951068054077536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 7969786161343779700768) (lf 136355080093924) (lf 136355080093924)) (lf 3506545))) (node (node (node (lf 9887797105876965343236) (lf 15301640203) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (node (lf 6510223433) (lf 7010438369321756573716) (lf 6510223433) (lf 6510223433)) (node (lf 136905775456473) (lf 7969885243834116915238) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004465171) (lf 85765396955164) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909034) (lf 1026920777310076982) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410617757850) (lf 7453178242589612261398) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326231) (lf 1044953873557159998) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 8412724189696705167388) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545776) (lf 125351037157448) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 1044957169407737878) (lf 1859779) (lf 1859779)) (lf 3162443)) (node (node (lf 15235080355) (lf 123153758814248) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 118759604838488) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 8191237162221244547104) (lf 1941613) (lf 1941613)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p33521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ee04f80a30a691bc623885da81331bc404c50b981b242de23380b68d9b1b3403f50b584ee0a4a859c98f131a0ca44d050b180da1be2857c7710db142b603786cb210d42ae3f087690ece0d6a854c7050ee5429e02b85c107c542961c78404a01b403404c50a384ca3fd2850c7730f031ff43c0509f80ea09c405b509d81aa077a84dc05704e602da84cc3f50905423e0cf806b211d425e0519095816a0a3a849c4670a69424623a8534a11f038c846c2bb0df1422e01b807ea113028c1495087889e0e3c842c3ef07ad1bbe3778098a1071b3403d46ef8dde420636e80648deb1bd404c507f813e41f6058828e8dd71bac04c4b678d5a0d4c2718b66a0f7087411447598eb2026283cc68b05e51f9640187e50c7941de03d86e78dce1c824d9c329136541d62ad8490a0e70134084500da01a08b23acc6f10f9e1d62376c01301321bb4360472f8f5e1cba838c0e720d9047e02a811ea0df02d4248506d80aa06e408e506980aa039c834476d8fd61db2835c05520d306ac08e477b8eba1dea833c1811f391b363668098a0cb0124831c1f504253ffe17e80991ffe04f2830d04d06b5401e0f99006a05f0134817505f8dba1b8a127c2fd049d417628184970a2213a282dc51117b94166036824ea0af40fc82ac24b0e4e1fd281fc64d207d414e19483548e97200c3a5472d8f9e1cb23cbc7970eba1ba21eec05908ca0e5c1ee46e78f5e1b9a828c2730525413e32a85130e8d41363f88760a0971ebc364504984e608e2823c675208b1a8c3f788031001410e1de85a28e4f1f74393504180aa039c08f44938926151281fc6550ce940f640887a590061e9281dc5dd0b3d40e614483548fe31fcc3f846f38de602627cbc65105360ac2394c7291f2e0a2a359c65f0a2a1aca81bc29b055d40d60d9834ea0670a7c1978300a013033c804480d901e20347ec47498c9a0a6c1808749101e1fb433a503188d202da817c1f304253fc604f80a51fe11cae12880990dda1caa816c7fb0e5140ae0f785ab045d40a63f5871ca04f06dc16681208dbb1fac36e412180aa048237cc0990df2045a812c80f0e91408e06b855b03c94086059834ea03f19441578fd70ce91b863fe86e08daf1b5c35947bd9e9a1ef280ec71b20371ff4395500da01a1c72805c1d9070d1c660ca8165013201f4366c6eb0ff61b7a365c77b01321b3437a46bf8e321c8435f86cb0db21de480547758dde0262363c0990dd61bbc35f86c70db21dd4805d00b00c940663f58774a02f07bc1145015871e12fc1ed501380f60a2c37087fd0e65404603b900f88c602da37cc6f9201b1fac377500b800a0f5a804c07103023fc2803c27f00ae0b2c11c50058f9e1c1a801c20b17813fe67fc8718a0031fec38c47058ffa1c123b8c7fb0ee13ffe38286ed8ffa1bb2361c13f0e0a1b0c7fec6ed01313fee1b4834a82b701cc0ad471f869e09d41c3411b81ce046a37dc6fb0f9e1c7a7fcc7fb0db13fde3658720843b1c8404c86cb0de5085610a801b04393fd60f782269fe70a2c04c87310ff61baa7f8c047010d3fbe04f8fed81420d3a7f5c05704fe07cc11d47db8c4a1b4636887da9fd3196453d4fe78caa1ac47a7cf4f0ce53f9602c839707c13d4600e803104251b5e40686d70fff1ffc351415f80e6057a1a4c6551ea10d1e1a480b1068d3f8e059834a8e8f134c23f8fa88dab1b543a34fc39f861d220ffc1fd03fe192a7dcc3211f713f8628581c50a893f7e041844a9fbb195c3394fdb827205c27ecc6551f8d3f5e3f7873790061cda367c7f10d9e1d841aa4fd5893612ba7e9c1bb1f920d2a7e8c66b0d720bb43484fcf9f0a00ca7e6c1f50092085a7e5c6610d651d0640787409f9302d42994fc78d2e1aca39cc73906ae1b3c3b04fc5901a3f0e40787349f830ac47c3c6a31f0e1ce2381c11505811b4e36987028f47203c3d14fbf83b215a27dec6cf0e8a0b023ccc80f0f311c363868fbb8fe61ce27dcc1d5010606327dbc66709963ed608a84c29f6709ec12c4fb18c160ef42214faf89b61adc3464fad8c12103c2214fab8d2e1abc311880d101e1f527d4c6731f4f150c249c7f10fe61eda244c4890146124a7d2c66106560afa7d1c1f703ea0c627d0c1f504b13e7e18e8a349edf0e7c7b74f9d81ce04227cdc6b70d293e66084802d04313e5e3fd87309f2b028c05981de9f2701641ee4f918eee3e3e3e786fa87bf0f7c7c6c5b30b7a192a7c5c0a9015e00ca7c4c6a30f823e1e3f988049f0b07dc0fc864a9f07016423583dc9f0311d405b4f7f835e14b22a3c6690d25079e289854683c3079c04f81e09efb15547bdc46709213de62f385e30cd2192a7bbc373052303541484f7581aa3dce1ba82929ee309dc30e4f6f80ee11ac20a4f6d8abe1aaa7b5c5530d553da635d86aa9ec701dc1cc8f629ecf1194297c059072e0f7a295c52f016614aa7b2c1af0aaa119c2984f63885e118c20a4f6188ca0f727afc6a306aa2004401875e8cef196c26b86769ebb0c843554f5b89ce1a8c3d1880f0ffd3d660fd82589eaf193433a85891eab1fbc3dfc8030f7d3d4e28184e89ea319d43588f4f8fda3d36407880c9e97193432c84d10ced3d2607b81589e8f193426986789e8b193432d86769e87127424f80329e8307ec13c82409e7f140c34c8511092e139a214c6030a1210a2339c64d0ce5) (ReplayFast.packedGroup 6 0xc0a8d7c6030fcd46b635d8560a3570a6419582c08e9b1d347dd8f96a35319543268697208d469e2b985f4a34b07641c051a3864a0c528d0c40f09f1467e3da8542a33b053c27d519b8a2613aa8ccc6550ce5465e23e86030855465608384b2a32715dc2ba8032a323126c27c518f829e463624d84faa31741341ab51898d4618ac3395187863a1aaa182c29b0609460e0378069230546168228672a30711f42155181a0ba1e9c3f88672a06b09ec1879034a2ff1de480c8ff70eea0024114517d80e2033c05b517b8032084a8bccfb9064202dc038818c8fc716bc3e587e2866b0bf419a5177809a0862857c3d7215e019285bc1af01ae42da7c8c4bf0ffa3e4408b51758af217d28b9c26106a61bcc38e8332a2e30fac1f88ea6a2df13cc7a4516d814615e4874516b84ea0a3a8b4c0e9035205d40ab51678182010c212807ea223181c888415b82ae056c07b84f8a2cb0a3c05a848ca2c706ac1b481e4a2c3027c147515f836e04728aec0d9051d43562c090d4a2b7137c29651598a9a455e23385328b87170c2e4864aa2ab137c29a5153893613fa8a8c3a30742192a7ffc06d04ce3ffa7fccff90451453e7b681e086f70dec1b986aaa29b11941f2514b9ff2089a8a4c0d90525451e22986eaa28b01540db80b6a2871f4c8a0c02d021144fe1b786aaa27b0adc090513b8c1217ea89cc6091eb944de2b9859ca2570d2c1a6831f225544d613b828ea17f015485f513381620772898c0d9091944be1b48275052144b617e819f027944ae1508318a2530d8c893c275052542e613a81bb21713e060dd8f80a24b1874891c5790bf544861c583d4a23f047488ec02f1f25446e23a90e8a233137c7b2511785be0b5c325511588e20f927c0c2831f01444e23883e2a22315cc2fd510f8af2175a886c397221711c47c9510985360bfa883c42500f944161e280310431440e15787370ebe0d52880c5990d16179a87fc4ff0a6943f6050809f069543ee2d385e486cf0d9c35550f9872e3e4a87bc2b705e143d601883c4a1e71bac37a86d90ef60194878c00507a943be25f8116a1db153424850eb9f46084a874c2830c39439e17d8344a1cb027c1a750e39f0a086a870c4730a5d437e1c583d6a1bb0d9417750db887e022a856c1ad03b942963008788a1330a0c1a5508f8c121aaa3cfc53709b918f63cf863ca11706dc09050858b320852394c0d3087a022a1cec06d03da1ca21cdc39d0736192a819c441011540560d086eaa0270a0c1a64ff5900a1ee42a14fe784be090c407c0bf0082203a7e5c0d709151e3e3c788049ea7039c08e42e98d161792170c2e10c860ba2361c06f0d851ca612e8728901f01a4809480b80d23fd2366c0690d991b5e34b86d68e93196c3a44719817a1c621efc05907bd202622b90ac849f01b41274807818e4262401c06f21492006135908e8ffb116480a43498d2e0d223fdc04d1f311fce22890848fd701a484547dd8d3640ca3e9c04d04251f4634b8fe68f9f1a5c7e544ef8d3213ba275c69909d5139e34c84e68b17193c2c5413d80d604f203fc06900fd09460368250827f01ac09f414380d6050a03dc06900f510060378400828301ac0a043ff80de0ffa201c06f080501f6034807c885311f421442b38ca20aca158c65105610ad632882b4855f1944157440580de101233ac64d0ce91abe34b86ae85ff1a6c17f44ed8d3213b2274c69909d11f2634c8f52860b1a6c18243038d360c0a180c69b060119e632686788d631a5c35846b58d2e1ad22c6c64f0b19161e32785868b13193c2c447c18fe61f223cec7f30f391d163f987448f771fcc3e04789900620023bfc8030f111b163f586c48e2f1fac38b46eb8ff61baa3b4c7fb0efd1d9e3b487668ea71da43a9473f8ed21cfa388c7690e211ee63dd87b88f531eec3d4479f8f761e7a3c7c7bb0f1d1df63dd877c8e1f1eec38747cb8fba1f2a3c6c7dd0f191f0e3ee87c28d93203c36447c7901e1f1a3aec75d0fa51ec63ae87b08edf1d743b747af8f5e1f423d6c7cf0f591b063fe86c08ed71ff43b547158ffa1c52351c80b0d45201640486a29003200435147e9900e1a8a3f3c8050d4518f63f4863c8fc71f9c31e46c98fc618f2009c6c900251b1636280128d831b0400950d985fa067c1338332a14f1194853504980ae412281bc651206d417634c905c8d671a5c3594fb380ea3eca7d0c0751f413d8602c8f609efb035c7be441580ee1052047c071011d022e038808a8473015c11c424180ae090211ec057047908ee02b823a847f015c11f425980ea09627acc0751eb1048e02a8122811301c4044408780e2021a046c0710119047602a811c9e9301cc7a4415980e605620abc07302ad0576039815c87c301641f043e380b20f8a7c1c39f1f053d0602b8f408e531ca412850d78c161aaa08dc055023543562bf8032a1a7182c10b50d183560482867c26101920d4c14547598b320f1228dc51d0a361d6419a50cd835e15440ef50cb8aa207821f2c05907c943260d78534a18f1a2c26e50c58aa21d6e0d785328e5b3e5429947078e5a1c1a3abc0d709191c763d7875a870b1c743f5875686fb0e14353837ca0ef145453947878eba1e1a7fac25f017e41dc7fa504b80d202fc020807a8e43004c8258720a18701cc0da90b8a183082c7ab50bf835602da85ec1f30431)) (q (ReplayFast.packedGroup 6 0x49c684527b845e1bec08b526d824e3542422c0ab013a0154936868b0d064a540f282ed24d635d493d8844a52b49b4345929725294a760948deea53702ac04e929983ca0c840ef52978252386a653c1270252329a94ac0551afd333e6aa8127199d4a4e02c8edca523183c35750d3a1a61aaa947c32b0f9e4a361aa88198ece2062869c0150046434a945c14f03154a2639b82b0a50f23140e588bca50b04a40978c848f6f3eec3db528385da2112940c115118549ee00a802324f6086493a805700c6227446682231d0949fe056809d052549f618e8382a4f7015c74282451ca149e602c80551a9e04a46f3484590a604544225277848e0914715527580b2015c939c5710bad49c61238e96a4df00540118218a4db3b9c935c0af013a1242934c5f10be61742933c25f20f51afe35f8228a4cb06c408e526383d6420613682288f2b120c8408794a4c30074012802b00623d0c258525f88e60f9292ec5c12445496e05980a303c9496630c85790ba1495e21b925587321052929c4f302bd49460ff8238a49f0c7c355524d89c6050a925c19d01c6045a923c1a50de549061b28371062547660678177010d0e9e1d3864aa247027404d8399009e00ca823c265045d3fe607981229f0f068c08b4ec5878601342d14da9a31619e269ec1db090e159a67cc11d05d5327618e91d8991f015c11d8029016d32363f787bf0b0d31e63028c7898ff19ac2f1868c856718e41594c798762161a638c49b0aaa156c27d91691fa923e63eb862891ef103c22448f1820a0642474c5030a26139a471c04b011d236603b8075224520de328883691ab39941f58e6691731eec3ec48b58cd2221635c868e90cb03ec15948619ff2019233bc8651046218435d867710ea02a4053807700ea18fc334885c90eb136c34846778cee2212430c86110e922a623d862290c3218444dc50f1136227e03b807309f9218644f8860914b44d41c3489f9046490405480a7014a0d3c299807500e636a476282fd022a34f244dc89b11e2145447b489b8a22147447c48978152026c248487d900a151243ccf4d0d61217630e85fc904f326c6478165182519de43088232482492443c80730cee209c09c8cf9022a21d233bc64d00e201cc1908829031e21f407d867710ba1fbc39b8f9691270ac4447c73f0ff219ca444c7c30e75215614c81010561212e14c82b0909301c4039818e90530c8403880731051210e326832f069120de7c39036906744942fc48318fde1cdc81b482390460bd2416c64d208d20a60ec818c90471ae44118321248a0764414885d064249140ec86b900e201cc92486ab031e03ec2ff82990ca20ac439f8fbb105a1a6435185050a06182446c482d8bfe194445c88f10d361f9c284860911a920a644d88891152194414d882905621cfc34d92490d5622942ff9246905301c403980fb031d208e41488230202210c031888e904720cc4114829804e005c084924100ea01cc424882d106220a414f82b10e6a1d0441b829f18f120ce03188329093212401380170212029c0148239248201c40398855109622d408a8c7711c6091c1ba8c7a90ab212401380170212029c014823901364904052807100ea01cc44b81151126077c44f8c7110a9227e0e288e89127212401380170212471444948499092018c44f4897912e238c1b28c7e98f3199c08a8897058131c664b8c730576091c64e83631931238e6388c0502ca31ca449d241014e00a411c829f00ea01cc44982b10e6a492c44b81150576238c09c8c8c912f31e417e8c70912701cc44b889302720454638524b853e1d0481283010272238c381c6670e05492603b807322a5491e28186a2a48b01c4039818ca487005c0148212a48302940138122a47f16c4325523d8da2188a3edc7db0fd148ee3f487c30b0d48e634d8788a46f196c91b4fbd9f7a204a91ad235058148be39f922ea46f0b0433992358daa1fe2919c491088d48c6053809b051d48be3fc8674a45b1b2c1ea522b84f207ec11d52298096022a100c2010406192a913c7a50f6a1512912c06d04ba1bca911c1f30475123e299809f091d488622b838f07b64284202521f88b60e3c2d583daa43b16ac1ec521b84d6069c3ba4dfd848a07ac1074541808e0a5229dcdfd0a7615046ff4dfd9e2a14f46fe52198cba1ac290bc0d5035a02da90ac4350d55484e1ba828ca4230354907c1af016d483623983e2a41709c4147520988ca1232903c2711f41481630091d2901b20343f64f558b1a3d5433a52038c4a480636887f4a3ff307c0968c04a3fb40f427451fb8bfa182420a51f981ae033c60e51f789c60ffa8fac3f907ea358a402c7b9100947ce03a827b016d47c630485f6a3df09fc11c40df81be038c60351ed8d821b6a8f5c05123d3166410c51e780a200ca8f2c57b23c719b432551e184ba07b412851df836203bc09151bf88d646fa8eec1b3061e09ec1a251db861e3eca14ac0d101150a3614a80a105191d867dd8760a3b30cdc1508312a3af09d41a751d5870e42e42b451d38ada16228e8c7b9102d473e35c86aaa39b03a40ab51cb8c8a16728e4c27b0699471e24d84aca38b136c7ea51c388ea18728e0c0d3091d46fe1cf83e4a37b10bc24451bb8fd21b4431451b981a6022a8dbc5130a0615128dac6390b0d46ce28e84eea363126c25943038652) (ReplayFast.packedGroup 6 0x20f6123883c8aa7154c63480af013a1aac725c609091931a61f883eb07de015c02a8025002a008c7998e831e1e35cc75986ab258a031412385951c9e0f1401d8417088231a496883ce8abf0ae415e8ced0aa6016402a855f1c960fe40968d689c97215c02c8391015a0154012801500463b6c6b58f1f07ea031c78392c50ad2392c966803b0d5616547ba83c51d5a105c90a844104be3c6c631844f25a531ae13290168abf33b402a805918d635ac15e82b90abe15549594c6b857a0ae4676855f0aaa016402a8c6b1c1204a46b74d65815e02746b24c6b87ee0af415c8ced0abe155402c8c6b1bf2381e02c80550252357a635c09d015e123415e82b919da154c01192c5087631ac41e8d75850a091c72e4c6b8d56008400a92cb00b2015493f812d1a85157e2a980af013a016479283f707f23c247908565259a381a2a9c0ad00b21aec2af8c6b1aea154c9504d7580b249fc75583f91d5931ae35d80ad07de0fc4635855324fe3aca635cd751e61157e057809d00ae015401180c525aa0fbc1f583f125ae091c96c8f151e6235e479c92c50abe12347298e15082e10f401d8197079e31aa96cc0550aae154c42cc8591c1d4b5e74385531d054b5696b8059025a04a496a52d780b201546b58d6d07f2154c6b452d59e4a155c70252d38d9a4b460898870a59f203481f52cd804200540c181088e671c5439943cf84be07ac1e75287813a005494343cf8d9a01fc1e786e3205208a2876c36f229139fe12192669c9348bc4254e078d56359621d848c99e31a2c30385e699db0af402c805519da0fd41f58cf11e4235a42a881291c0533c602c80550a9a156c6b681291c0d33b615c8ced0579223e4478f9699df182c2f34ced8956016402a8ced07de3c246af8551243933b66768f111ac215440948dfa99db15342ad8d65025237fa670c0ab013a01640ef81e502c206041a88fe718c5329e31882b099131fbc39b884a90af016402b8e7f07f239f22a4ce4b07f239221c8cf2307f23c9a15cc2b9057b15241c842b98572016415e8cdd07f2337c6708055190615441c9c12919410af602c82b919c20154641926b0a9a04b466f42b9815e02741f783f1057233bc67590ed19e10ae62a482b924d60fac1f782bd19b10e460318856857b0af49378cb2857b015c65e824510ad0ae61f883ef00aa0ae415e8ce70aa24a1465142bd815e02ac2a68fd50a690ae602a8ced19d232242ad8ca6801f16ac136877520320f6c007839307221be415e82b90ce61b243f645498a6e1522965c3210211214642886aaa58715c42cf477d8efa1fda73cc5e70bca15c42d14c61815a0274147410d84be1bcc7fb810d044d2276055809d00ae37ec73c92bf03be0dd40c0835102c23a947f38c6090a30424365c32105f115262a486cb09b9152623f889d07e2214433c87f70f724b0c2a452c98f021c6a963c56d0b0d4b0e057809d00aa124442cc1291ae5214644e83f107d64b0c428847f0d9602bc04e8057004612447418f0f258a393c1228858a58b16648bb489d8d96227423f80af013a016496352c3a5864b12963c4911e3d4b16365889d00b21b2c26e8f26a5871b2c1f583f12586137478b52c387e2214423f80af013a12ac2488f3290a311fc057809d10a24b062488cea8bb31cdc15a45d58bb218fc2ea485188fe02bc04e805910a2124466e485188fe0fac1f8926b19b2214436585e6a57f02ac04e81e490a3015c65e86cb077a1664659824510b2214433c85091f4d4af693592b6a57735340948de4a573354c0948deca56f3b6494fc3eb1d9d4a1e0c38086a4df166493752798c7618c4260521d825237e26f9c5950d55233602c80551a1e049c65048c3861a0aaa45ec6550d5d22b620785f4913b134c26388ec91170c7c1a5484d86420bca422c7ef103b1cdc1574739841640da365c0ab013a2114461884d119a1b2c0f283ef0d1649e2365c8c3119a19fc345884d0156027402b805503ca4a0407d86cb05c20b9c19282a1115a22f4943888b0e723e5a365c0ab109a02740f288c3119a1a2c422805900ae015440e9287113a379c6e68d0908a20aec0638111022a378c8098df304da1b2c90e48cd919a21a2949c011000642ba466c0ab108a02bc29988cca5170c7c945528387ea357a940c05525292136461884d0d16211443483ef07ea016402a8d4f1d96049c2558cc8821b044408686eca4eb0fbc1fa8eca9a6b1b643b883d4909b2134464c66b05da2212426c845109a23241f7805900aa018c9418d6e919b01641f78f289193211494f83ef2525213644e80552502015c69a888b00aa0054011884d044623343349275119208641058d269187015447292b725723f4444e929f118604546bc52b9815602740f292b711ca4a1c94f8e14a56f2394422929f00b20fbc79252b580b201541f78d6b256704a470251038532440a958c7370ebe4abe144835a9a3712ec68d4e5d80b2015c710ce2104923972956d2052557222415752a987160eca953c32505d54a9669281291b8932b6123813119594a8e02b80551ba334cc0948dd091cb4a8c47284d511854a8e26584cf1189211694f88449aeb452475a4845908a35d2950d1491d5d35d602a8059015e02742488f311aea3c841f884bb11854a7e05780ab0a65211605780ab0a66211294ad295025204bc63e52959936))) (q (q (ReplayFast.packedGroup 6 0x5404340bd817a01f21b7c641095d08962ce810d8c8a12ca007c36f00b2015c02a810d044a0fd40078e671a5e39f474090c70ab604a46e7400f844a00f4086836f079e003c38c855b0ab2148c365805500b204a46a746cb8ab2016401080150f62338c355810909b61b2a3d8c55900b201543d8812919051ec63458021002a2142291c0ad00b2008400a80231942379c704868b0a461aac6e1824502124a1c6308161063e21346218ddd04b20adc4058dd68e3349ac007c3cf044a0fd4086800f06de016476c8cdd1e46148c3458e788a47008c3e943cf879e08941fa800f015e027402c8e4b256d0f3e11283f5021a0dbc02c8055079e35bc79182b9025238221e7ccf106dd0ae62ad926a844b0434007836f0572016402a8ecb19ae357c0d282251e0a031c2298f0b0d16381c6fc852300b2015c73b8c611d46091c12f83cf21f608a2291c05900ae39dc01181eb0fa6390a1e7c05900ae39dc12f90290eea01a48048c5e844b02bc04e822509210e4e2b8859c844b003c086805900aa357c1b7855b24390436007836f00b201541f583ef0726089495b810d1a99089603183ef07d60ae40078055044a4a8c6b0422587260fac007836f00aa156c1128c810252327a112c36f072615642ad822500ba0fac00782b910e2105c22e80551ace34343458cef00aa015c6968021002a1aac084928718c205f46158d4119f601a412f8718872708941f783eb001e0dbc02a83cf0726148c09490c71acd148e055809d24d622746fd8e45259a07941bc90d2879f016495e4393a4d63362112c00f07d60fbc057809d00aa08942468d60844b018c95182b8821b04a42ad8de4801f0dbc057809d00aa0e4c08684ab001e0fbc6458ceb079e122a007c36f10a61a2c08684ab05720e4c22e84c5015e027402b805507de12346428cbd17d62fa40d284bf119e207c476867900c2180c3fa800f247904361b784ab05720e4c429836f0a4608943d8810d19d60f3e2ad8129195104361b7885305720e4c29182250f6212fc0d2845d00ae31841e78c75087a10dc65e8cc319ca01bc1c7810c98eb30742ad8859825230221e7c4170f6206943458c6110b2156c05d8037034a015c2f3859918ea018c0948c97079e325263ac1291931216642c8cc28f63105c0568055190a359421e855b0ab2301463986ab03361ec48768c7a8f63015405d80371916015c63b80150046091c1e791e918e9089629183930572015411284bf24d63212112c52305720e4c22e885300ae01543d8926b190a32f40d28cb3183a10dc2208ce5071e3244661806f021b097c12380c50eea017480c810d07b6003411286f8996749ac20b885918c2330a648d27f06ef0ddc89f4859817600dc02b8cbd002a008c12383cf23d232ca3d8c0af013a4b02291c3ef0727214c1b782b900b221646708cdd08fe01646718cc10d16015464181a508a6031c02b8cbb0726343c3ba90290bce1664658824503d604a41138ca1056e0aec179836519a50e4e02c805519060e4c26f805919c6330434580551906069422980c70a1e02ac04e8c910eea1bd481487b10a461374252855d09f213ec6b1921506e205e40ee4d6380b2338c02a8c8300ae32ec01280150eb2018c08a8cb119b707ac1134c91813a016400a806900de01ac60c8cdb192205dc21b80889983015c02c8cbb04be09ac6608cd306c649fa687c0af00b201a40378c1924ae336a670c4ab06dd31f630785ac98c7183c195921890b30dbc93584ab00b2156c02a839319051df618f815887f71df41fd48578e7e0ad2429c85306de02bc04e84ab10ae41d464d485780aa04a463e485386de01642558cc907de332a2a4c3f107ee3b2a1e5c6590ce50dbe15c836f1a1e216402c80550796215c2a483f91ad23aac25c88528a9301641c888570a1e01540118f1f1d5a35ac1fa80c708a6097c0d28f07258a152401d8c6319c24aca631c0ab013a01642b085630d7607740b0818118c601a484143cb80ae0154011845d11ca0fac1f883ef1e1e3a0c6b98eb3258a069425f80c5048e393c40f805d03d6499c1e5810c9a1f0dbc15c850f015e027402a802324d6343c1f583f125964b446438d471ac635ec95080c5048e35949628f6d1a4a1234689803b082e10f40cd83cf18614b4615c88711a1d4b2e02b805510e234ca687c2b924d6143c02c8055259635ac64183f72542357c6b28f6d0266343a965c2b924d6143c057809d00b204b40948cdf1c0a4a847258f6ca56b19d47eb82b090a7091c42952a18d4e4b342b24871897e21c280bc6bb0d560dc42b2485980b2216466f83f919b921661f883ef19cd0dbe15c88592542405c1b7927ea54712fc42952a18d4e1aa428780af015a0274248856506f6452242cc859202e02bc04e805900aa12449508edb025a353a950d01700aa0fac1f88ed11aca3db495c501780b23dce7b983f107de3b927b9cedb07f23b6242cc2b910b20ddc93f4f1b9e160fdc7934ced87d60fc478b48598a1e157c2b2885891cb0fc46764859a4d6239402a83ef07e22162472d26b00b2239495a8f1e99db0fbc799455f815a02747b942b998c20ae22a9c1ef20f50af60948d7a85730ae415e8ced0abe0fc42a9805700aa3c6c6a3883d1a653c6e15c8ced0abe0fc49668f1b0252377a78dc2b919da157c1f892cd107a4a8a634c8890b19) (ReplayFast.packedGroup 6 0x375e1828fc3206d203640686729b9f3e4c2ed40ad815a00ca6e1c3d119bd35ee028844a991332247a24d758fe240fa6b6c60f243135963c487ef207d358e28a87469ab71a5c32a91849a9b411433c4d458caa196c54f4d41899246123cac0c70f291d6602887589a6f067c7ff47498d361d2263ec65d18f9123e233848e9a6306947c8433584ce0cd2404c0c7101133863008ce083c703540f14d2f81aa458a696c04100fd33b66768f1a9a4706849264d218182441a68ac0d92411343e13a92169a1b125c8d94cfb8a06466a677c6032305093e133824e9007115c4014cb384d240aa1a4c64d0691079e28181e6990707f46594c7b80a231ea613c44f184d1c660da8718919b06d44664bfb81a202ba05ec03f01792fbe13b8f7497db03bc9324be786561f3a47dc1bb202523d606990da8fd702ec3f548eb8c0e469a46bc1b519050bce2da82f291a706d48b748cb84f23d6245dc5030a12234a40fc50d11ad1e3e2d586be8f17053c27e442d80d601b4182442b88ea09f405b417388fa150a046c42d0d3221dc42d88eb085a2fb434d869702e633bc20b86a90d4a01bc034806d09ea22ec5fd8be70856023447d80cf01a20c3c1c1442d90b619442ff878f085723ac03780690bfe33bc2158477085a0eac8c1887b0d4a01ac036878b0ad212d425681af2012126c40f8c3b0bda30d20b9c6510bfe01ac034886711ea232c3518711104a070c0b948f58a1e33bc32885ff00d601bc03488f50fd21ffc3c687a3230610b4275887b075621dc3c591c691eb1a6434d869717da23d445dc14f11752fb6035806f00da2fbc2f68bec91d723ac42d48fb8f1a23ea475ccef0d4a17fc037806919f623ac21584770f16158267dc87b0bfe33bc8c188eb8f1a23aa47dc6510bfe1fa434d886291d719442ff87e911971a5c443478b898a33bc2ff806f00d2136c30388cb10d611ec1d8842b0f161fc43dd80ab0c5a19cc44148cb80de01a446588fb11d611ec32c842b0ce61fc43c54cf383b2159a678c1f3047133be304886e99cb0a841714ce18416162266bc4ad0c821a42669c4ad0c821a32660c273047d32ee0168019043132ce163823c83c70dd40f14ca183e608f264fc6010b0d326632385d6992f15cc303859e992b47ec2fb4c918c52480433c4c8d818a1afe94986be990b07bc82348e58cda15c42e8439191ca0e42641c0f724a532060f5826b044d31ee2cc8c7583ea085a630c1b52399317e2838fda9887192c1cd8c2f8afa00ca615c6551855309e1c6841907fd2fa61a7834d063a0c62438c5b924bd20f60288216903f05d47a445239c42091c291471988da13d429847178c1215fc20685f48dcf23f448c820b1255177e07382c902450f3e0db834c860f183c35888130e8a1f0415f86390b5d0bce31f864503fe0ae6139823a815f012c04340ab8c0a161a012c6570ada323433a40158b564202007c00f0e2e0bcc1f8805500ae34cc630883d1a8d003e38b82b905e60c1c007871900aa02bc04e8025002a0fbc055848b188634446bb83c517d237ca055c0af013a12441f780ab00aa310c688844117d21aaa055c0af013a12441f780550156027402b8c431a6234446bb8c2f24de4afc0ef8c611a460d440b08fe71a89003e183871705e60f3c007455f8dbe1da420043cfa536015407d83ef24d6177a183c71705720bcc007855f07d60c1c2ac855b00aa1aac6b2812f1a190c1e1f580390a9a156c373812f012201540558057004234346828d171a2a0f3c3458c6124de06840d38c271a0e340c6798d0b048e0c1c0ab816110e11b9e1f580390a9a156c02a8057025e34346828d171a2a0f3c630845d184e341c03480bb048e097c7fe86e10e2a49bc68181eb00f60404107455f85e61c5c62180550572003c07d803907de35dc2af85dfa50a34422afc68b00aa015c6988025002a49bc2ae8d23048a07ac2af8d45018a097c40f8595078a177c20b84410b4e30bc11486e700fd207e062805500ae34c412280ab013a1aac1b881dd103e05844388c2e988701541f583ef1ac130b6300862298573d3c3574beb83d639fa5f4c379257d23b61bb82f8900b20142a548cf8a9a456a466c4f502b122762ac86aa90a30adc8ee484d8f721d923d8c6410c920baa15cc00f024e0ae4179805507e2354a15cc00f01f64a04179805507de0ae49364717824e003a365c42f09190bce007805500b20bcc23cc1271a9d0bce179800f024e016402a81311ad50f3e00a872885e7213400787b10abe00e402c805505722144345926f0d96049c0308d691a8634841798d5b0e2e30b41e7847902ee038467e471780aa016402b81271a5e00e404e806910e2058408090cd1bfa35b438b8453243521c60f5825f101e01ec1a886e3205243dc113447980aa016402b8d2f04be0ae46b483cf02ee21c467e900500d6067c23c809890e3015402c80ad004605840bb8cfd033e44b409e8d3710a70bec12c42f380aa016402b8d2f24de34840f5825f0d1602ac04e8025002a0d9417981dd056e0584113871b0dc201ec616881f0b2a11041e242f386ca0bca428c12700b201546b7484d801e1ec4426812700b201549418d68909b03ec15c84b4903f02ac04e92bf03ba1574405c1850d551ec6007871901f6233238cc12f001d1b2e6ba80591cba148e1228e2e817b05ac05e43cf813a)) (q (ReplayFast.packedGroup 6 0x4e462878d74a71f19241714813a4ee396a3a2c74510254e363359386a71740dc4e1538981d603b43255387854a0b8a9c2c1af03154e0e14d829915d54e060f28188906320c481f537f85124a3a9bec5131f214dee1948d6ca377180c8dd537985f24c4a5e5c675207e2f2a881c327220535d66ba88bca6ef0cac1a4537589a2136452b4d6188621aaa634cc69055d357e6b083ef1abd4dce2f38eeca6e3003c434536f829e13fa9b6ce9d1dca1884777536b893a0edc25653698142027c1a6536787524bf2261c65f09853ed628e8fb4a6cb19b42e9435586560d527dac4971f694cd623b8628a2df143c8b747ff826e4cd43ff53638f021e4a8fec65f0a3a125c8fe86aea6c3121c24280b69a8319346a052aba5561622953c645093a4b72617c57b185d130e3cc8f4d092e14742618fc702164a9a7ecc51d1fb14d7e1db84b29fb31fbc3f687a51e9a3f64274480d8caa20328c0c4c923014d7602890e2a6b71e5c24153598ed21b7a7b6c64f1ed94d5e1e385d090f321e43ea5355973e14745d9535393ca14144fa5351810a06429a7c20b132d4d3609b818aa42b485450e47c98a06132c9138f3e8c5f18bc3e4534b88fa20129a4c2890c4941de28990769f8b2f9c7e2919aa15742ac31453478ec20ac2380c7370e01454e0a791528f3b125c288879d20b94d168a883e4a6870a0492853418b3a014410951818cb2460299fc0b309154cf61448c90a67703cc08f53398512290a99bd2d11e7d356e3268d5a9f23140c7c884e6a66b1e8c27453338a2a381a998d1e3265f012c0c7532d892e14447db532b85960c4a994d30d09fd472618c91c906294c9e525828913314c9628e8b9ea647066c5f553218f1220443574fdda5c248047ee531f850208e298ec2991f814c6e2b885a0a633072c1ad51e38316063c067808aa31315c48f15185a3121cfc15786350c6246121c2c38506650c1e3308306a62f0a6432d82bea46701c403b809b015248ca00fc073003e4c0a98ad2fd06254c4e08e82e0a62311f423f8ab4a61f1374256530d88da14ca55bc4d509962ada567cacf15ba144456b4acf8a2a144c567530b89ae13445685309863e4bdc18a9307835a062a6a6c64d1a994c162848503158d4c0e18a831700ea4bf2980c07300ea0c5a922c09b014a079492252ff89a213645be52fd854e0aa401941738a1205ca97dd09707054be645d808c9f8319447e052f78316063c06781e4a3131fe48c452f58a12140c58452f388924bc60698490a5df0ea401952ed88fa14247fa52eb8a223e4479f46938bba1a4a974c1d507053eae3078faa9e9f125431d8f4ea5cf1904252868c8d634a3435852e58a3a22f2971d203207d4b863078622a5bf08d496ec5d70ba64b6e2398f92985714542648c2a9e9f3d3c2594b1d963a141458552d99f0a084a89fc65b227d4b5e3c4875f06b54b5601982a718854b4e08082b49fc314547f047a7838a21f23cec7a70f3a3eda968c79d0f4d4b367ab87ef0c722072955c63125554b2e02380868bb3176433c4171838a05c25ddc51317752e9e2848503174d4b161058998a58319b42be864aa57f082c4cf52bd808e034404349838a3a144c5e1497d92fa2f44283898292fb140c285897ca56f2b242828ad8a50f19143209286a5670214951c3bf08954a86950893f0a0e2b62950c5030a1624f294dc20b13394a46281890c9797195c32c8bcaa50f08d42ed52838c9a4612940c49b095a3f54937c39924db013c1e2526b81f6212a2eacf830ba92ec61508341062525d65d889750a12260a5d8c50d0a162ec2932d26b10952fae0648bea92e34994284850b12e149ae07d8fd4a4cf14344875265975a14344bf525fa4be2b24286893ea4bf14242858938a4af126c929c051234701342594fd99fb204dc8d1524d854219ac32546cf8d9e19d27d3cfa7233148f6150831aa43b0cac881498f8416263a86dd0db0ce532de39f8cb6a43314745e04cb78c620aba658ca2f022a29ea655ccab196e16ac6585217819e021a90ac20b134147ee28a86ae8b5b0f4426685ad0ce51f1e3e387ec8b5b1fd43e585aca3d315b432b8f568ccb0a6433286c8a3bb222415a51cd8d2e195489f51b38542469e33682e6908b21147a2519f8cae19d2047c049011d466e14c82ae874f0e941d3485790ae1a8a8cac31d239d460e18e82a1066e0c528b7c4770ac1458e3028024a27f19448c251078542479287dc51510f943de1508343062543b632a865d17c53e267c48588908b0a6442250db8fde1e9479f50d388c61242863c6690bb5420e7cb82b105322bb24b2c13912c9420603b8f43095a12bc1cc810500653f5e7eb8678a0c347442a15047838a2562822c4d709b22e3a815c0b306992eee28a8bba9fff0efc8ca4fdb81d20422570c64d0c9e2b827e1ce790b49350632c8d409f7706cc1a5484d909a0d6a7c8c7a5233d3db63008d4c9eb300b40af4f4f81f60ac278dc6b70d553a0683086729cff198419586b09cfb3f0c8844e779f2e3f5c81f4e5d840607d42cf4e4f9c0e35d66ba88128fa3183c3e84e4b85ca39160d880ef02b1390e06b84909acb1a5c6b24ca78f121f9c3f78fbb194e19d2717c5dd0ae237f21c9c5dd0725388623f86229c0f19749484dfd8cd217422ecc5d90fdd37ee3d187b28433007410c4df983520e0a6eec0b103c9) (q (ReplayFast.packedGroup 6 0x149c27c54a380ea01dc88854a18c021892a4fc4090885527623790e8a937143c8d0481d8f7e207431c858aa93313d47bf422b83d60914115522f8cb648bc8cd52c5a58a2a0a7aac6011ea9400e80189eca92f18e41575495829e460aa49c601255552460ec8564a91f07d4a0a548d8c02180c5d0518b8cb6462a1c2c26b05760e14116548b8cda0baaa44c5790bed085e12b8216a90f082c4184f5f8d363d7aa42d4270bb53f5e07d8fd6a9070b8c17381b7274204727ebcf97098a3f5aa40c4ff18c213e2a3fc64b0bb651ee0ff947aa8fb39443458e3ca1eb006c87a547b84fe0b5411c547984164aaaa3bc57128eb182c1de859ca7c30ef425653b388ea4f823c5c40f0f15398623a846d22e9389e0da93b28e671ccc12382451c691cce71382491cc10a2e062825d03da00ec124828b0e66083a0e6c53d039951ce354818c804700c4014802300360c7c98a547189365092a37c5131179518e32c85111f51282651e8a090416263275cc5e11d714e3e02784ac875f0cbc14f82fe82c74e3ca318162842302fc00880050e361b8438a807b1a5a084428686010ade0ebc91d546d8c161692a35c0e901da13ea9c7c16b02c5102e20583a8966319049c74af596de2cc41978af48f1f117c3c7546981760192a33c46507c51e8e7208e9f048639c2317c5131e9a1e8c31786aea8cb158406b85649883443c30e41639882058c61b546382ce36129f8d3f10c515186515820b140d517e09981291a8d50160999404a8bb04cc0948d52a8b708fc11d82d103fd3ece0168fb2a8b300ac1e25457a71204228bbcf8522ed5156071813ea8a7186c12985f6a8a342ec05b544f86420632a26c20104b1512e1c784e30809512601b807aa88f137c0ac5445809e0422a21c2011f65322e0948c8aa8830b1c168943f8b6a192aa1ec3c5005e0422898c56508ce44c2a1dc60114b950e604f80b30919260600c8980a86f0a7c1805435836a055aa19c1b9024150c60288033077620f2a17c2db059e0df261ac06d00d630d2a16c593107950ae6088c0b073a303a4c0c02f07891dbe0928c128dd31dbc374495b9302072c4ad5367a6ce0c4aa14c6b70ad140ee2b8903aa84f07ec13c8238a5ef4bdc0d5818aa51b002c008907a930b35b4144928c92af072c0e2895692bb26145b681c512b926160e581c313093dc613b90891ee1501e303940688c3118430b5425881e13fa28cc6130a321aba966c281047d4aae966862d25554b369668674a8471a941c954218c12473aa0fc66d0af2174aa0ecf430959506e2908098a8330cfc1be48158f9620521fdc3fb0ce5505e28387889acb19342868d64a82b014438c51c188664702a09c055260603bc01954118b563b7a646c25f19193ef63308fbd0f9d503e304924ea01f06a403980d7201d3fee0d68ffaa81b05ec0ac540b83fe08f2a04c5c10a5d233603a8279016d080e12c82030be90db607788cc86c30db41b086aaa1df0694877408981a6118c2198089003a1052a03c5730bed50160948d24a807031403254018cbe3ef435953ff90323aaa75ecec90b563af29fec14f27f70c7c18a53f987fa17d29fbc0fb27eb1374257505d827241729f9c29b06014fc69008674a7df191c31f82e68d931a6c14d86c8a7db1cdc34d829b1e9e1b228f6d1ed00c94fae33693cf27d3191c17548c5821a168a007c00f118932062e693848e4307ac3908c80866b067c19a4cf38d7633ca821c60b208534b605f8d2c91ef182447b4cef8a1233ba5a5c69716952b863288ae0a2e706648b94cad848a32b29f3c54323a23f1a9f2c5050fcd1c363868f96a317462c33a53e38202224a9f0c27724214d1e9a38eaaa7bf144c3e753dd8096013c0c453db8bee232c2ed53d9a75e0a3a9ebc07100ee11229c0c07300e2026c0529380a60b190432180f8803f0c7c0398075014a029c895801ea56f4c1495b53d58aea0eec2ce40ad814e02b22e5c5cb0c954f4e19081d903214f460dd834aa79f19b42eb53a5a5fa4e929c5c66d1e864e2a9e6c5091a814f2e24d849f02bd4e969d28032a79302846ee53c78352057a9e2c2a502bd4f0e019814b26053fd628a8ff4a783143c7e353bf877a112a975c50325d54ef634d8aaa96971a6434d8b4aa7770eec24e84b2a77306b487e81e4a76f01cc03a8318a76b1a9c0c84f599eb20962652c15f03191c6603b8ca48a6314c438c93b383760c529d8c32b0652287a9d7c27104ee17da99fc09f267d4e762b9859f273a4eb6028859c9a43010c69053418c8e07dc9a0517b8366057a8afc02d22f532961cc803297a32f446528129190d2f46093812f1a250e961d28414977b0b9c8af82e29307260c5de851517a14d9e324864726cd4eae74e82471cd94ea613f823a828b05140c581ab01f146ae33091aa9d570ca41ab4ea59d4a0fac75553a7829213ea9d2c10502964c2291ac655246a46629d1c66d27173cec3255277a716269a4ebc32915cd26d64e089d1064e275a4d9d39b136626d2409c81324ee387a97fc4d725fd4e86173939f81e6192a9cec5730bf6418c2cf4f3b85464e72394c04b0e51204e12488129dff3cec77f86ad1e714e761528032a52f119c2454d7fa52e35fa9cdc32b065e270a9c2c28104754a769c292f69aab4a746aa53999d3e4e5e1238e70a72b37c40948d56a7273d0c0198105095d) (ReplayFast.packedGroup 6 0x85c05c80c7016e30742328467183230842d586ad01261f342304093818e30742338c2108c6306c2718093200a1eb409f852502c214dc0e38f951811085e61294cd01de301c0358097033e17bc60694f30de61ebc017821718420b4c2d583e118310b4e356809708c1085ea79802f222a306460994330bde30342d580ef180e01ac04b819f0de63fdc07980f100320adc1698c85045e40343258c0f03d6091c6058c110ae6085c90354f388be116ca7e54cd81be53343368120a99b03cc07893a18af2192a2f7d4cd0bdd173e2e385cf0c9509be06f8120812f09bc612809729ea025c12d876f805a08ea137c09704b600b411c826f182a532c04b45ef805a08e22e5cd23183517162e285ca84db14d46104097981a0994607826b182a1dbc18785ef04da309406f809718423ecea7984a30a69025e6068265181e09b461285f1183609ac60a876f061e301c17d809701ba00bc2718d230e161e1c202838f25b630623b7cc0d04d630541328fb3181d17be6068265181e097c608826b182a09b4612825b01be54b41a78ffb06960a9460483630bde4e8416f876f180954b61368c2508de306c2398c19071e11d46108265181e09ac60a809701ba0bec1878c0709c6348c3858787080953860d281a129c154ae08e8c04aa3f00c41f0551b85464a1c960524b84da12fc2d5924aa9df3054a6fc1a3180a067ca6f540381be0472880c247280540c613b90309eeb484c609473184e60a3a174cff71909037e61180df18323dd461285b918260ba4a8f456381660f8a06fc0df181a546c60281b7182a09ac0c981b1180e01ac3988c1d0356302406583ef08a21dd480c8563220216aca778c24a2031afc1eb82450716302c6098c232202305aa77c0b3016253baa94c3e72241158e3988c1d2a3630140d58c090372308429e8c1f0ac60fb425b8b7caa3721643988c1d08a2037c60681a9035e06b46038c21182a031c25f88008e631cc4a948c14a19f0e7c4384731aa5630140d58c09018606c4603806b0372308406f8c0d04d6064c0598f75184a548c60c845d0dd61cc4a8d8c11048e433aa95c0b3013e547c0949075181154a60d681b703fa3022a93c5f1181d543e2f88c1aa67f10bc99f40df81be02c4a878c12aa4b532c60a4c818b8208ea06fc0df1eea309206fd52701be07f60948c0481bf07ec60781fd01be30240d481ad180e0c6c60a82fd1319037e06f8c0501623dd46128c132a4a0b3c67840df816254a415b8f750252018c6128c092a4a06a40d781f32446037c6108c810b4e306487784bf08ba1bfc3bd83d8aa5302c411c81f31eea54946125527816253d411d552598160924a8d8c109eeb3dd4a8fcc1f23fe04cc0d58c089eeb547c7ba8c08aa3f02c40948c051826547ca878c0caa3f02cca8e8129180a030c0c981b7182a09bc0d88c0700d61bcc3d781b918421ab4a8f8460aa4743e47c99521874212caa8fc5a70b560f8c60c4f759eea304aa87c2cf2a1d547622f845b18323e0c60d4f758166027c0588f751822188483a8c1caa37027c89a5519a84e01b46075517856e08e2a8ac0c70ddd544e8fc8858aa2306dc091550f847200b408f550d81aa42faa85c44f071a1002912c5a724f6307413c8c0f04e630441408c2504b648943d795090c2d5316a62848caa1302d405886ad184214cc2aa854d181204ac60f527b84e6304414094d2801b068c15d80070eea1be4814800d045d001e003800924f5541e12d827304ea303460a81ef0576492e11786fb249554161248990aa07301416d8c14a73f03c49cf550181aa2162a7fd11b184953f660d91bf183153ee09494d4a9f312fca6a54f7a9963d04a7ac5bb184553ce0dd85f121fd53c67b08c1ca9df169c30e54ed87de0fc460e854d183d53ae03682670ee953a6228844f08aa306460d8c25247e46faa73d1511ec1479e1cd91e6a9cb068c60982cf1809538e077811ca9c33014a6fcbed180d537605080a30c393d160d281a11e8a3012a6dc621182153668fc83ef049200eca6754d786c6304aa6ac1231809534e3108c24a9a3188460e54cf818e0192a66c2cf1825532e1658c128aa701b42a951598326066c8ac8c20a99303341368247298f0fbc3c754c5885e305a9d8cf8318312186000800910c148fe2dc8c229e8b477c6034f0f832604826f6c5ab0716117c1ed4dd58e9a4fca5a8c5b7247d2cae1f583ef1e1d2bd629e8dd4904f1814538416382c6209a577caf516a20c9c5954a3195ea0cac1948aee944337b45108a31065e294a6f6d3b1145e0c9c5204d099bda04b46844b2f9e8a2ca2579caf3065e2cba639c12d026204cc63954c39c82091473854c186520cac5754905a982072c0e28904a983274c0e1890ea97f03d40ab54bd84760baa4ebc32b13ad52ee4d3898f13a921360e5884d0a8952e62f884469ebf0ca47af4c5f8392317a9a5c509269552de03b807500e60c6c32484fea7af182c9eb54b580e201cca2753d7877a4f5aa59c6a7248952c618e93b6a95f190c32385d08cef0c7433b4de39bc604a46a5534785364d1aa56c0a9014a492426d852c9933190c64c485d8152029c03b807510b942a603a8073063a0c5a3fec7fd2152348aa55c031005e0aaaa54c60b0b3952162b89484821b0ef40869042a86b13fca1a84f8a94f1a84a3c54a5806605549814407880e))))) (q (q (q (ReplayFast.packedGroup 6 0x546128099181a017c602819d0a4a306406e80df016a0a0c13e8c15181e0aec17e809318f6050c22e84df04d9005604c8c0d00be30140ce85251832025c2d5845f002a0ccc60880c50e120aec3e68c148667005405a85251832026460685ab00be30140ce80dd01be09c413a8c0f182a07bca8382fd0576492c25d8cb30e12308460f871b018e1c1460e88cf028500562928c19013230342d5805f180a0374010802701be0ccc00a80b9018e031409e80b7183a304415d846708c630546098c2118360d8c87387fc802b149460c845f013230342d5805f180a067403580970de61bd47fb877b0e121c746088247002a004408a83da8e3b017c6028099181a1c2460982bb182a0ccc06f8d0e8e13149460c845f00be30140ce809700d61bd43bd86f31fee026460685ab05730ae480643338a4a306422f8099181a16ac02f8c05033a01ac04b82b7027a1bcc37a900d1fee1dec15cc22f0022018c1eb413d8a4a306402f8c0501ba008401380df0172031c05b8c1d08ce118c6108d3118350266016813d0132031415c8c10813304dc09e8333005a1c2413c827f04e6303c60a8c11013231ea384c13d0edd0cce2928c1900be0084013802d01be113422f845d184a30841408241016e0a9407c84a3217504f6016813d04fe532c11c413d80be04dc982802d027a031c0628c1d182241241399149054a0b941ba80c3181104f661185b5005e00640108027005a04f4608938b209104f602f8c05182a308c2dd8c250b6a1c242928c1908be067404b806b0de61c743d6802d18f6303c42985251832017c602806b033a037404b86f90976307c25f8c210de61c747fe870522e60ccc09e8c0906a205848654c7b8a4a306402f8c0500d6067406e80970df212ec60f84bf18421bcc38e8ffd0e0a44b417e90d902c245cc1a890cb18111eb613c927b181e3074a8483348e13149460c8c2508be017c602819d00d6025c06e802f005a0adc0ca8c11018a08e4a138ffd016a303c38282fd0286137c64a45bf81ea03dc2e7452580be30140178525034a442c610452580be301429287ad181a304c15d8c150e1216fc2d382b7012e037c3e68c7b1822343e1b1834c98f700bc96d8c25005e1884a7847cd84ea09ec6088c0f018a091c2a947ad8b7e17046114709805e11347c946fb982a47cc60745ef80be3014010802701be42e406c8c1521360aec60645bf805e0f82292c02f07c244742388c2100be301422681a508ca3074063809708d6306c03786f31fee169c61185c1181a3214115849f181e302c63d84b288c35024611426f84de0192169c247220209be0018226849f1bec642419584e600b4a8b4099856e08f2049c7090e5e07bc127405f8126017c6128281181a026413e8c0f04ee304412390a3056e09ba04cc09300be30941408c0d01de301c1418c1504fa303c17e81ef012e118202fc09901de301c03580f301e2025c0ca8c1105a6017c61185251f1a3062292c45f1ffa030c3d6405f85a61c6c0498195182209cc60680ef180e09c460781ef013201ac04b94f31ffa149460c805f0029149604980b5005e0f92169c0ef180e024c0ca8c1104ea30541388c0f05fa09cc60681ef012e0b4a0cac195181a304c167826e87bf16fca1f4195848e00bc0ca845508be30747b08c18832b031404c80ef180e01ac04b8093016a00bc06f8f93183216ac89e900c8133024c05a80a101de301c07980f1012e00bc0108027012206840ca819f1842302460a8f811a1e09fc6128c11181a091c04c8c190f1e5324a768491183902661ef8c228127009c01080df0a4a02dc0498c0923f21f34612950d29b5024e0498c190f9a3094017809908aa53c22dec5ef183502660778c07032a024c60c8099183616f42f7c5a7237d16f62f78c0d012e009c01080df0a4a02dc05c80931832026460d8f7501e603c40178553181e17cc3258c230b7a0f92049c7cd184a3dd4013802101be149405b80b9012630542f78c0d01de301c04b85ab08be481c60481951a45481e05c94c723f102669038c190f9a309422d83fd1eea009c01080df0a4a02dc05c8093182a17bc60680ef180e03cc04b80dd005e0f942d3809921fe3082903c7cd184a17bc60685ab1eea009c01080df0a4a02dc05c8093182a17bc60680ef180e025c22b8d23032a30248fc83ef0d7d348e035900d056e422a04cc06b0342403404c82b7200a0d3c17d8d229eeb009c01080df0a4a02dc0498c150bde30341238c1118260b341b193688f9b149461180f301e22d4430e45258a4a03140618c110f5b3dd46044525812630542928c13059a3c3a292c44d0146024c60a85ef181a03bc603806b012e1bcc3ba86f51fee40643c38217184a14942358463183230742d587f3002200541238c1129ae0a4a292c0ef180e01ac04b844d0bde303437a8787042e306c612844d00d6025c37a87870eea4064475852509c630842388467183230742d5838f07ae11ec2004525889a00bc00c840508060e3420b83c5182d085e226847308ea11bc60c8c212896306a049c0ef180e01ac04b819f0126071c10b844d08e611d423786f51832308460d87872895085e04980f301e2085c5a88c2288c31c6c169d01b20b1085e30e8092838f008401380df0172031c05b84691839024e0778c07033e17bc606809701ba008401380df184a) (ReplayFast.packedGroup 6 0x91c608409180be301442c800d000e30840488c110022017c602813d181a026404b8525183216ac20240918a4a306409e8c0d0b56001c610800d0132004402f8c05012e008401382470126065c60490b729923072006c011027a30342928c1900be301404b81950122071c61285ab001a305413a827b1822303c123862118d63074391877b243e37b460d8f63182d024605a8011027a30340038c210a4a306402f8c0501ba024406380c5183a30442f7827704e2045c6128c0f0dfa16ac17441c7802204f4606805f180a025c06e828304fa305460781a3057642c20cac011027a30340038c21002a301c02f8c05012e037427a8c1b00de06540e38c25050630540d1908c838f00546038007184213d460d84df002204f46068525183216ac9104195816a00440038c2100be301406e8091018e031460e8c110bde045c37b87810329004609e8c0d000e30842928c1900be301406f84bb183e004406380c50132307460880b50a9a17bc13b82710a5a309460785ab190a4b240ca40118a4a306402f8c050976307c09e8c0d000e308401080270022065c0d18c09182a15441278c25038e42dc60e94c9182248441b4925a838f02d48624011827a30346098011182a149460c80071842071c10e824718220d8c146421d827a303400a8c07012e00b42a991db181d071e2d385ab29fd00462928c1900be301409e8c0d012e0aec0088c2502861dd47fe86dd2052071c1e883d304de04f460680dd0442016c36041c7812e1dd48149019027a303429282b9183100460e3813d181a001c6108015180e149460c8097004216ac10e8775201a40648148247045e304400890c307ae0fbc60e421d800e308400a8c070042009c06f806f183611b427a9450838f001c6108015180e037c05a81c700de306c27a8534838f071c608813d181a025c3ba9029043a309413e8c0f048e428a10ec5251832025c2d582470459071e09e8c0d0a4a306404b827704e2309460785ab00da0874642413d800e308409e8279181e01b404b82731822031402f8c0504fe30540d186f50f0e065405a80df0a69065600a8c070a4a306426f84f51006306a09ec195027a149460c805f180a037401683ef0ede169c1ec87771f1e08e415b8f872a49065609e80071842005460385251832017c6028097005a12ec60f8113025230242a881951836071c404424f88ea43120cac46d293104f60038c2100be30140108027183a42dc42c40998042009c06f80b9018e02dc2338c1c800f00b40038c0d013209fca8b8007181a026413f805f180a06942928c19097e005460380f701ea025c06e802d21de1bfc3bd813d0df201b4037800b181e306c1ed85a7048217cc16e864a827b00b409e4099800e30340168c15013206540628c1104e604f609e81c78b4e08ea0cacc150a4a306406e805f180a02640d284bf012e1be40a18c250d5a23ba04cc007181a065460880c5056e017c60281a5005a08f49128238800f017c60280070576172c60a4007813230442928c19038e30942d5824f00be30140d284bf012e037409e80070df1172e04c8c110a4a30640e38c250b56093c06f82b71a1e304a127c5251832017c60280dd04e209d46078c150576093c8774405801a305460983630521071e04c8c1100be30140d28525183212fc00a8c07012e037406f8277038e050c37c826d056e0aec6048c1506d203541a2814b03b909b602f81fc842f16ac12380928133031402f8c05034a149460c84bf012e091c04985ab184a308c04c814380da01bca878c0e8133017c6028097034a304c2928c19097e037437c812923fe0adc15d8c09182a0d9483c4093a2fe4a341ed40158a4a306402f8c05012e01ac0ce8099181a0054608826d018a169c0498c21097e117437a877b07b60044123907a8127009c00a8c110126008406f80c5080a02dc02f8525183230140a184512a25050e10b8c15004e005460880930042037c0628405016e017c602819d00d6025c06e8ffd0e0a172c15b834f05f61c240a145cb80d60264606805f180a067400a8c11018a09b42d38097048e403210bc01518220264606805f180a0aec10b4015802a309402f8c050042009c06f8277038e1014a8080b6880b0054612805f180a067403585251832025c226846f08ea11a437a8c1b184230743bd840484db0054612805f180a067403585251832025c60880c50e3a1bd43bd826d08de11d42348c1b18423074202c38f097e0fbc1ea426d9822017c6028099181a09b415d8c15056e024c09b802f0032008401380df080a017c60280df026e00546128c11012609b415b8099181a0aec60a8c130f5a3084062819d012e01ac38e8ffd0e0a037406f834f0be20bec2e547ad804e0084017801911f60d3c1ae92fd1f660c6238ec05f180a0264606826d0576305415b8c110126005461281370a4a306401780190042009c06f8457183617c4202c34f25fa2fa2136cc110126149460c805f180a008401380df04da304410b8c15018a0054612805f180a067403585251832025c06e86f9097e0cce88d8c20842f024c0628015184a0264606805f180a067403585251832025c010802701be0ccc7fe880118f61e0425f8c0f1842085c05b85f118360e3c202870989be42ea199c5251832017c6028021004e037c136c44d08a2544c05b4093818a)) (q (ReplayFast.packedGroup 6 0x7f604a8097022e303412f8247018a001c06f85ef2019066660a81a7033230847be8c08828701549d84095aa3a309402a8c19247e483202ac00701be015404a814282230adc00380df022253520cac4630d95024600380df022654aa02ac117181a015460e8091012e091c12f8195018a1afc1f88c1f000e037c8ac8c09023a30140d28f7d1841065600380df028704740a140918b5602420a1c055183a050c048c0911849050e04b8117181a301402a8c1d04be091c062878f08be085c1f884bf183e30842a68f7a80ab0f1c04b8117181a097c12380c501be532411783ef08a2309435f85a70286303c03a827d016e015460281951036065e3ba86ef21e640a40018115044d06560d181971829050e08b8c0d012e091c12f8451018a0fbc35f85a7299230941e3822f000e050c60a8283032a065c602914500e6301c0d0906d1841065e0d28332832b045c60681ef00da11441f7809704be091c062800701be1dd48799029044e0454a954143822e30340f7806d08a2025c12f8247018a001c06f94df0eea40a42f78226822f025c0fe8281184a53446118117214e306208bc1fd04f20a04612814304fe305405a8097018a0a1410e8195181650ac08b8353032e302210ec249181606560f991ea8287305c1f5821d012e050c65095051815050e60b83eb007a08740fe8281184a117c13c8c0f00da09fc60a825b012e065460482210492302c60981430d16156c26e4221818a5394377421d83fa0a04612845f04f2303c036827f182a096c05a8097018a169c2da82330442306c3658c17007a0e2c1f5821d215d08861fe85fc843b169c22f80c5000e037c1248c0b23d6305c1f583d7203204743ba81a3180907f602b8097018a037c0fe8c1d2022306c03782211832087422b838f0492308c0488c0b18263094911900719e20b3c16382d104c6169c2da8c15180a192c0d1877520320f5c1f883eb183e129460b422183fa307402b80df08ca02dc0158c230b82453210ec1fd183a015c06f821d1842119c05b8467092253b4427421d83fa307404b800701be08841f88091183e309410e838f08ae098c062806f0dea1e1c00380df04d230240ca94fa84d3156c24484170801088622b806f03fa307404b80c50122309413182210d8e1bbc2d3803b2446302a10ec21d034a53520fecc23012e07f4116c5bb29a507f604b828501be536c11d822d191d025e6088c23012e09a460682730b8207f2134c269183a304404b805901be0ae41378455089e309460d827700ee02da137c2f3057209bc607826500da304c1348c1d018e304404b805907a6037c3ba9029190a0adc2028c2504ee42d405b882306c642a2202cc1107a609bc607826504d2307406382f300da1dd48148c850de61cbc37a875d03de0a3c13a861720b20cbc60a42f39826304489494ee8573425460842699822037c611809708ca0ae4606826905190ae613985c1191d09a604b84650122309406f8059213e303c1348d15082e0f4c0f7828f04ea101460a84310876306c60b845b071a10043c1878520521cbc3d78c8520b20cbc30b409787a6306484a809701223094146848d0572105c22f8405086210ec60d8c1707d6100485083d685730e3c1c594c51835065e1f884910ab6307a04bd09518320f4c06f8c1d0a5a306c04b8c0f00ea427c84d8c0d0b9601546028197101209ac2924197832e068c15c409798320f4c60e852d1836421c3bc8ff70dee025c6068265190a168c40482b71e1e301204bc24d0a5a425461180df05e6025c2fe46f78a5a306c60c8c1d0dee414460646f787a60994404912729dd14b660c8c1d08a2031c84a800701be01dc84d8c0d0a5a172c6078293216a09d46128c1529de53ac8148cb30bdf0adc15d94d48b97037c93f909e8a5b425406f80772136303460c83d30a5a309413b80b700aa3014a9385a388a2031c6098363182a53bc15d94eb20523212296c451018e001c06f8c1306ea0d8c6048c150332482c60794eb205232cc15b94fa8a4b535c60a440586ee304a1edc3ef299d0ae615c8c1487ab53ec60443d38e6230342d38c23226a0a3c61282710b5630642f191bf22210ba60ff823a85730da4604426fa4163042136c45107ce437a117cc19181a097c063844d000e037c3108c2508de11d460d8c2100de0e3c1f794e10de61bac3ba8ff70db240641ea94f9056e09ba116cc2508de306c23a8c2100de031c22681f303f6302c607825d04421bcc39791e084433d1410ec1a5034e540a0fecc232a3e32020e3c0d51812065660982cf03f9050e60f8263018a0fc40a18c0d048e1e3a0a1cca1059e47fa09ec5730b45045e01d8263018a1e3c0328c0d0db2015c81680df04c647843c78c0f119a3032048c0910133302400380df025254aa04bc2810b76323a048c0930122307a049c0d708d241d2048c00701be131408e91fe80bf0e5c438402184ee457200ac007280500460af8c06801b0364818400780be30142928c19002a301c003845d08ae11446108c1b183a13d47b28858800f017c6028021004e037c0038c21001a02446128475016e544c008826d181100462928c19027a30341f7802700420244612800718424ecc6088093191a169c02f8c05012e00440068099028643cc0d1911b1829024e0488c25027a30340038c210042009c1368c092766) (q (ReplayFast.packedGroup 6 0xd3c3368c408f070a0c0dd877d08ea0d2c0a785348efb0634a27888a8ef706ec14184751f0247cc039944f22551de614d8c688eef126c20794810965050e305813d11ee01240a1476f8b764b323aec15702ba06d427c4731a2a23e4a391c0a122651c7635d91868e170c9c1978b5e8e13118c20a470788b247da380c3db08a234d237fc18d008e062a37ec04d0092063a37dc7e70c66161a37cc0e902b11bde07481a902b104d608081350e02212a37ad15107c115162a28dfb09cd13a62818513244e13a2317c5030a2618bc3d985448de72a7c56f8ad70f3a2b72369c98317c11b2e23d90aa8d8f14a49d346bf8c1222b230bc03104b209f438b44618416118415a45ef8bde09241228dca8bdf36fc1238dba8b97464c2d045bd88fa188a159c7bf0e6e0acc2c445a38cea0a2482a4553877e12ca296c6331ead14960e18da888c322242c5445f8cf204d436987f688b714348d744578c0251e2202c77d0625100e017801d02111006543847d14dd0ffe03b846d241d0f5635286a906fd0f4e6a8812719950cce15093c485e7190432482e485a74e142fb42b98d760c848d242798cd609be5f682e484db18042b686231172161a08bc057022d08ce23881fc845b5174684422785324f8a09dc60d280d003e11986410c8608b410e82271512285414c8a7d09a2147418f8643276e003c3209199101a1fbc13483250e6e141418a8313056229a40a5825701f63ffc09d4269892e3f62119cad1044e194c119829925fe224a119c6690c824fda116c6690ca619041168b4515a2137425792ff01f6223a116c227151219b433486530c8208b408a84d11e961fbc3f687bf0f323ed45a4930f075608cc5a68221167e18142c6822d0c8219a43368227022a13449878233169a272c1058aa684670ef459f84dd166612bc244904108f635ca116c227045a2a2210ec31f043908be16084b90f9d04fe1d787dd04a21c1c09f422d865e0a7c08a84d12469089e3368a2884431824320942523420524110421da33a08749b742219cc214ca10ece272619085e30683fd11d507f60dd8532838f23dc1db81998066160412b8197881e44ea0a1c08701a63eb209dc0331e864d7a088c0d3010d037e04283bf0891036e323863f05c5026634b860f0fb5025e22981a70dd50256074940c81230c841c1400588a6030420e84e3027e1c2c80287870dca0ffc002807c80ab032c8a340158c3a11bc2fd401181a2482a004c409000f18248ba4003802a301442c8003002203546088261182a09746078263184a097ca7b8c0c80070044001809929d247e2001c003181a015400a8c050252304c60482cb21b9000e00a8c050006302c0f58097000e1b6480082271826015400880b90252044460486eb06ca0022003c003181600ec04b8015180a00440518129181247e409d83db012a305a001c097002a3014008809d000e04a460491f901b61b6409d8c1700061c8c8148ff70ef60244036806f181e523c60d4091802200546028129181247e409d8c1701721dd492380911842443460c83ef21e20f6a001c097002200546028129181247e406d86d90276305c028800300aa304c1b291ff044e0adc83c8c22800704ec60b8011013a026c00381e9000600cc1ed83971831036e02a8015180a304c0948c0906ca025c00880b9200200243758111033a428c6038c0f061e43f2004c06d00d600246078c0710a2089a04bc015180a004412380da812b43e460c4055802a301400880db00aa02541248247038e302c0f98c0c812b004405c8015180a30540d180970eea40a437586d900aa028c0cc8c1701be303415d900d05a6065c2d3805d07b6025206fc055002a301460a81a3002202e404b86eb0db2066460b80a1000e037ca7d8c0919e2050c605409780aa305400a8c050022028404e800700da01bc0048c0f1836025c60581f5282a305c0e381990db240040fe8cf1181907f615d8226838f00440508247047230320ccc011000e037c09d91f907a9025e02a8015180a30541248097181a0aec4234097aa32015660a8055012e30320a1c0110146050a04bc015180a004404b80dbaa02304204bc09700da303c00a8c050022544c611822d2455025e00a8c050346004405c80a10dd61dd436c9019032e025c06d8c11182e04ec1248c23181649749118c190b4e09b20cbc015180a544c00840db802a30140d1801101721bac36c80a3013a026c0038477012e304406d8c13058e0b4408b8c0b028753642308c18822f07cc8f34097838e004204ac52f1831015615b8015180a30540d180110172028c0948c0923f20354608824700aa305c87c8c1907de065c00080092296440202ac03d02760fd437786d9001240041134011812a004460e80551832016404b8015180a068c0ce81a5182a301c61080731f02534a04ac011183a025402a8c19012e045c606825f048e03140a18c17007a0fd4377886100de16f20a1c05518320e5c02a8c191f26004460e80551832025c23994d2827700f41fa94ce8023015460c82170286306c02a8c1908ca037c02c81fd033247cc6078117181a07bc04a809704be091c0038c6b0e36406c3c0905905f6123420b840309be04ec00841fd8286306c03780551832119404a8059012e045c606825f048e031406f821d0aa607f437d421d80aa306410bc5a728cd) (ReplayFast.packedGroup 6 0x499a7c3c1ef04ca09427c0c54f10a3028c4284e19825a38627bac54d09111016202831a9eb3055425180f8885701d42154f5780d640527a5c1b3061a52fa7a2c09f01661242568cadf0a3a2b425eed21917b92e0e289851117053c7e18e83129e1f41b41754f0784162872782cef1282239c2764c34725fa4722740c05121793986036825d0ee937ee06c84909bdb4bfc2658b929b9f4bfc5c084d51785318646b8c61095d372e32186470ba536fe22380af088536ee545860514dd36a62b68c789b071cc42ed4d3da7c219148214c5f8bca325a386c1010e1a317a69ac65b256934c623e86289a5b258c2838b84994f1934653463186b63a043af86312511348e4eb8b3a9a2b005ca2c47e58ad61f92635c0c118d5343e080894c9a1311bc20a4cb386ae413481f4ca9804e0422647c6010dd132362b281ab18d1320630d917498f7082c3bc4ae5a3a62b92635c41d089e1b32634d46503ba1592612c1011849310665481271a2d30d632387d4985f3b0474986211d9130960e19346984718044f34c219b0604a467b4c1f930212ca133c26b04ce3962162c2c5068d307607895108983125c28e84c09837196c32a8b1a9833140c3a34c178a06413a5ecc98317b1305623f847b1749304e32f91fa98230c849744c0f8832542a606c6bb2921302e2289528981311c48624c078356408a602c57d28a507e60fc942c97d300dca344be184ea3fea015c4632381007e015801e8def05d437b4b7b8c0e44da5afc069186914c62368530969b0c7c9e14b498ca246122d6c6590b592cfe3348dce9667197c7da401f802e007a595c509232d2a9e15192c0953f1aec69e49c5872e548220fc465083d23ee5bd8b8d0a2a2e12467cf8307ba111a466c04d1f9d22e6084804f238d22b60258399086e0f121b5c30f013e02847ac435f86be0dac355429d853a0fc4595429d853a0fdc1fc8f04853b0a7478348a5a4ea3b62449c4db0d6e1582445c63f0c8e1bd2444c107020a30ba13fc27f047d21f628a93e682ff05fc223487985122132438c28925ad21a6192870290c350dc09b918c8927045442343cb89260f2a39fc60f0e7d21663348e2f24e64b0c1408cf090a73dec2338851813e14ca427ce130d1637aa396c1af0e59211e197829f280116f630185bc903708d410246cb8c061b2a40cc29f0e05205640c8fc69007136c257480189b6047407380f3095d1ff67fc811b095d1f2635d832123aa0ae23e1d2030ce91c6e07d934c8e2b15c482146ed9f26179c1c841138c1e0d22087c113021e1bb214ec3f51e3d08462ee88c8841f5194246856081ff00941d5919f0fde4fb43f64041848607ac02080690e36084437087150d82412c696820f053a143430180ff1f811e9e18f814f23c51e1e2b68e07102a31f23c2c5fb0bea1e0e13e861c8e7f21e4311426d8c1e09b2395c18306e2078236bc06d0e55107e2ad8fca867f03540f24273a956454204cca570132288c1398a0d053203ec7cb87350e821c0c1978a6284e728cc1398990867b088c08a82c28603045409a4273860209cc39a87990e761f0c04c8a23141a325c52e820b19c2481431b8a5f0cd2298c7d78a5b14ae14547db430184e61cec3e18a0d0132288c18085dd0f0a50ec1058ce10b1a18cc19e8a43063a0cfc35a440b84ae081219fc3ab28422954284850514b6296426d91c6867b2834144921d14c50c0604c85e30b06181c8ca8783148509ce506809924d6288a04cc7fd14c6200404c8a43083e3f4426282ed0d721a5c3358a0d0f0e136c25584a714ae296c926851514660a6c13989210a161e9a139ca570a2a197c34b878710da21a4190810704e60c9419e833f0d661b5c40885090a061d2c52a8a59060204dc7dc918d09fe11b405b42738f0e21b4434838106fe06fc834887d05ca0b84284850305463cec1398a5514b23204205441f8ffa1f2204cca0d14c620043fe80fb083e296c26d89910f9202644c88351051a0a2439f8a5d04160acc719875f02664aba39fc5dd2086297c52a89850a0a0ca452c8a330936493204cc6970f0e1a8c39f82b504161e1452f828901311f263018a55208650ea20fca630d2e03ec3c3853703964d1c519924d094e12a424d8a5714b214ac83b84cb0a061f2478a887d1c2a0ff420f85ff2012112452a48019192290c3fe866b141a26441468289100229742cf85a10d4a12ac3464801841638d23feca0d0ae6297407d856b13221fa610591dd19c11f6e28589208fab0b94173827f05d11f366e681291a551ebe2ca85e28f5b143c8c6478f89b63e6a3c3c65114191e162ee8a5c8f07298c52e8a23065617744c28a5e8efb196c416477b8a1211f48dd413d8c0e04f2374c20b0d690ece02183b30dd201f235ac6510fd21a8c3e1873f292e1622279d4791389027619486b280b306440c4831f2795015e14181bb0efa11d402c80570ef60a0c0dd877d0f060c840c880e9026e01cc19284750c1a143c19b88d722f613d40fe86bb22361aac33685ff22da192c14b82d5058a0a8c1c3828501b2181c2b484f30b720272279c215298618943eb87d50e963d3435a830113a1027608384ab25dd015e0dd84750a66446c3c186bb06420274452828303761df402b84750a6a06ec14184f3029e2d44162834e80b314d40a7834e80af446c02c805703760a0c23a8535029e)))) (q (q (ReplayFast.packedGroup 6 0x2f1240ac2a1066e392c8c147dd902a0d5a3b0d0370ec2414a3d6c60321291d26293841109f11ce65f682ea8e1708d49e746cf8af2467230ac6032695155e130809689e7039c17342ff8a162aea092ca6315e21fb43cc87412876049407182ff124246a42858a5b0e3a182427042ffa352288c506829905fe296c284850314aa47fc52c42ff85fe131452b8b330e0629641928557231d1386490850d14a90bfe0ec86bb0caa42d42b4832508ee492c14293f085830bd4776429f9242141c52c412594c6288c5218a0d207e1fb419587410fde1cdc42591ab024a32ca0f7d079231d067647d85130a3a2df209fc115053e0cbc0ce870281c7038c5cb8b03173a2b0459c813f171605a439a873882d30cbc7a6902502d21f3a0cec7431f7a1d2c0b4c50f10c104fe59c829f065e2e0408a851d1f79038e09f819d03de0b0414f82ff065e4b3c2878af10fde1d2ca1b8137231a1cdc14f864d2236180407191a9282e05a41588ab885ff196c4b58ac302024ad2160c19d160a2a544a18265820239da0f7cb9915fe2af41978749259e04dc3d68964833b2b9c550865b0532343c95a413f82c2067413282ff09c2298c071c32f053e196c5788843259e1fbc3f686150e961d041d787dd05820afc0d080e303de04fa270c82916090bfe1908b9915fe2af4197903f0e9239dc96787f7026e03ec28787b9031646340df81d9170e48848db8b8e84cb2cd4550860109e506760b0870b13b62bc43f787ed0e961d043678a230cb60a7ca1b82ff05820afc132819d01c607bc531813fa59e50dc30091a909c204fa367caf10fda1d047a6870b115e2b9c5508b3b165a18041a4865b25564c5c9678d6d23161b3c3099322a4971aec0ec8090a47f18048d44829952a521c4db47c983b220a43e48c0ca16b42d4967496592ca2e1a578c675207e196c58249d78c32186c05b470b93ae2bc44eb870b1659348e30c925908d645d24ebcd23064e275c5824df59aba04a46fa5133a26645d291cc9810ea9307e7a481590df2307a39cc73913b948d6285882c81ff15b432b864d01fd0c060e284cb060125862818960a44f070c43852259e8612ba910cb9709ae2e3a90fd46b117148762b58c9ea433432c170496392c614342858b7492c7258c284895ea42350e42b3520f8b7616c4a415207814602cc0ee520580960a526e2cfd5095e127c8734d03a80a37140968d02a2d745ac1c047e98ada1fa2873d0e7031d480e26e84b4a4034a048a951ff881e454a8fdc50316e547e62819462a3ef4a048c851f38a061ad25acc04b0789276e59a8b9716b2276c57f51e797da4bda8eed4ab0e61360e32286491b0547569e5818aa3a706cc98351c1a94e1ba2827d371209d3c9e9b88f268eab4dc43aa442ba6e210aa800d37120013fee9b88ffa919b4dc44664ec9a6e23b22444d37111111f269b887c88b974dc42e543ffa6e20ffa808d371202146be9b891e6a34b4dc4a0a400da6e200328ced3712745465e9b894a4a3274dc48c95187a6e250c28c2d371283945fe9b89314a2fb4dc49b3500fa6e2403a8bdd37127652d369b88b4ca2f34dc49d24719a6e21c628b9d371272545b69b893609e774dc479d515da6e24bf28acd3712605452e9b892d4a1034dc48404c43a6e2310a84fd371213d45269b89210a28f4dc48f95145a6e245f289ed37122f102de9b880b680674dc40194f43a6e23d0a89ac1c306b544ce7c185daa25b1d0440c49db864e196c4ed86cea25715e49ed5129864250824edc28913b5449e300882c9e1b034c2464dab9e323c342718daa83330edc1df81989d8b0f0c76284b2838f4dc40e383bf11ed447602384b2a2371a5c531455789360c7c0a791530aae17b418b4557a6e20c7c0a7936f249e104c2ab86ff2605440623a8532a0f341e47ea50f3837e4a2a878c58f0c9506669b883c5284a05540cc50d58c9637b69b890d49b9f37b46e7413b849a04ea877c31f1465439e9e381909eb71a647ad50df835205d40ee50dd846a4d9286cc673240222a2865d39f0239430e2bc85fd1196431a85ec73710a942e676d8e6d0b563bba85bc6052129402e35d8321201542d62878c0c9d0f394c1228e86a1630bd41be430784460c1a857c65b27e117be09985ee9a0f341c0968ddea157091469450a79f5e136c1b74dd39b9209146e950a1864a4ff284dc4df082933fe037806b19fd33863df8737292e338284ac69927c90f2e26483ca9a6b0a6469a41738a2205ca846c4bf1a8d41e62a8928a9bc70c9c6f150758cd21a4282cc5072471414635f86452341413e3248ffb209b095c18c5031809e4cba816c49b1e91408e32386430c92175c9a194aea02b179c2eb500d8bea17ec13e944c844b182c1de8224a00f3e0c47548a98c0622a2793d38909522332757c57703e6167a6acc41d0fd52b669628a1495a32b3c5688ad8987731740b58df089eb3c5c79383e71e650cce27a8332983701a40378c3a89e313c423683a486670ccc202815e8f2f196460d407f889e1074241879700fd3146036806900de31423aacf4309651c1625d84b91d5d0cd60cf833505fa1d5438281409a7f35446ac8d3ea003192c7fdc4a31ff535663108d589ff712840194ff99dde188474e4ef19d3e18847784fd9a29202d46fd4fcf8ad206bc2b04fb78ae63ed664087849f673d243254f8f8a12) (ReplayFast.packedGroup 6 0x222c9b0540193ae17d2953c601151537de2578641254d33566fb812f19a94ff67e781dd0ad14fde1e884cf1db54f6e8ef943323194c862bc8c811f4217ea5eed15717b9217642e84b2a1a7434c224489f913e3fec27d4b6da3c62db4873502ba7b637925b6c08b013e057a250c14f0942104c27f4b4f816a40aa30bd25b218913d62bf861727850c9e5a78b6d064e2c9a1f9c69726410fa627a83e91e260fb478543e987e60fa479153ed88260ea29f3c609227609f42fa4bbb97763b0a42ec64510ba3d0a9f2c6b70d214f6e1f58de6974b142c5d253d98cd213727c4c64f1f114f1e01793c6a79f16ec2fb505ba0b62f5a9e3c41328694f1623585fc8e7f197439f53c3881a44ea994c5ed06313cf62bf85fc97b34ca427d4bcd8c06180453549839e7a1b4e4c186d317b214445e653b78a222e8a9d9cded00294ec63048014a26318249198dec9bf7425c6fd4d699ad22be2652c43d1e8a32926e8d1310ad1322e95282451ba13106620812f19154e961fa83ef1d4527764ee83f707f23c4a4f2c47f08f627926b3ce010252359a8fac4d909aa27f278bd1f51ae531166188129188915de2b8857693bf020c24849dd9e2e0fd479949d9840a10ac2ed490793b227744838d6513bd498e931822904be3ada9d1cd7707ea359a9cfcbed05c14e763048448a6c33e0c9b0539383b6275a9c7cf83241a23aa9c5cbc31dd9373ea13876f280d35a623e8afc9abf35a46af4bc39786373a9a1c4ad27ae3d0a992c4d9268541d635c907497874bfc5e14c15982a11fc99251d79cda04b469545498a92475a9b8d5150dde02ec62b53679f064b6c2fe53659f0622929b0d20d0bf94d7e73383ef1cd5005600a85f6a6af3e0c2dc88eaa69b03549ec427d84fa09628f7c5f70bf201dc6f642bd857a385a72fd04923de0e0a712ce25048a091c7194e259cbe09247124e539ca6092475a534b9d2e0fac74a4fed9fda0df283ed0f926812e0e0508b829fdb40847a28fed09212e0e05881de91f741f40ef419d833a23ec5c18b949ad30fd41f58d68a687133c4f8529f88ce15928b2c0d922c949d677483f51da922964529275253d2f0e26a84cf17854d0677483ef1dbd475e8eb8ed0a04302d4810532f837607f405a834ea5eb08d4a4151d787d63b6a8b0cf951c8509d61c3838123ae09d48b04b3d8786041c8d847c78f8e19d2563cac712f71424282850d12f52b1e3508b7112da4bbc2838ba4927324e42868ac692a325442868505124d2546491850714cd253e4a7850d0a0a25424a7cb3d0a0e253a8dac9410a0e2b724b7c5070a0a25ba4fac90f0a0e27d2584c4dd1fa9251e8e380fb075646d495a4945961225142828946963b4bd458e5323865e35b237dc6750fde1fc43df86faa62f081c91752fd8a1220b25cfcb4d25fa00ca462c6a911892dc65b884d3099a2e7a5b8cb7109922dd249ec6710bc924e649c85051279199624b866485ff0bfc49b4e798c1639e4a3653158416466a983c20701f60432525c1c5149514fe29f92aea60b17847765303820e04148c952fd8296474c76452f7848e3a4a977c50b1a99263e4c78a0aa08f1c8c8a250138a121df249fc1c3127d051608f812101e205124b6d01312d925664ac81c3208e2da2963c3a109591b2632886c881c719c407144c18cbe13028fcc0bb289114b6315852c839b13248fc40cb819607327dfc6bb1f7d43762be90dca443180496345758aea488260dc06b1835307616b8c1ca5d312749af422f8cbe08ba13cc2ed04f11bee32786fa8a8b140c2a2517da60245f242cc5dd10b11c061f78700a26f182c89b452d8d3a14b2113c65b044d01560cd8054800b068400241c7a492071a8cbd4b7232d19963288664839b066c0e6438583460e1296bd301282520de34d8836a2ff181c9ce497fa60245fa1d6c3ad0ade161a4acc959039625fa49fc1cb127d4b56080894a958f141c5634d838c82360a964cf8308854b0e30690d8a58312a4325528d810a014a945c08303212c7e4a58507163d4a2648d850b145149fe3069356a393053c8e4527b823e410424f84aea4e7048484581ab0701343e3058d0ea027140c4b74fa3922214344f34d4b81d222e25ddc12d1a952e5e7d181b320252bbe5dd8b9682a7054c57784fd0c92389a577c15309fd28c65188aee9eb32524422925e85530aa47ac526b94e2142454449499292142c2868b0a9f1f3e3c4f2850b12112d162688b4492932514284894893d3244c28689e8824b19c40924b8197023f52933d0bb0acd2c262868507161149766448b289f53164c7d45221877252a28ffc0f305c9472e024804d032146de05890caa16b15c4939839725b9414e1dd905294db180c53650798d763d722bbc63f0c8e19143ea80e7023a02c40db857686cf4b7c578435d86ba0d9a829c57107862bc2812c3bd09110b4e91582d28aef15dc11d80da9f7b070c4ad4fa9894a192a725c1b3213132ce3238cb29a1f0ef48e593e099674d042cf4bdf8a222f7a5eec8511b7d08660188218979f0bcc1744b9797ba2f3a5c7c41500620962101c2030bf12e0624d948096fb0c840c84b3580960642581c49b0c952b7e566850915bd2bfe457803295e33d0c8ce434186820d0c05b4abd8a6606d427f49db8c8a2224257496582523542457d38f095d218632a85030a263ea2414c4d109ae)) (q (ReplayFast.packedGroup 6 0x2516574842915d5241e54b842915351a7e09e94a3063e25244a242a982760104338869f131508be12b91788277241c09e83ab0c0e08bc15480410ce21af4927813a920f241c32d822f0cea04f41d582a9274a278c8d4894e928b0f0c1dd9173006612ac0a59330920f0104117813d07560aa4483813b8cb619d43f7874b128a04ec4a7c9ff085227aa4a2c9cb0852271a483c321027a528c0a784a120624574827821c845f01043039079128a241c154894f13120a6432d86750fda1d047a687ef0e961fc432693a513ee4e6c09d822f1391253e020860720f2253a4a2c907098a0aa432d86750fde1cdc9328988920f2514303804120f2196c33987ef0e961fc4154864d129e4e94483813b13ed253e09e83c30776528c18f8949173e12ac8b949498ae651224a2c65b0ce6181c02094a3027a0d3c3f682a9120e05a44d049078552263209dc84302760eba1a7d079063e053c250903122b2413c3638ec88553196c02086710c9a325c09e8dcf0756179434f86750fe20aa4a25834f16e2241c269842914a9241e53e909514d10d3e2b9834f0852299c5388a5510c311fc430434f801e296c53492c30bb50aa633880410d3e4bfc483865b0cea1fdc3dc87ed027a19c4020869f0912325c2f283ab1b9e0aa42148a7114aa11fc1a786a11c9205a42a580fb21e650aa154c13d07860eec0078a89055205a451d469f8c0e41e434f4907920e19c434fcc971b9e0a3434f49078c0e010483c930b0cb6010430390790cea122464b8dcf0a52285409e83ab08520d3c55a44298fea1b443f7877f085122a63018a248d3f0bd440943db8c0634c21a7c47f192209241238e22808301041a7894f050a19341ed84d32236258c34f8af91ad246ea34fc4d312c6446c5b8877c87b701041a7894f050a0f6c262890717f90f6e93183db15362aec857434f808225141a784890d3e25221a7c04111520d3a4a7c34f0082253c5648bf312922ff65fe84d32236258c3be8a2297fb24a45148a690a1a196c724877d01f61a647ea8a7c929312245fe8bff08fe30044a48d4c97fb24a45148a5b14d2143489f847b18012fce98588a8957711ec9888aba959301045b8834f192e373c712894f808212244a2869f929e13145ff847f15921a7c4a4c9490cb64a0a564c4c50ce226de6a682f517f9253e020892914d214348d48a88928b010448386a10c0628945328a550cb6358c53849078c0629a2454c52924be12246a68a150c564c449f8824917e514a63018a0e87b7180c564434f80824e947c7867105ea0d3c8fa911b0efa26da1a7d3a509123e3c6a68bff13ca2ff213dc55b1be1083e71f82491d39010613d84c500821aec1a79231212e459410785691f9e076c8bd909f280d0d3e33882f504f6325c6e7867110264e9426c890684f719c417a80410d7615cc09e860704f64d348b285670ad250cc15dc4ab252909ee33c87f50da21fbc3a587ed0082181c3388c970bca1c74761813d0776373c17a8813120e516413d94072222183430c88a9082a26e44f58169138d09ee303871d0d761aac6e7824d128a4d5c1ed82bb06fa40d413d918d0a520d3a15dc6070e3a528c0e981db06c231c44eb935f1a7e30bc15d898a928b50c44a283af129d51668d48d4d0d362742931cac909a62ad2800c47f17653b0e3018a0f1246089c5124bb3972a11ec5d94b718c062dc262cc101141d2ffe88d89631a99238e0da80b6808324f438a8040855315cca51915d28924002020cc971b9e0a3433882f1102619c49d28907264a19c49d2890705e201042448f8f13ca2ff46a64041827a0104255867128b20f0c1dd82f10c0e15cca5193db11c6512415448e386461aac2ae9294808319c449e8c971b9e04f41e188e3051a0bc42d3864d1c7e2ffc7368ec31d3a31640f5945d0082498aa2cc93d0e2a5162a2ec13d0776325c2b994a322ba51247a18b50a8b3325c6e7867105e20a3440993a51342514e4a891a8a8930a9ca2449f793d642544fb5451881e1afc3c294dd08d236fa49ec93d192d10a621482170b7903e612b830901f200ca761c34714423b0aa25c5b91ede23aaa24cc971b9e102a995d22b265550fe3028a24a86f195434b8c2310593f862658fe0a863245c28389f6a85b501c4758259016a4952a15c60314692946528899ea147192c1028f42a03b428c7c3d01d1f0d0aa61548032a26715e48994a5185122942a0ec409016d5056a0a899887730ee473c51e38dfa478a9a9ccc1012118f6333863c975b180c5d649e393c64d4a0b9ca3b146a05cc51b5415932a3cfc4cb4c238c06308a5a2c4d71689504e30388eb1f0644aa31ec63d26594e2e17b938aa5df181c11e8dcf1d5d4a0e97792830a12248a693cdc90252349a4f1c5030a12278a537c60314dd4e9630189929d4b4e94752538b89ba4e2a9f6cedf07d63b527ddc63f0c8250547dd53d1a8261582908d3d100650f6e3539433024206ac908403b80760f6a9cfd39f06294f467fd93ec904f209c5464fbb9f764f4427d5415850609ec2fb5413a1764ff2579c1cb15e5500e92494029f1318b47c454118ad64f9aa06c4750f0950263008a3c95e7070c4944327864e530457954039bda2c0a9b0c0a129ba080a685c133025a342a1a6c57923e2232c2e941b386260d3418981b3063143868df90e10be9057624f815c9117) (q (ReplayFast.packedGroup 6 0xcb41c18507075e05a442a83ad15490ebe0b98a27075b126c13a438382e6246c0b4891c84eb1afc8d0860d272105a681f87ef0e96210c1d7860d049a47c207fc697207e1fbc32786010f1205cc39b832d04ea141c07f8855207e1fb41c18adb02d22aa21c1c58307ce038a07fd03f0fda3d340b98383145a03fc50f438395322a74703849b29350cb6304871c84eb160c48d89190dce48ba0b9c58302e6043c103949282e7180413a8a970cb6043c1038f550756043c10381731272495c7cc91b084eb043c103860525561814087820702e614344a0810f040e181481f87ef0f7e16341d892ab126d043e020810f14d6010408782750a1a24aa13ac041021e180c8d4827515c604045344275a352261a106c2a70815043e13a810f0c020e0c566410fa07e1fb43cc87ef0f7e195413a80110c02248c5228a0f2556251c437820d041213144928a5518b20eb40e1852527c618c422f832d018a043c29083cd24f109d613a84570c0a1bec286850509c200941508927125a19b440644e18762138237dc6fb0c0a18b631683ab14d203ec8d891a915762e7a22bc77d0c0a51e422b89411e0e14340b9477d8c0a1df434d8b9f0a1a23f25cfd1a91fd220b23bec91d1aca290222bc60516e109d65cf877d08ae196c33a87ef0e6e09d222bc457152d2fce26f8f6e973f2e7c28686050efa51e448c4b9f8c0a1df40b991a91e0d1df64c9860500822e7c955877d0a1a1b9a3bec605235218b41d889c122361df25cfc6fb0a1a23fa37dc6050c5a0ec48d48ac286ab48bc14c937723560d541958be71f4a184c0d28beb231518b632686fb0c5a18ac91d43e7a07e1fd436887cb0ada009497083e718f919962b6866496db0a845814b2b8c1a44ca4a3d03f0fde1efca2989471fa916b630785ac94d3329c31586352569299e25788af287a12b2205c5810815296624d93c692db25ec4b649eb877a4d0a3bfc6070efd10a62be842892df140c4b7487d8afe4f0a424c60325d9209e1a88fbc8eff02d47db46b58c0231ea296c65f10f90fee90f8fd4870751e44f542b381420aca15cce270a650ace872838280f33e0c8ba401180821ad40088079104e09a6a3c89a082e714b47c4882c80f32874008c6b505720104434801107f601e44c98a69290e28d48c19495026e09a203cc041002201e45ff899880f301041fd8bcd002240fc3fb87b90fde1efc32a94a7290e082c86082b30b1a15ac31b80fb075646c425a84c500f205cc51c4079896619041908849236240fc3f787a50efe0cdc64e9183028e1ce409b8257043e48ac3aa9057050a014c03c8177010202444eb86a50bea0ff42768b2b14f90fee0088c01179a2ff2134ca6723022992008d03f0fde2db45e682691326521c1058a3505660cdc64e80fb249600449e94269864240fc3f787bf0caa09a433889911b520ec463c84d907f62672134d03f0fde1efca53948704160acc2c680fb07560ec48d884b314b2295c519864904d12db65b68993179a2e7a5b6c60516da359447e4b6d8c0a2e7a1fdc56b0cda179c23d90d924fe0fea434c98900c6283235ac0410d6920362bc8b028d6b2974031899a85730ae402086b51846268434b89991326404c4c546b580820ae44068869104e3c1c296926b0d6a2872434c0410572203481f87ef0e6e2db434b88692382283a434c0410572203481f87ef0e6e2db432a869725fa2b649558a14901b2a345358a830a1230d215cc80d134219c417a82b917e5203643480410ce2203478382f518e3179c720480d90d2010454642b98f920ae480584c5101921a6338886926ea0bd415c900b101b0c94406850f22ca33ca434d03f0fde1cdc020886916da2e7a434d03f0fda1d0435d8671142e28ac5358299179a31c419081d905ea29dc434838098e335944954c35979a46a2600cf8f286d2ffe284943697fb46a4a3c925e97e740fc3f7873711fa262442a898a973f51e45b8d1a9123214345074b6da87e181413ad315141d010649e8275008219c417c866d0ae2528c09e905305464bd2593d2490936467258ec28913192c4e3018a70960f41a483685648e730a8439c831495f350e47e7407f818201fa575c60314892ba6293841123212b2694f8568958f18349fc4a7b85f23bb2492c9251422299453d850d23992aee34c8a8095374cac17549f7a1960b924f1c0b51fc5272e11a82ea929f475425949458c8a4c0c25949078c8a30d234fcc9d230648ac34f481b895e22bc7ed469f9c8a0b82214c2a310350d7e9c3906d05c109d613a92ff027a0eeca51804107863cec2b98607085224f43368af1258200b440d823504ae241c34f835f06ee0b8a483c32116d91a7e49e8275008204f42b983bb29460f0c79d8af10852206c12b8b4b233a129411a8ac71c4a4e94a2c4429827a0eeca51804107863cec24d918912790aa60dc918c846308c400a4275827a325c02085730786528c1dd86070ce209d41e194a307763cec303871d0bca19b4907941284eb17941ae8f3b0cda2bc48ce802d046a129478790168277076435d832104e90106020813b027a0aa434f83ab0c9a241c4a789450fde10a434d8e7701f6272c4f18b1d0f11278e3388b0893971954350860316162be43a38515160d25165758ae7128a3d1a214cb2708522c4a4a7d03f0cf2252659384d31609241e6a289070ce9) (ReplayFast.packedGroup 6 0x24ba43ec6a50d520e1a42ec0d72531210e08290d49033041c81884b2901b14ac369848908022f0c26e8f308fa34e3498947c397da2f62242c609014610242428dbe8f7b19ac318c6450c92520a154cbed055218c23c5d1b1020e04146f692108efb193c30086628eef3ffc8bc471fa6d645cc1df810709691a7634b8ff4827723dc09d89df1f59198e331860f0d391c6e02481108df73e0c46784488de715e427a92dc8ddb1ef4910469d8a2a0fca332c52b130510ae8d086bf032e509442881b50855102e4bd840a8cb71a5c549463189362f62316c3bf251917e630491a1081e080228cc697157513be1508337193a460c0a3814b262648ac336857913ed12064cc84c91329117e20793e6881725b44b78ba4875f469c0738bbc87071ee47f0435583a6506219cc0a91f250cc619b8ce486170c7c30492b304ea09ee30483b7081a110a117c31f003e457411781b282a702146bd41258b06054c26c812482a7054c00786710b060bdc1858671042a0bdc14681250bce390474f8331049252ec13d812906a6355c8458ec686634d0493a8f83076e3f9496d8006861719c42c1937284434d94221420389560642100d40d0be9054e00786710b06179c9c54149863e120432281528277182405a84090406044e304840908d2110a07fc71f0701003e07f800f03b20ebc1908583211e0de433884dd25fe4dca071cf931ec211c4679400f8ce2003c35d80ff075e503c17a813a801f03fc19083af005652d43388113001e09d424e83b7261d00ae0839350801f1e5c07f83af064219c42c1860909ea14643fa86d1005606440a48579040222b407180070bf64b6c465800f0c824052007c5790c12001c306900d001e0e0c7104201805619c4901414981fe0c841d7802b0316064428c87ef0f7e182433885830cde05241d588ad243a40343c280b32795052607f8321075e00ac0c5813726a214643f68f4d0fde1e943a5860906a221744a784b3096a46c42c080b1016612542628b4b002a1e1412683fd029208042058305065a28e2100cad11c9e13bc56d41498e961e5c2c186f307064aac1058305066100ae1d784f50c1203fca5a86710b0604140838ded029200ac25484ab01c608042078221201908066f68321194a080405986ec84031824190815f031a3ee4456940080570ebc27a80ff296a041c08280330c1205246028ded2082044c100849b0a5600ac0de817b1e8a112a015c3210c1252d49e5818d1f7244f4015949e840319c49874149875e13d407f94b5020e04140198ded01f6044c3cb86710b06052424d84a70a560ce41aa84a9040202c4059861d06150d565a28e7726150c2e2f08efe84030ebc07f832101f6041408394b51bda13d401981490c12044c33893cb031a3ee40158443081202dc9d790b0829319c433785190fda18243cb900d0402103c8f783390c1a35d422f8ad0822703fca5a83af0b060c94089814902aa0cec2bc845701463ee41b5813710fa32543068349145e20a43798299196248da0a4c113064a1e5c07f94b5075e0c8433890211fde4cbc18580fb1112052428c87ef0e6e1d2c19c92cf15a20d5483b8a3a86732d2c5178a89224e34d42818adc8617062c8e993cb27e9044e07f94b5075e0c84338866f0226182419c830b26a2062c81a814b27650c2e08281071bda4ec412b830b0a433d0c86a41138ce219bc19280ff075e0c842c19021265e182427a835d21d2146482885210bf240d4a21818b094e4c1408988288bf318242fc8c950c8a16047ff84dd210114962228181096514863f687410fde148454e8ad510322aa2290c74b0e6e0d5451f4519a07e19e433a865b1291138638b91f104ae00ca22bc9d708ad1206207936e88bf1a5c83b840a88af18248f885f504aa50720a9c40f0d7e1e2c0a99100866328ec50f940910c629041988a3e8293182420786bf0292275c3c24149881e052427e402b8c1200ac89d93e70bea094c23489d70c390ebe2c181c686ab3e5c38d93f2866340fc3f68f4d0caa1464727860f1fba1f440d387c309020cc47f9427588ae2d320f7c1ef029e12848a9810722ba4ca20e3c215002106662078b8082ab126c924831d0c124684a128f69033205547bd80d3038d05ce62685ab18c905a677d85ab1ce903fe0b980ff02d209d432d80ff0cea1fbc39b88550cb619d43fc87670fda1d047a68355123d09d648c8a1d0cb619d43f68f4d0c0246a4283827517ce39fc287860d20a2284a13acaaf081e126c8c882750a1e15e47038ab282d328bc48d8173247e141c51383af081e126c27c85790a1e05a21aac931104a318c1aa445784ae25fa0ccc49b03323eb21c1c69d0d42449a07fc38308ae03fc54489310c02142c316445781fe28721c1c38302e603fc304871d02e63514555869b0cea449c3f791b50f7e126c2078777286a0eac0169411193d102e5428a2914ea199453e438381fe28bc90a922e865b51bc56388e881ff03fc81f87ef0e6e0cb41c1923f25424c544fa850b25210f9e1f385030a0e24a21f3ca7d0a16249a1c1c0ff251248fa196c173065a15e41d6432d82e6103c304903f0fda3d343f787bf0caa5144322856b0afe16048d0850f1f8e0c9491f86a10b0e0eac3bb939d09660c74023919682d340fc3f68f4d1c0e28b207fc697207e1fbc32786010f1205cc39b80ff0af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x275c0ea819101023d0a003c31d066e460c3e287cf0af219b41508fb3066e1f3c64e8255000e003692581d9051e03649334007863a0cdc8c187c5040a15e415094b1074a182400384571822020c0068446874b09e43e7880c840b327418e85ed0d5632742f885ed07fa1f3c2bc866d230604dc12b82a1296209e435d864b074e125407b803309de056405983a5040a13ac3f787a507ce13b453e84ed1502249c5399077038a0f2a275d03f105219e2102c6d312fa2a1c53f820500921c5457092a71eb50816275892d01f608141df84c5089611dc7c8492d8f561c440b8892e89df460c15085790cda192c07b8c9d04ae52c41d380330d7609e4277810706f24ed402592028fff2a2c95f8a1a8f9f15e43368b6c8f8b41fc6fc43b98ce20ee402046a38c9a1a8a102c205095d1a4e33486928f5b509ca0346a38d4632dc41647459cfa3e5a365c66915b90afe33082bf0e8a1f3a319c5710bba19a496e8cf1016a0a047c98e2e813b4ffc04e45d1863a14622c3c6071eb91466150932b0e711016829813c86af401c717422f95aa2932102c49f0c8a12d41df84e0833b32c424d8641033a078439192070d6e136c34884b5040a1d5c7b2916d077e32340d68f4305de192432089ca840b136c35b849b27a106761178405093e126c10284b509b641ac345925b177a3dfc452819d199d08162528cdb196212741ab8f43078a0854102842f08762ef40e88c8122d908161178cdb093a1924322851924b608142dd81fb23e1081659f82050c1252e228cc4050c92191432086b703a2075c449869105de085411a89d8880b1274324864129ce3e4c238889324b50d5e66d83bf0756126c3248495037e10141ab8bcd149a193c4c7858d0f76291484a8a4886af2f342c3835706b64abc28c8995132e268419290b315aa264c28e93fb0c9e14143ff4587979a1d7c3df85d10c9e161c2c6863312da1e24282892d1325174656a86cb14d510165e68a5d0c9e260c2c687c50f761d9c2028b530f5a2d52202d2af132108be66d8cb1093a127c24d86490c8a19047d7925b03c23dfc202868d096a1a943538dc5031e051c09b81e50142035c2e8860d045e10542fd8257235e1cc45eb819d1cae2b644c18ba717322e1c8fe8b7e845f190434686a51f5e127432292b30e3e4b7411a822e8ba3190434686a5093619146fe85f722ea30547b744058c823ebc92d849d093e126c3248645094a4b7439885d1080a496c96e906b03c2390c22584150bf62b1c18f88ca958f112c3558689158d101614086411f5e19240f0849f09361a94354868f031e439c0d485eb080a0b2c0d94cdb9962177466384a516f5331e24e86410c8a177496e849f0c921a3425a86a5022e40ea658c0a900ee01d424d8645219232c435b84db0ac244ec3ab4cb1814a026c0f24cad83060c8a59dcac3206e2cea653c2ef0cd60be2652d15d0635328e3828eac992b192c7c280f523493246140945b0b8a16ec163902284bf097c1218cda98f72b640e58b6b931e2932048c6b90121256e37381c515b1209e4ad8827038a2daa63cca0f28f2264a63bc8890965260e4c1899098e701c403b844698cb3ffc3674c158e3e07ec2ea4aef982a2bbc5e44c6393ba453467644c98992436a376c6ed1c0d316630494508ec30a243b04c4da2221dfc7d04c35a3ba3e4a42bc65110ad309e2279363184d0b4e3f787ed0f4a3d3419642318b72483205fc0bf1cc1050e915823105a504ee0a181490275308e8218040889f113c20c8806982b2bbc82d4c019d6a1c163828d49096e350a25dc4bb0a4609241238d1a97ff496ca6e8ddd0c392ff60988cad025a31da5e8cc7317a112ee29184bb215634724dacd0b1be917be2f78e24936726cc4da4be78512247a5f2d33b095d2f8e4ca8289148d2f6e05a9088955f0644557818e97af0e4434687290d6e2ef40c84bcf867e02c41484bc7874e10525e1c9bb022a27b25ded25b1c852e9665181271a212e7e33593e4970324941f04b4d99920fac66344f38806042479d84f2958f122429583d3199e067456390008c5b041c3164b4b88d218725a2c60715112b8e02987548c63190431846f188ea1bc222ece6708ba39ba56ec5dd0d1d2b56144899a959b384c70e86211bc12aa65548be48cc72f6c5f18be5178e4a9c3314ac788f6305255dd22b27520c4a4efc9df07012ace20192608c3f1a5c6a08c2b0992187c7d34aaf83520cfa554caa917b52aae8ff864a955343b45db8bc71b762f8c23e85151f552a96207917e953b4b247524a99a37e519c7f2844290eb19ac43a4a978c1615cca284a938c0e41e2544c573002929a6207943494b3012490b4a2d893628b251fc3bd1cf128b692b92d894533cec7d44a278ae61afa50fc515140b150c8e88e0693fb1a5c34c8bd693ef163c4a249f5838625da4f8c49b0c0e15cc5818a591d8a3cea137c2a104de0c5241ec57911964f3a10dc21b107a468a48ac65113590ebe33683ae902b27f450289151fc227c234fc69f0cda20524efd09d06fd21d635b88749307082c506497ba53628624b6d34f1425253e5de8feb24460b94058811c9293434c24449478cd62f3c17049418af2275c05b93c50bb524b61058a0e92571a5c87d49258806271248dc02d003200bc57848f79ea6479a13cc2a1066e09e48c148e988064ba2467ca87038a) (ReplayFast.packedGroup 6 0x199601d8f4b02ea049c65c451781e241aa0d2c24f1cde00ec0d081a5034e36446958e6305ae477a1ecc42526b63482143c7cd01e20472065c7871cd6093c7378453007602e406880cf1cb637341438c1d1cc60d4c13080cb124e1c4a143c0cf0f99093e127873884a302fc8eb424f813e028405187871cd6026c8a48e5b0076191c32190cb23ae18841278e72817f049c332403b807639b404f91d702621a7a03fc6f91b2100ee01d80a300fe43146e6407f837e01563dd8dcc8077028c02a803b1cce39c411883e31b063e3201dc7871cd639bc23e809f0142028c3c38e6b0a7a37348a28c4b006e035472d84530fce02e43f586e320321b744968be900760a1c366851718160f6473285a700bf16642f140559cde015462586d91b9a017c03f8e6880bf017c3c38e6b08a61f9c05c80bf09061e4c37087ea817f035472d80690f0e39ac22987e70172027c20b84250be2399472c825d017e406c3978ffd248e068469594e31b2102fe12e839904a247840f48e1f234a1d6405f81a1034a36440778d2a8eb31b743ac892c8e2b17c473446d9837e1c52369c4ab1cc9017e739805f0179113e26f925480bf1e1c3108e6a80ab01547338e6f0f0e39ac0688e5b00be113c3108e72889f39a43c38e6b1cde113c3698e64889f113c3c98781181d1b4e73480cf1b9a066c0688e5b0f0e39ac36c8e5904ba1b4c40446d9809639a406887871cd61b6401d8c750b3245fa01dc8130076387a36cc7871cd61b643b886d3210d017e0678dcd0336034472d87871cd6114c3f380b900be120c31084171ce239cc2f88e5904ba39843e790190f891f3e0688e5b0172002c1c58ffd1cca406c02587ce8f8b1e1c73580d11cb6188473987f30da7169ca6e405f819e1e1c735845301721e4441480d10da50156737805f00a91b4e72d826304ba1f14739405f80be39a440a80bd9cb6035439c405f8f0e39ac229809f105a1e4c3c086e100be396c06880d51896373420e80bd0da5017e131805e925b4e5c5f4405f9ce239cc3c38e6b00be303c732482d8fce1e1c73580b90906107420c8c4b1cca034472d8263105901563c38e6b1cde015462580d1019e396c4968621102a39cc7388e6900be113c732492d8f0e39ac22980b90f2220a67ab88cf0f9920563c38e6b0c4239cc8678e7080ab1e1c7358e6f08a61f9c05c80a300d2015469581a50dd61e442418425102901563c38e6b1cde114c05c80a30142026c02a8dcd2a1a396c41489279eae233e5f68d90905b39cc02f8e70905300dc3f387871cd602e436c879100ca120c3109397084a39cc02f8e6480ff00dc3c38e6b0fce01fa02ac0690f0e39ac737845300aa1f9c3c38e6b01721e44241841d101b3e0c73447e78fce028c4068815a1f23992406c78707ea39aa3f3c78726bd1f3e1cc85f1078a39642cc91e11c3d1f162f88e588f771f34097907119711e1e06b87399b9a1c5604f8707825e1b4e3e6869f9ea632e2332c4ab1971046e6e687cd025e046c65c46639d5e4c7a32dc60d06ad05fe20786090d7e08043c284fd08d205fc84745f9992e103c62644a38d163ab20a6c14d094650922f0c6690d19174623f92ea8a973e5c98390368a4f126c53444ef9e7e4b4426044eb885e3d8c0ca848921ea260489191c485670acc24644bb9d06091c759445789763892210c51520c2304a1c6c38d08421c1c9ac807c874b0adc08a83a50d16111c19b90d1208238140978cde888f3f941f09467005e047c78b43a5874a3f941f09467005e047c9d143a5866e43448208e09025e338a19bcd6f0d1635aa198c1c50a16152a185c01b2281081626f852a81ef2c4c41640d98c1236fa008c1d5016d003610084f8800f0034003827918be327412b8007001a15cc30380110c820812008c31d05422aec19b85d10661003600682150022182413c80070bc20c7464e825705422aec12a94b123060cdc847871d01b20b8417587b106ee0de431f86530cea1fbc3d280f701d2310207bc5f90c1208542f080f702b202cc3c283fd0e66505207bcfff09c22d2c18540d997da460a006c31d193a095c150800715760cdc13c80d90ba2190431f800d0d561c741bb837901ee525429586d3074a317c1f3d1cb04250e962f082151d723a2472b8243133d03de1d285e1042a03dca28852b0da6386c4ad8e56874b317c102cec5042503de4ba8a6f15c2198c32d87e70f121eec3da88150ffe1ba4572400d866e001c18e8c9d04ae0a8455d80d90ba219048c18bed04aa52c413c86a50c0e17ac2f686090f8a003410280f709f21cb497d8532840b08542f087c5183e13e429380b703b61ffc693400d866e09e4a4a800d01ef08542f08aa90a561b4c3328e891cae2a3c90a85ab0f0d036619b831d05424e7a003c66d0af2001c10287cf193a095c15094b123060cdc18e864b01ee036410a80110c12423c38e826f06f20e940ac809f1e8a36fa1d2c6091e864d4404284a9089103663368337063a23ac8bf85bb0e71001e13c87cf040a15e43368c9d04ae0a84a589183000e1a9435d864b01b20e941e5c1071e850e9625480f702b23fc4224880c81b3460c15085790cda001c32582050d4a45d435d82790f9e0cdc06c869f1c8a234c1bc82eb0b7645fc10a86d30ffe233c6e340d9a3060a842bc866d0c9608143529175193a095ca58831d028e)) (q (ReplayFast.packedGroup 6 0x4c40218cb8807300f46e681ab1a56049c03240058072001401e8dcd00f600fc733803d1b9a06ac69581af1cde12fc23b935f14ad01ee804921719720064093811d1a5500e601f8e6708a2001423b803d1b9a00ec0b0818102ee32e46c880e126be049c01c8d2b035601ec0f280b900fe048431884b2812f06ac04b40b9807a37340d581a11cde025e83680f30f8614aa03fc0c700d601fc1b0837b1cc6396c69b82611cb254549cc88130b323f3203fc03b00fd01ee002803d1b9a060465c81311cda061401d855d0d5601ec732807f809640ca03dc005007a37340bb8d91030232e40988e6d0aa239bc0d0855d0a6e049c69581ab007200fc23b935f01c201ac733807b00fe39a42718c2680ff00f46e68005030a1aac0638181197205dc6c880e102c200fc7338451087217b48f18e59102634dc8978e6280f70e2c06384510dde1e548f6825b08324a4c8a28e6908de1844739403f800a00f46e6803f00cb402465c4043808e419a01fc03f1cca00f46e681271a5606ac5f68d91024218c41fa8f83223e295c73484711cde14042718b8d0a2a309a01fc005007a37348048cb9024e34ac0d5807e800b0014695804304a23992002c0651896030423b803d1b9a00ec0d59069024204745f68cb9056e00b401380dd1b22059c04b935f0262295c73680b909ba15442ae8e6f000a0684734807b1ce602f416f8e63007e1ab4138896b04b217b492740bda70e0da45f081dd063e063a05cc1ab02421f444008d2e812f00f46e690691972312c5f68d9102ce06ac08e80dd008639948868f831cde0014734407b84ee11bc85f4065807a373402a80431cca11dc01e8dcd00f634ac0d5806526be01fe73883970a2e0f8409086311f1901960328161189600dc72d807f1c3e204c825905f299d01fe03281611896010c7328e5b210a24b436d86e123f101ee02180bf1cc901960218e651ce2019403d80bf1a5501ee01e8dcd007606ac0ef8801024241ac2f385e5005a009c82940659cda475c0988cb901ce511202ace6d23ae04c48348cb880870fd46258425075611dc01e8dcd00860154053912f00ca0a4202ac03d1b9a44bc7318055018201a401d807b02c2348436f8769051e41fc12d82710dd6025c0d1819f1cde303c6958d911cd203bc19991de80f700f46e6912f1cc6015421280c100d200ec03d87930f221e04147825b0dd6025c0d1819f1cde303c6958d9106da39a203dc8070a6e23ea032ce6300e601d403b90a91b22396422282fd1161010e62580650eda312c0218065884a1b8c3f540439cb6109402186dd125a4aa47338621046239ca02ac45508a639cc8bd8e6e807b06fc09787cd1972039c03d803d023e04741d78562807b01ec0df81331cda0154737812f19721f3407380c31cce02e46c880bd00ca12ac8c68e6511aa00f41c581090806011c6258165071a0ecc2128e69082e1c247354065836e4fec07384ab1cca235408f82b716620b8c9d386531cce0e2c01e8161036e398c05980b11b221174737819b01860194625807f071a0ecc01f8e69082e2e3a032c161036e398c0588e670336030c52b84bd007e09641c5803d036e398c059806b0336030c0fa80cb07ae039436d806520fe204a072c1f51c3e07a4018838b1cc601ac0df8bf717f21dac36092a9076a039420b8585082a15043f18e691cb60df45b340cb8ee640643b587752552098420b85411cb502f60df8706817306fc5f687cc80f706fc0998e6d00aa39bc0978cb90f9a030c321864700f6312c01b80bd056e0b5c15082a309563994065811b1cce11748db88cf1cde066c06181651cc639bc05c8259007f3964133803e82372fb46c88165071a2032065c4ab1cca00dc46a83f51f0639ac7b08bed1cd2100c6c88161071902f60df812f197241043e640b98da601fe73180690076448480c877504c20a3c72d407b837e04cc7368055025e32e43e680c3050e41040d88d9100d606dc73180b1008e01c4737819b01ce0adc15082a31e7604241c48161113e12ac12c8e5904ce0bf401f8b4309c639a41cf8e6708ba2354916403f85fa01ac28d82fd00d6050419a9005283500ee04d809f0076190c05e8dcd007e312c03d8161025e046c65c804709e501ee01f80cb189500fe1278e6f017a37343c38e6b0a7a114c3f380b902d6120c3c986e1007e00dc03e403f807e32e405e8dcd00f6027c0b0816500fd05ae3c38e6b084a0694732403f8f0e39ac1278e6f017a373429e84530fce02e401f816b07b239940d2935b00f9069603d87871cd6028c20b841d24aa39a205ec0bd197200ec09385171a5502f603d824f1cde00ec37b8d91034202f40d281f70425069604f80a1014645146258069006e035472d87871cd6093c73784530fce204c5f493710db6098c12e86e11ce639646ac8714817b035404f80a10146451462587e70f0e39ac026804f102639945f4905f22cd01ee12784df231a01ec0b0803b013e03d40ab82a1017a312c067811a817b02f401d807b02c203d404f8157062239640368f4b1cc6099c1278e6f034e0a143c38e6b049e39bc229803b0c8e190c32487e7017200dca8a8c6b0d9a204c7348425192a399203dc7871cd6093c737803b0172032c62580690db2373406a8e5b006e069428b8d2b0d3e51546c8866500f6398c2ab86de8d3f00dc80286e500f5) (ReplayFast.packedGroup 6 0x3e0c243813920ba1eac3a98305158238bc55f448795f62e2c1088b888803031c39b854b0f4a417406385150cbe3f843d98f4d0d5e18345138ab8839312f435940c78802072406344018a161a5c2008ab51322323c52e44018a16145434b847f098e150c3da825900c6279a131c4c70d39031e200850b02c2121c0638b5308fe131c13140c7890e19a42ee86b9042222d4063868c8803139c26488df0a16058417d85150a6e121c5bc8401098e14b42a1832f0f6a2c443d2866d20ba27c45d544e78992142c34b8bb704b213463da8fe08993142c28a861e890f13242438b77266612f61c18816890f1324285848705f6145432f86970e8e11fc13884c70a5a23745478543065e1ed458782590cd627c45da4487899214dc20584bd090d13264b9827112bd12f628a813920ba47f43d2860f0f6a2ddc23f84c70a85121e5d48b7304e3131c13842198aea0862164c2c902ee481a241c65d08fe3eac3508a0484b3193c852417f8ae617e42ee817e8333136c35b908f238a126c12c819887b70a241ed403f807e12d2240c57318450ed61da903a88c734f4020445d8c0a142437442c59a7a178a0f7c04f08060424936858f271104fe4c9813f0a0a265a09fc4db093604fc2c18a67027e160c92486b7058a07bc26d927b238e117423182ef068e26cc5dd44639f7e0764394944e88bb136c93d91c502ea08b415982ee858b4714082924909b6126c4578ded0d8e19ac7e88875249a500c2ef82c5250213fc0ba90b3136904fe4d091c509361a8426d813f07f622e47d1850f01d615cc32589910ca619a433589e91f56381c23d8811137226a485e8908827f492435b813f03df493c18f81ee827f136c8e280fb0d6e04fc22e84631399117626d849b115e471c92483bb08ba45ca231c9ad13de27547cb865f06524d1c39a81bf1e9a4f042b2413f89b63f4454989bd139a04fc4f7445da38a136c35b83d7020a126c457860715261aac656822d05de329c151940288b3126c215427188fe197c28a827088ab15cca3a444d8396027221cc7b7206d0b260d482c8884b1dbc331441d81ea230a20cc63f120d093e078824e80ab035c02a44078afa1c2a004c619001103e68ae80f887b31a6431e43d781ce2c1a0b8c1010a1605c21dacf510c650ece5c98b9d167225a45ae81c9839202721d8c321239d0eb626d8c0d1f7e0764190871d0336053c0a39092871f049c6bb40c78d1619a43038d23018d0e3610f8b2a8717198c85a43898c022eb21b6c0b508290da662082cd19a90d9e2ad8bbc8677095c214433599961a2c67343338082137469e42fda62e308a16fc60f25c50ace24d84ad0d763d747df81d906421d2421d8dd105650b5e8e284db1a9505ce0b98c6e859305dc82342919c120fac7004287a66e4cb213bc27d285909c650f86a11f55099e1448f5e82ff05fc62c42638cb6108212dc5dd0bc109660be942484a31904324849f129d093e164811e845f01348a14217a75a167a0f4c23f245648f20f2c33b24f907361a0923c834f51844c541a5a42a2a320d1d36b15fd0686820933b09650516820933b0289067ea3a83bd27ae25120cdc18d0dfe23d20bdc4f71e9105ae24d814d075a3ffc6f64165890e3f7a0a0c659039a132423b83fd1f61046e28e849725ca085c27340e5808e03a40bd81088197088c00240c78ae2167487c8858818719142c984b28183195c3e385ae817f091c75040bd8d2e323a05dc207207502e6300820b0dd218d495640ab86561ac204bcf53023a03cc2584025812e02ec30080250156085414682f91c560a249558a0a81574aac4c4402596d602e41448025098a02f44ca4025812e2dac05c8289108202ec3008ae1017e1fbc3df80ab024a4dac06083ab077e009464f85e7133a15ac336836681832dac05c809701760a248e3899512da134406040ab931202ac4c940bf8cea19644ca40ab8fde1fc43df909512da471c7ea9215075603ec32a80ab0c724ad205ec0bb018225b404b80bd15b22dac05c8289042a02fc087899309361b1c2f3898305f20ec423d8ed51dd212ac4c0855b023a4a5205fc0bb012e0494060896d0cb202f456c8b6b01720a244c488410c02126c05f84b3080e179c4c182f901f64fb4447927528ce3e4c883898c8183025c32c86790fe21fb405e8ad916d602e41448989108202ec3008ae10d32125c84a8f6d18f2141c37385e7130629ec17c80bf1daa1614364898d281e18242ac8220817f04941d584a5077e0edc01286cf133902f63cf809716d602e414485370902179c53d40bb845e02e614682f90bce3a7a04bc28d042a29443ff82f91c5501fe68f81291b8101f68ce925080f71aa4352916b10f901967428f370b563c8a02ac555252d010ea078488807b2af4295403b81de41aa01cc4df1ec500de3248730800b00f46e68055007a373401d80051cd6156c01b8f4503bd00de01e8dcd000a39ac2ad8039189600dc05d803b02c21244244844d08ca118c20b8e671cd201f41c7855e807f042407684ac807300147358043086639a421f803f007a373401c81771b22060465c80e102c2049c0988d2b1cda301c05c809706c20dec7378e631cb611642718261018a1b0a021c03f000a1224735403f807a373401c818119720014735855b026239b201cc0051cd600f46e6803b0072077c2ad8e6d23ae))) (q (q (ReplayFast.packedGroup 6 0x268c080850104b626fc4c884471b8502467e884e70206018408a898902020e72030c1030122139c35c8fd101f6410418584030fa605640f88667022a34944c880c90b4e01844c4883f13360a64180884b026a4b141048735037e1d0416180cb1322040c27386b91a262b240e08f93066e0f3483d8beb04d6351c1b18d5c83e33f444c5415981f6096c4c880c91315040e04884e70d723f444808115020603ec820830b0fa63494373825b122609b44c841038196024447f86511fa2240414c84e71faa243425e810301fa07c4487927b100612d48538649093e0eac5e8836506e2074c8e781590bfe165418a891112061b9c3bc41f1822a199c410932d07b20a1c3d083950daa1c0c161826b03e2004c7fb82290b4e16a41d28990897b240408a839da4f6321a048c4e70122069e2678990821704cc68b40918d72161c894809113250326136899c81233f4493d810b019602441b18d4702c23f441a88215034e349406480d31862203c7f3825d1a66509c69d40c98216069c23b82151a4a024419284e701922b6428484bd0349032608580cb042a349428b8d1306c6351c06486b906a2303456481bb228e0e7469d40918216145c04881a7225245920d3c2151a4a3efc6b9847d15b1042e10a8fd109ce04540858517034e4a9228bc0cb2252139c7e8835106ca0dd40ea81d921a206fc0b082150a2e34946ae8d4704c2203c61881810a3748a425a4517842a100408a8bc31372069c5fa86148a0308546438cb5022a069a273c4e713290cc626a847f066113cea13924089cf018c52b44d1a80a09242688e2506ea322a268c12d026634141ba8d28860f2f441ba8306898f3d04641827f1e3d120e2cb85e2888f0f847f2926086df2e0c5e8433d8b360852183cbfd1c490b162bc8f830be2176a142c3911fca2772138c27f26a5076e98088228197076c7e88a071fa21ae483a86910c860dbc16281db04e209b456b89ab060e032c192832f1e823c7c551426d822a09b2138cac313220c1c0658325065e3d0478f8aa084db0f4426784471ad6410466f41db8906076c138851d04e21ae434a90750bc6131c7f2826d0532076c162836f0d22194c425873b0e6a1b447a687411ada4c8c192828508ee3dcc19e8990850b183c31186270c060a141bf8321063a3e7c54b8a3884e31ae483a84c71fca09b416281db0c1e295c7b9847704e21cec39a86d11e9a189c6b69323050a0c941bf831d146d120e16281db1c0e204439b827184da0dbc425426d83b6131c1d582c50d7209c424186ed22de09b2241d075098e3f941628fd11446120c9fb8b1889073f4435c8691098e41d413887c90d2a19042ca859909ca0f0c4018109005a08f4116837b1026262a138c4c703b60b147e88483144609c406c44838d720eac16286951fa2295c58b84d508fe120c136850f0a262c6458a85951eba0fea0edc4d1098e0b141b790751fa23f940ed84e709e64fdc5e244f39fa20dbc26884c703b6139c23f84d51dca33347a28373208208b442e91ce89cf295c5ca81150996354c8208ccc86e710ec24441db86e61f2435c9075098e3f94268836f0d2219047e88ccd009e410408480e9045a354c6d381db022a295c7b98555032a13ec7758ee309c62efa1b9c4c70d721a4431f86430c821a541b985991ef10dce26386b90d2218fc32186410d2a3de43e486b90d22190483a86951fa2165427283c31006473c084802d047a08b41b988131322133c4f944d19fa22c6c2738a23099e0b147e88b1b14460f4483a84d089cf3f4459482c51fa20dbc3f489c089a34e3c76d44c78d72335a162c6b90d22190425682c520ea2a1435c869520ea178c3d7907514be1ae426886510d22190483a8a7915221a5c23f84c70a2a2124273869d27c229b2273c50b1eba4f844b942c58d721a4432084ad0d2a200c3e4804f021200b48f590751fa208f44ce881309ce15a4162916489cf1ebc1bd44e59fa249ea268d07514310dbe35c869101f60dba25ec4cb0a59121e4928f9288b3329c7d744018c9e24521f9cf9714750f663ce828709ca0f621d9c2491c750d5e4828acc857f4ce44c8424d84462c2a0e4ce191a31059e5798a4b123d04e614c8fc506564a3c12182be81b32bf403189ba818f40dc51d40898a2a1a5c04480c709962122063c1c50a6e031c0448417091e11f40b0872d17e1031e044841708fa14dc28a8489180502260b380c70c12142c17d85150cbe036409c8579001219a4044864f0c0207241f9408982ce036409c8669018e00242bc86090112142c17d8a5d08fe131c21081c98c1a1c5c8f885f5167e3e4c41e92688273134409c80890a161a5c3d2825920ba2f4a06cc0c702c214dc20781c918b219148d088511ef603620e4c57908b1059e06381390112132429b8a8f0af2116426884c90a161a5c3d2825920ba2f5209cc0890a161df41388a5c8113031c0e48329065e182c264850b02c2145429b813908fe09c426384210a8618343da87370e961e9482e83b3080215cc51385f711d60d5c295824d16422b6c18282ed1f2e059c773808918b51006547860b05f6289c4758b231f0619b489543b38c1a0ecc5138b6487671834513835716c504e606381c906520cbc264816105f6145432f85370802204499986af0c1a04e41d9835716b504e6306860b0ae6289c2fb88eb049a) (ReplayFast.packedGroup 6 0x19ac0e0831f00d201b418c90f706260aa416582cd0102025437b8c51185230fc0958c530d121a2ca078bc71ede49640b9408185860c7c150831303820aa4033806900da02047a882150c0e15cca039111021211bca0783410d12020c629813100050206161831f05420c4c0e082a905960c640a5866b00ce02046f690a281030b0c18f82a10626070415482cd059643dc5d8831900d201b40408003024e30a2040c66b00ce01bc0368177010a012c040813d016e250444082bd197e04bc6ec42bd9ede11bc15e88bb011a1aac3448bd0857b01b456c8dbd025e32aa154c2a1063e0c64335806f00d201b47458c4f074e14c40bb8e8f0552021438482bc855301b40378e8b00d2313c15482bd857a21ea0e0c2c300ce0702161c86700d601b4431888706061d2c3af8eab039621ea15ecaf51d190ace6dc8d930b5636b2154c43323710a1e035806d16be36548a282cd184109ae61985ab237e30e2114c85b09b609ac78d808d04523c6c35b8607281e21bc900850510ed09c60df93350ad109ae18f822980d601bc4398863085a09ac3a880fb0f52471443b8d0d110d05c60b8888302ff136c02f417182fe21ec441822904e2140c046806f00d605c479f8cfb11dd05c603587ab0e221d4c0b8842d0d720a1c459924f10690a1e35c806f050e0aa444c924f10550aa635c82791eba20ba138c05f098a01bc44885d1111908a611488e084d71d342164229912a1ae40358229116e10b43a8870f02e220e41909421117602347ae4229912a1ae413c88a3060220e47ae940f25f105fe441817f04f20c7435c826b114e0aa435588e7022a09c4114883a84e301ac036814f22a617b467b426b82fe0c7435c82a90d5609e404685090c1209aa0bfc17f10c5054624d91290c12103c29391a1284a05445ee417f90f6216c35c806b00da10b46eb874f0f1a33bc41f820b10de05fc43f4173910209c4034806d18aa17c40b9427180de01a4633426d8b764e12135c06f00da228446888c1091211fc08a8d710bda34e2114c08d0c12207a104c58303e319c401241c58a2a195460c41c1863e126c250814f043a20648ae405d8b06009200bc0171951016e02e805b1321069e1f98a14814f01d403b80a7015220ca0acc39724d9042e9428ba4821317dc68485fa81b30abc50a40cba73249d44c84099806649140844091942a24fc0e2893480c30af4096810a80bf018402f84b502b2026202fc0d90d72069c02f85951eb9017e7e881a701961dbc35c8091284e0364190805f21ea08f411c8e5f0b6a02d43ad91f724aa17f2065c0cb02b203647e884e70642051404880610d7207c412d81c106ea115c1cb926d060d070606c81f10d72096c0ac8fd109ce0c840a2805f00c2070468141f1834e036435c87af1eb9070656c84cb1915069e048805f0d721a3433481a709120a120d3cfd10196018404880d902b21ae43468669192e0c840a290f514ba08f439983751a06374c10584d1157e088c54a415981b20c8435c821502b212b42cd86aa82b3085406c86b90c821a342cb8f5c826b39ec1238ea881b3036409a908501b204d435c92e7045e12ba09ac6b919a603640658681026a16440ac938920e5056609a80d90b22165c35c809100be3f44559825b03e20fec258933b17a23e5420a8784826b03643fd84b481b3082425a8209027a04d42738fd1208201840f883fb034e340c0ac820b01f6017c048840b13fa2bbc74384cb01b20e2498e415980be018427386b91fa2070412d8158826b0c2c2018fd12082017c09a41a780be139c7e88a1515a2132c6bc8115126607140d38e1484133f4435c8091041208a41368be504d509b604880cb0412100c936860706ed09ae0308307019508a6660904904b643d2104c0cb00be024435c8fd109ca0824114868104d6096c0f790f506de08e2135cfd100be502c11f84a906dd08a635c8fd10d1a4b9c334823d061612ba104c05f00c2139c7e885ef21a23e5487c845683e3017c0f8849b0a5507c60da84e71fa250cc02f809100c21ae425688af095e04240f884ff08da457c1048a6721f2115c12d92ee841341fc5ec41f180be14aa0dac8d31035017e0da805f05ae08240f888d30df212ba104c1b50196017c16b809100c2139c35c8fd1235a51942b2901706ea074c1048c1e80bf06d406584e71fa2024403086b900be46b48c694650aca405c1b2837506e2082453386410c92127434694e7062a1c242f1848d08d2430a104d27b04b6519c24680b5047e08a202fc0cb00be0dc48e78607041108a622b915f20e6120c85342099fa20244065805f06ea07c40da84e724f601845338645093a126c278910b042a424422b94270bf9017e35c85691592024424680a109ce3f4493d81b5090e3744030820904b608fc22b915f20e6429c02f84b484131ae42b48ac9012212340da8a67093642ea0f8c0910d722be20dac0910d7207647df8ac9036a3c34a2741b5981a06d47df8fd1075a0acc84941c184e20c2c11e41a789ce032c50a84cb00c20dd45688e5282b31b9ca308301258902468948091061605644f5804d1a790566894809100c21fec04cc063013104d603084e701963f441ba8b831f2a08e47c9845682073e0c7b08444819302848374091895e3f44065933b28420dc45e8406189ce069c08184e70d723f440308be50122)) (q (ReplayFast.packedGroup 6 0x3e0c89585f1056a03ec9dd8a2d02120ef4a3a84b5026a20f42628a3904061fbc39b8207206e080c3f68a370986290209ac649052e2194259411b8ae2308c33682030fda1e6408d814103f2287414683bd0c16081c32a8a0b142228344c4826b099a0a242d1851d09822a7410f917107d6153409a41f9823614a45078a0b14222834266847b267a262208dc571184619b410187ed1e9a1fbc3d281f9143a284408d826a83f31a842b88c23050e050435d866d04061fb47a687f50da2181c0038c4d15263e0c49c91b52256183431188bd08ee143c0fc8a590acd0a1e3368a2c828315c4611866d04061fdc3dc8a15261605049888a2d159e4adc2a141418ae2308c3368a1514220504135ca2d142508a628e8be2840740fc7f4867483f3182c9df41e593ca26420e0c671032b15cc0b9c5e528e905c6351862b0c6a407a000c0010e4105be000921a80270004009416580021b120a9c47503f9044633685710221045e529828913410446150948280bb017408b85e7022216d461141178b8219b400382a122be490c8178117169a22942a4812f06ce40aa088ca61000e294414685e70b8219b41508235294610148af811726950176530805d14ba001c4c88111057e298c003903f0fea1fe4393876702a60c9481c8a4282a715c4150866d19ca2aac10f85bb0496081c4368041027a0f04270405d8ce2001c02e414d84162642095ca0d167620c45194125a80e179a089c6010c9e489a088c28d057e3a7a077c3bf1e8502b6056823a81bf53745a58469032a3ed206cd0f901660472047d45f1a0d023686b85e2810b1b2c352903a8107128c75840818c064f32037c31f1e3501b650a938301b101ae23388e280d30c840a381e503160634a07854080cf1824207814d0936037c898842a809315e40cb402b82660722005c4db094e0ef489b804d0bca3d448a1804d27ae041483188cd0b6e501a001c6a90882080a000c08100021fbc0954001800204ac040400190b61d2c21688630f4a1cdc00080030016081c15a82af01f618ec8d8806b00de21bc0b788768017000c00080810fe21e9439b864d0082043c7a7800b02e221bc85b887680170c7c03391b1029e1284083810522ba413401940038002021404087f106a2193403383ab00060104087831f10fe21bc3029163212a220443b8579029e12848c7903122ba2c9c71391c880070eac040873700ce081c0fc8051056a0abc8cd80fb052e207443f86070776217c4358873099a000c045808f063e1e9c998827506d60422001c59900de01a40468c6718da31747c188e502e60b447d440018002000c1de821480071cdc0008207056a03ec157863b2362000c259849f0c8a12d49748609010a0d44033831f249e00ac3aa84e104ea002c5cb402b8092054c01580d7113a2522005c00b063e18240428351010219c403382750682059435e400b8c12102408985f480031cdc00083bf1e9e002c207862d00071e94035806f0005002e39b83bf1e9e18243d2806b00de037c9ce80472362000e43b88250a0e13b2000c0670e6e07043048001006200bc24e8717081a15fc1db83a90a42172454c400180ce1cdc0e087bf00d203bc31c806d04ae000408687550756002c00182ad0b1621fa005c06700da095c3aa8f4300d601bc041843719260ab46c7400180ce0704036825700663d0c14c806b00de03ec08280e901ce0ad4a1282292012044404392bd1fe2028c0008d89025233fa000c0e701d20204005800100d617c42f98c23271204943368535237e220415482b3050e09ac6da8d011b62366c25f82490e010aa6042806b05a20b746c28d9d06a63662143c06b19ea04a46c0426b8b56361c0948cfc8453019c12b803301d202141a880810ce201ac0348c1b186e17c42f982f7187a2bc49c4888105a209aa036c2990c72020403382a900da0a1c5af80e91bda00cc6118229024901b6033806b00de01b46cb913b01d237b2143c067081210dc09e8125045200cc08280e9010e3fc418d80a1050d0496092808085530a6431c808100ce043415482bd086e1d541148125824a22aa15ec06f00da38a41568cbe855301a40368c47055a000a114c08100ce00b410685810852138410f88810c1a0302077c08501021cdc1a88671056203ec08680248107019c12b8033086e020c12a860906120c3c0a580ef015e08a436782a90c7e2a6a154c0a30c3a17d2041c08500d601bc6d191d9061e052c5fd8082845302141a880810ce20bda0e0c649052e0ac407d92e90aa645720b8c06b00de236c479816f8a0a13b2042c081010a04ae33a80810caa1964477408d80de01a40368c670be23152042c867010a0204007887f10be15cc61187ef0e6e081c8cd885a810b219c42d87ef000e1d2c2168862810305c4433885b010201ac03481c3020205bc3878765255e20fa040c825110605c4114887b10ce0704040887710be221c195806b00de33ec81e93de81073afc6f483531d310206161808104ae0a843358067010645e401785208107020c040866b05860c7c042818f02560c3c926826f0af21462042c2c301060204150866b03820c7c042804b096a4c245f6830f05ca1a24355808d117621ea095c2c301060204335831f0322063c0ce830f04de0256335851881070b0c0408257054219ac03383cb020e210a040c2c30542) (q (ReplayFast.packedGroup 6 0x1354033414d84c6019a0a3c5730c0e04247d0836d18990506084827704a63e8205bc31f05420d0418993fb04aa051c05b413988f6019a05dc0bb00cd04ae8368c8c8177018c4cb40b988c63f5c08640ab800e19b430484f5090a23641a686f31f26183430d8d750692143c1928a9f13ae0a3c0e98355285e06f40ae8c90813b082c670408981f60892037d427291101b625286ce80cf04ac033817f00ce0c3c095809d015601b44aa806f165901b60a68a0d0256019c35b84db1322096c044828914ba180403640ab829a290c4c88a63141a02243b0409d948628340a689910202070c04492b105690226187812b040e082c81d8a5c80db33843af87d704e24aba033c0ab00ce02245568a57039602e404e806d154102e60338ac280db019c036830f249e022417f80ab156e264452b8aad0a2a21e2036ca570156019c0368089155a04ac33586a71586197c28a81cb013a2a8405c868904de0c943ee40b980da019c0558ac314ae022455681cb013a2a841508ab70a2a1a9c4c882890172377c75a925b0eb502e65ed8bcf05723852044c06d00ce02ac187812b0d7209e40448ac280cf02e4033806d025605045ad8279166e0a6c52b86b901560c3c7ae896702020ac45cd83830e79019e0a0813914ba02ec055911b0c0205440bd815113220504055813914ba446c647845d0a162d4c033895482a304ac4c8814102722974036830f22361ae413c8f5d191e258c0a8833682f747cc5aa4139825601b4335830f042240ec2ee8571072622fc02893d51e7646747938138828305040a6c0b914bd0506055865100da0c3c095911b1322050481d85dd0ae20e4c028947727aa0a24593814d26321d7c3c4850923f5053609585dd28ee180c52a414181762644055911b14ba04f6300828919c2323c3af87d70a7e18a205dc30f0256081c81d80ba815704ac0368a15118e02e45c8866b061e446c0558a5d072640ec2b883bd07860eec1038b75164e3cec3018b850a0a20dc42b8a3b01f6493409ccfa9198d02ae4c8812b00da28540558b570c0202e45c8866b061e082c1448ce10e4a1f5c125838d269102ae095806d142a231c05c8b91061e446c35c82791322323c2bc8f5d12360cdc293896280db04ac09c830f00da0ed452e406d825602ac4c8813d04161ae41878a5702823d740a68b9515fa01b451d8735065e44b20a6c14d160a250c57384391fc10536180811512d6211c4a64141825602ac1879194827b02ac095830f1586285454a8a570926465455040ab8156290a05dc14d14b902ae5318a23025602ac50a829902720c3c52b81410e6e04f48cd80bb14b9050619587430e0504f651180ab05ca2852055ca23027a04e44c88661065604ac334911b26fe0a2481c80ab0ebe1d8c30686d102f629742ee814082f7096429c8628827b288c09c943b0cc20cac09586690bba264414486b10c1a050209cc0b917222c045cd830f14ae04e409e849302f504e605c8b9b1722295c28a812b16021ae45ad8abf027226420bdd24f166d04f605c8abf16022e44180896681133d7455089370112295a05cc0b9053e0d442d38a630c1e264415f828d130a0c941958329144621b45198199054204ac335830f0ae649340a187b119ca03cc0bd8257043e04f41cd83c30065087e095868b141a19442cc906520c6013410f8cc502623ada10fc12b22361e0c2f8847508d211144498a550ef6296a0bdc12b0ae64934150830f1512444491e8313016243bc0bd4199854204ac335830f27aa3aec2b98c9722fe085c926906308de087ca2b8ca509ee08945e340b9941a066452e80b913210a7e521812b00be295c26d86b9061e298c52d9333102e1ee47f08f5d124106665318a0d063604ac18c8a4300be0d4c18482fd03320a7a1a9c30f076204aa19bcd2d0a16258218dc30f0256465452183199322183c32e86a1051218943eb87d90fc21cdc3e08767255e0c6409782b10c7209142d74319825e0ad2187ca0d06320c3c3048a54861f446c4c88c8f1306160c10a8991061e17fc14682bf19c21f5c31484270836108c6248e31115a38b2187c991061e0c663038a5c861f18242c18215141a082c095805f14aa0c3c2448a5b08fa51f2187c4db02550c2609584db12c50c1e9888a14825729840958a5d0c022644a3c8a0c85fb1f6c52d412b94c20bf4095820700ba24f2095ca6105fa28344c882030ff21d9c3f78737056a04ac0038a43025e4aba17eca2314c215cc17e8a0c860717940cf42e58e6e4c544c841118c0e15cc338893d0bca044203ac07500ee44ea16fc2a720990b7642288a916910b5e1c78cea85a33cbc79c84e31b6d0b3634c94168597100c9dd42c395b2031a160c4690ead0af6576885512a50ace294903728550ab63018170855319c4160416982d23c0a143d4a3145109d61e792d6818f031c50a426b935e40dc4e7425f88b21e3a0b7cf8719090306307856d0c020adc10180c11c9e0b7c8f483490fea097c3e586d1205231f49708451019a05ba10fc31f04e907e61c581418ae21eb42e9411b9312262c47e899506022662088c21720c50176088866d0236001c2b88c230ce20a84325849d1606181c084906300ba085a088c11b0ae251d4003867100bb0be4338805d022104d6452889d0a91046e08d82030fde1cdc2b88c23040e40dc33686072642) (ReplayFast.packedGroup 6 0xb4c61688bd20b20b0c23b850f19e61b9a022c209001e4854060897b0b06000433880450bce080c3fa86d1283e183412494a0808b071c30480071412080c3f787370ce226247cb80fb02021b9c1ae88ed2496179c26e8df68003160c104800f038e080c3f7874b0e6e1fb402292150caa03040038a0912f6033400280e1131200047cb40e18412003c90a80c112f6160c10187f50da219c412194a10c1a179ca0f40cd8412003c02280071196160c0e38609242a080c3f68f4d0fea1b44a44883d0092183474880bb185a528445e81ed0a3e097406684530dad01162c18671042a31c2000c045056e001480e8305221204dc070832500022cc42b794250d92126405d427189f202ea131d18d01750966326878923524ef212ac067181201544524253a12e40841ea424b82f63ea2028c05122090436821810d27c21a2c2bb4229805a48e2113ced31d9a138c6cf422191961ef4a21421f853a019a108c39b24d907e600b81ef22da15a20fbc49d0af651fa0ecc05d060506ce177854682ab0b1c64c414189664a1c3aa4135842a0a34681808f034a2b6463d8be30a06132c495412580de0baa084c649223a3cea07cc62d11122bc2037cf53023a127c259400b824a06cc117867101c606cc00581f7024a0b2c03786070e3a313407c85732946087c2cc810909362ba49ed9063280e04d464a866f188206a49c941359faa46348628c408213181c2b9814081f3181c2b9925724a6085c2f28dcf02121904162406f81c604940fb82cb036619c417b806f00320f0c026811f096a076409a406f8ce20bdc07186070ae6528c00581250366019c108821f0b3203e419186ab189a01bc7c184df03f103e607181b30016528c2b9860703ee084410f85990ce20bdc03380f902124d9c7ea93db2682156c9ca40f9a94645742b98607043e166403381f51e8648943258221024203e444e866f02aa4d02110c067016650e483e421f8eaa46c40fa81088423049411781b283f33d8c9a041718a1a05c20fbc00b024a06cc10393751eb212240d982070ce20b742948307136d074e033927527da065e2328486801706cc0718671077a2dec2f283bd16f60bd40339357032e1524452800b0ab6068494a415d8df6119497841559f26172423588ea826b038c338806705e2074a092c0e302aa06cc3388067024a2a4c24481350b320bd48bf8f83268104d60aa80e3024a2a4c244867100ce2dec17a815c824b038c0aa81b30ce2019c17b8125091204d40e9cb7b02bb074c452413589120bdc03383bb0b3204d40fa917f280e4d042378f92826b0f0c109412581c605540d9812507760f0c10980e30366166433882f70c0e15cca5181f503e60a34a03810927323a7c306834f13660d2408b412581c6181c2b98155036619c45bd8135003600b401881f503ee179409281090b6e500a09ac0e316f6074c33882f70c0e15cca51815500ce1e2c0ae8641093a04240889485026a0c7c13e415d82ba06ca0aac0e30ce20c0c17a867101c606cc0fc83bd033e019c9ab815483f30ef40cf860b00ce2a4c17c81a10442074c2a4800b03b3156c94a41d3a6ae4e3a0d9c48101c5065e03382f502ab13742a441498452045a08ad25321c5038e0f8806709b206cc007814913fa02ec0cb806702aa2ca410881f90d52074c92e913f03b203ec282818b27a62ee48ef8bc925d2110421f811501c6357a0fcc1b3032e003c0fc4211801e17fc0fcd07903a505560d981490176003c0cb91990fde1fb43f8879902aa2ccc53b41558e6e1aec00789fd017619340aa8789212a2c7c89c8b0c82ab1aec2ff871d21063d7496a4149801e065c0338155208a07e43f787f70e6e1ee41088f9724ba32245928aed02920cc44a54149801e2c940a48b0d179a14246ad4211893603ec257867102aa13720fcd199165d0556007819702aa08443f78737210603ec007819702aa071c10887ef0e6e126c25791b1043e0af40fc92d5065e04044c341f9838e126c25791b1043e055410887ef001e065c0fc813728e1087e83c81d90005084603384d90f2e19ca0fcc7370e964fcc15e415582aa071a0e9cb29044e261a0d9c00f0ce241142f384dd0551065e00789ad00c7018c03340df8cd61a3a037c0bb00de037a006d49d0019037e30381971cba501c2b98b7b21c2019c06f9340832f181c24d81970ae6085c5bd87190019065e0cb860709362dec2b990e100ce06cc9a041978ae6181c10b8c972946103c513819703ea3feca0691a080df01bc05d41b38d4e12240fc855928d612ba037c6a7192e15cc303821729462a9424d93d5164e01bc8af81d3006645fc8318cb3180a17540d985c30d761224105d34100cd074e64b8607264215cc55293d5042e2c9c03785d50c36104403381d316f63e0c85a820b23be084410f86bd0ab24d0210fc6bb27b108467ea916900ce084435d848907210846033828d25724e64992420b80ce1a9c8c681f904160e442a78f81218a1af4147837c84173eec35d932e83f33dac247406f8c0e109403741d38d4e181c78d8b7b0ae6019c0fc90e103a64d020fcc5730c0e085c5bd8c970cd2151c1058413050e07e2105c6690c0e126c691803d09f1074e30385730912037c51341c3914a019a0ccc3e11fca4b1a0bdc3bb07863cea0aed2530425027604e828911f104f6105813c82a3))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6212ec39b156509661db8f3b1885090e09d88048427168437e8212845f01dc070421d8aca2b248aa4011839e0042063c31f248a030c00580e105be2064063917883b7076c770421781d2511a104c16b1c75081e728816b1c99080e71d816b1c7903461c386ab01a201ea0f8ce1302d638220edcee709c636920ecc03d04e107262658420838f4da45a78490838b002c257402b805607240948d7c838305fc12f41a382d63ba20cdc1af22b50656233915a82e7002c13840e3819a038a033c3c900cd05c61f6806682db0fac033416b87de019a0afc3f100cd053e1fa8066828f0fdc033413b88fe019a088c3f900cd043e267806682130f4403340f789be057a05dc4fb0175038e27e80ba81c313fc05d40cd881e02ea063c4130175030e0a780ba80e301c408440c18d52066a034c1cf00d101ae039806a817319dc0ed407d80fa0ba2055c2a51555029e30585a5045e089202ecde70d163812012c29100cd00761f48066801f0a14033400d942a375451d40018002267a005c49b01750026150864a800f0a2457b40018016001c00080090ce2003400e800f0ae6308c59e8173028d003e338800e801b19c4006800f804a080c3f78737000e00040e3860900ba029c83c806702d60b0c269800e801b000410187ef0e6e001c00486710c0e15cc611814302e6081c7a8915f028e418c159849b280e2a24006860d29ba02c404580ab15263d74063931309ae0de45be80fb017230ac2ec8adf04b102e610187ef0e6e15cc61182070002001c54980c70ce200240b987f50da216f453240ab8c0e19c42b98c230012457c0a193788047509c11e827f0045001e05580e3000e07c2055c001063e002433886070ae602e408885e51512501c10b828312fd003e43080ba8003000400780c1142d003e055800f0182030c37380e30002001c1328a3c81870004418922f1456001c51e40c1818200240e040c1815603042948b708183043c10380ab106203043038697001e00245e587f10c9a48bc06182ad08b61424494871d1239030e51a8007144902ae02e810f1626081c4988a1d02e229c202ec0090ce2179422a80cc801f003c0048bcb0ff21d9c3f787370ce2009449e82070156045c4988a53143a2a441ad805d055e0ad432b8a2f0c6a05b412180f68157003c0048bcb0ff21d9c055860301862bac49182892269030e0048671032a0092055c00f00122f2c33880250fea1b4449e8573235205cc4a8849b24a6418ca03860d0c4a2f9c144850d148901d61448a4e80bb088c82a919e8013002402e80e280130174060867100ba179c03a857900120a8c30482a127ce0094066840f20f202aa03ac0c30af201d400482a50546192433884dd034503360008a8c81870174060400980ba0024060c671038e0092004c5790cda017400086710012411458180c10bce14ac26e8f388013002433687310af2017433880250bce030c003840708bd030e304805d000219c401285e720f202ac54640c180ba0004577405d80ba002a05ccf510771022663180668103450c2594041a14202ea007c9a100ce022405d80810082003c29b800b09360a8410e88fc8113305c0074081801e13244ca404180820004501800f00ce02040008041139a080c3f787371f2e03ec29b867113de2c240e280ba8083020410187ef0e6e02e44e880810082080c3f787370112081c15a80fb055e18ec00780b912061fc432686970caa48d42ff80c108b6271a060c3bd018646c416980ba8113003c29b8671066501060668041040e020400782030fde1cdc81b89c70a120ab2040c9b10102003c04483bd00ce134c29b8861027602ea040c9a9134a1a6c00780811355022600089ac801f022407080c104061fbc39b867103b203ec007825d056a08241038a3e84bb0384044800b04061fbc39b81d901f60304007805d0fe219c432689a50d36116c0ca89a883b30384005805d0112030410187f10ce219342f2822503b223fc4d289a90d36116a0ecc0e10016080c3f787370112017449e82070ce2179411280c1206e0824481400f801e23fa044c00b01c2076404482438c1619c41de806700ba2a642f282f927d9022604482030fe2193410489a908b61a5c50e42098182043c10382030fde1cdc969408981c2030400582030fde1cdc47f8089021e081c1578639122e017448580670b5a244a044c0c111fe038400586710c160ef40338fc300ba242c26682070bca02242ec41d9800e002a070c0c1001600044d6891103e2038400389cc81c3080c3f7873702023e5a060c6710182009406089990d7644e40e340c193322a4c005805d019a4e9402080e10082081c10187ef0e6e09ac060927681c3080c3f8864d03b2053c07041d9863e1bf487540e1817642544c940cd801619c40ec40b9a06e081c05c80408183080c3f68f4d13424dec4c64049a36202ea022cc770c95003e7cb890280031804000826914390006300820904061fbc3df80010b1a0eac2c4856b0b06071c3fa86d1001e02ec35f8fad0c1a11dc616400f8b06082400781c70c12001c30082030fde1efc00085890c6e15ac3f68f4d0f4a1cdc326832d058641e4a4982cd1231000600085830412003c0e3860104061fb47a687f50da21fbc39b864d242a0304003860912f628243368579008a0b1c465864b2912012424a860d0176) (ReplayFast.packedGroup 6 0x63c10a8242831f25142e58f850425022e00184b32796000400184b30c8a1ae407f808d1192017c7ae85ff03aa0dd40df832102fe13140c7869923c6022c2d0801b047a090e399840104862662113d129000103fe000808d1192000c19086b90d1e22d43208227052a503c15580ff0a4a46fc0e142ab8002000c0468227116a02cc1f181c2852b00041138003011a1ae434786410966041c19088b511920aac1c08387052a513c81a888b03850aae00082270006023435c868f0c8212cc02f817f02de081415542278002023445a946700061ae4347864109660c8435588c902fe12247a2940f0862455c07f817302ea089c0b68ede811b0004190817f0d72004415c808d09110ae6000805f06421ae434580110006070c7c183e322260f840b989c50556425c1c342ab83863e0c0ba82af024d090e281824285070a0c0a7816b1e110a0e788816d1e41000e0008321239e181c00086b922720004001805f057a1a0c15c88c909561294190898121ea15e4998864b20460aac7c1839725b60c442fe4003800205fc1b986070002017c15e8683094a0ae4464940b00060c840a2817f022a09c639982708007000415e805f09560c841ba800284e33f94138828302762f0a15ec001057222d47f2817f06e6082a15cc00100221eba001c1910006481215ac0c327f50a9e18f8166853b000433485dd0d9642d4a11427984f205b40a38ef884f33bd40af8ef2849338dc1248e9284e335bc0b58d7684d739340b68e4683473b7c9cc8fd9034509560ba81e084a7051c74a42459c12386c25b8e1682930a3471a81491cad08be0848f24845309ac68142219e42057c798420980021a34334800e840728ec50a8977184a2f120fbc0010d6e50a4a1c821c8003018c00041df80e608ba0e7cf8302e505be005817503aa098c070807d07fd0506768816d1db503e60b68f1481c7002c066803d015f03340b94093893a12b203ec0b11f9101ee066860901c603843228200802305fc0088f4522ae05fc008805f091237ec35c868b0cd2177410a807b070e0c8418e837d1e8a01f425584a509d610f4145815b1026058c47e407d80be05fc0088dfb0d721a2c33485dd042a01ec1c38321063a0df443e807d1fde017c345817f002212246fd86690d72177410a807b10fa0e1c18e832100fa034c1be83252466169c15b822108522b8c07d84a705160014409816f131a1d144c4407d9e8a01bc4a492cb252901ee6fd84891e8a45840498e4301ae4a647ae862d281e02a4232837f0876094c0fb81412a3603e2008c05f0d1605fc03d801100fa095405781c31f0603d40e7806f07a6049e253817503b609c2057c07b00be004403e868b04aa070c7c1817f015e129c13880f502ea0aba07acf95090d02be0bf807d00f6177402f80110d160954259849f001641ac10a812680fb017c345801103863e0c2e0823100f605fc35c8443088a40242598d830c623e54a078252802301ec00885dd00be1a2c0bf8669095612940578b8303be3e5486680a5035a06a40d5848701760f4c14e8399089e15e42a99421042a3ddc03e8278815f017c25284ab00f61774345817f0d720d442d383211eba073c057818f17da082488685c11f063e34138800501ea03dc17d82a7281e0c3410d81271aa238f476082450709049e1838ccf024e080c28e85111765049e68f8127195d082602f8321095617740bf868b00f6129435c8f5d015e063c5f6821507a6082409d8ad8840704ec80140d182d611e466440af888222b4025817701c20f141028397053d01ee02f868b0d7201ec25580af06420342057c05f00f612ac00885dd0d1619a405782030b6608a487c4203842a0aec5f681630dce080a03dc01100be1a2c33481c30462170403d40d181a2064203dc07b226508a60598153a1964a52008c05f0d1605fc35c809b0142028c0a984ab038608c47c18f93090e00c41908011045203440c691db1e79054e04f805f0d1619a40a982b505720aec865811d024216d49c642b980be1a2c0a982b500be1ae40bf868b04521aa41bd84a5063a19a42ee811506420afc41e827990260b8408d42298146027c050809b13be00441c041538146017c345817f0cd208a413c885102a6070c7c187311f260e8413882a7083a0aca0a9c6b904520c7402f868b04f249cc0bf86690bba129414583d302a60c34325857d04360ae41c3881303aa046a15cc0d5057508a604f85dd00be1a2c2628669056a129415c8335045204741e9428ba8f60f7a114c09b02fe0d4400c822919760af471e944312b61b9c7468deb07a60404697828b1d350ae6334817f00be1a2c2ee82b5094a027c04d82b9003208a465d82bd057e054c15d80f5213a0f7c40982e702350afe04f86690af2432a15ec0a30142026c190801125150ae605182b5013e028404d811d02a6055c00882ba82a7028c87c84a50572098c0a9857928fd0ae605190f9013e456c14e8399213618241b082ba856b028ca9181c28567076c157c14f044d0ab60af8e0285533e0c0ae8442853f076c14ec16b1dba36842718ed682bb0574244429994f214745ef4291829e05ac765428f83c20d5a143c6470c86174c2398c98850b030c05d428389560b5a13ed26d095909de6d98f3509c63cb2096cd51025a3b92135c15115b109a67088e0b09c6362a132cecf02da)) (q (ReplayFast.packedGroup 6 0x9ae00189d484cb000c5b0425f80060d2a12ac003068d09460018b68848f000c149424380060d120eec00303b9078600181e0847b000c4d3422780062ac210dc5dd0001084e001828c840f000c4e942018d1600020ffc68f000107b6348800083c7000c5b741db8d0a00020eac6890001074e00189c2815b07fc05641cf80060bba0b2c00119d60cd40b2815f19b905960b28fe50002000c675816501ba1a1c34585c1197a071487c910d17b633a42b08cc3048e268428e851313d905960008ceb066a051c66c41618006185a099c003148d04c6354844a825b000c12a4127801609f40e240f38176038423681fc81cf110440540dd81ba0f4c09680e71f0612ac13240e78002037409684db0006039c6f580dd07a604b40f0925b094e049c0ba819b01c10376001800101ce37ac0d5805b00c641a408e90d1199600b40138019005e037407982a50cd604c43258ee509b6078492d93c9067e05848bc8f93228a3a6c76c820b18ae27dc10d944d1c7a3a34825899503da1b8c033816481cf04cc09789651dca332c25580e7038641b47c18bed03b6098a0d9c0030366000207fc0b3014602d423380fe834b44548df81728343000426280250d1601740b68de4831f44340e7417f800600041778ca7061612ac1de81ef20a6097c244800e82e339540af8e4c82df018c4d040c78006031a0adc003042a069408b828d1c65054e00085730c0e1adc12d88eb0efe08045a588928237136c000410d80c627fa057c50f0a3a02ba07ac003240e06bc8aa40a7858e4542046d15d274101ce0b8852280bf38ec0b68e3880a7085403f80a71aa90046a39843f0911000e000807300be0044345868305da014c001811f024200b405880b3047243e48874003800201cc029805f00221a2c34182ed094a000c0bf808d170603d4928910e811b0004029805f00221a2c040c4ab188101ce039907f0002017c02984a500221a0c03980a50d160bb4058823f011a000c0bf811a80e70004029817f010246541b9800100be014c0089195067a3f94345800302fe01cc0f181f1192e0432039c00100a600448ca833d05da131c000801105da017c09080530d1601ca040c00100220bb402f80530d161a0c252800302fe208ca058081011a046e399811a811b457c7c29186810300040088081011a000c0bf81e306ee181c000805300be00443458fe503e2000c0bf821502190206000801105da017c09080530d1612ac040843b239e0dc4620410d92b6081a040c00100220bb402f80530d16000c2558121077a08540bf808103c63102040c00100220bb402f868300a61294345940b024201ce0bf8270802301cc0008011116901ce000805300e6000c0bf902522c2178c10a8df112b63902039c00100be014c252810d0cfe00447f285e30b1e0eec1e1864b01023cec039807703be52b414f40818002014c02f810d0022178c2cc867f095612940bf940b02a6204c040899882a7000402f8053021a19fc00885e30b1e1ebc255907f06f6054a086c00100a622d47f2820a81030004262813b1dd20cd41e990d1025e213a029c00101020124029801100be1a2c001817f040a04340e18f8307c60f84059802f288e0aca086c00102fe000c8b0800100be014c3458081002204340ad82510965056e000805302fe020400886b902b504360008053002202040bf86b9021a056e2f18489118a435a086c00100a6004402f84830d16000c0bf86b9042a1c6c24490d71bf60c741be8fef12910206000800302fe017c04080530022100c1f0868b22c2070a040c00100be014c008800308060f84345817f038602042f184890c1646546fd8fec8103000402f80530d160044001840307c2070c000805f094e014c008800302fe178c2448081021903fe808817280a7000402f800300a61a0c0e940a7834a144c56c4053800205fc00188c9110a014c18e837101fe065c24480a702b50206026808082b7009410a895b04d5042e979848881ff05bc0a280b31f0611c40b9815b0115014e00088c90006068407f81451f06121c23881730166014c0458217096503fe0009421011b00040bf848880d3022c0b940538002017c0bf80031f2a02cc00584a7205a08140458f83031e042a001c00100be05fc35c8003011a232407f868300a602cc0348f4502df30d40a2c18f01733c4c032c16d1e45014e000806500a6017c190808d1192051405c884f025235da05cc00100060234464832100a605140a78d6680cb00040bf86b90086000435c8f5d02fe1224000817f22ae014c1908431087e05cca2788f101ed014e00080ff011a23241b280b903aa017c341800300a601948118045000219144eb8dfc80cb0004029817f00ca081407f805f0d06023446480030d723e0c0b7808b1ec2107ca07827282df000402f80ff0d060234464800302ea12cc4e286450c924f2c27992dc80a700040bf8065040a023400180531f06519c1f089c502ea022e6d5814f04ed014e0328053000205fc35c913909110196000800302fe05bc0244053800203fc1b28321011a2324001817f0d72081414182991eba022c26380650bd22dec2f58215062e45f40ba817700a50196032818f829e05ac785408b80021ae407f8365011a232402f82271eba05fc001832101720dd40df8683098a022c0828107094e05d4a0585ff0d32) (q (ReplayFast.packedGroup 6 0x840b580dc80f701ac15c85b91db616ec74e93ab02d6268406e8f4522ae095c775406b81aa3bac428807d03ae091c9b6885100fa0814247806b00f5035610690971bf6035406e420d841a29e413480751d3909a64d0851513f5083610683071d3a045c12bc36f0a2a071a106ceef041a42e4307922b280e056a106c3e3212e11949b641f5852a15920ebc07d2385051e0a3816b1fca044476d41478222053c768412382be051c76540d58222053c0b58ed10a5e3b6a04bc0b3288d022608880dc80530224088802881133bdc0af8efc805305ac77c4015812e028c04f8031005a006c06a83e50112005435286a90c0e182416f8127078a511c0fb8043043d00560448257003600a40168ded01aa0052041c1d7028e020a056c29528c9022606a80ad001e00c404482fd012e027c016811d024643d41b1843b26c1048e09180310052006c1398f3b05560bac3528eae815b006c0188029041a3cec13980d5012e027c01681f5052a0c8c17e821d05d6002c05641f584d203542f1860b1a7a07d400d8029005a464c00ac0a10029020e0b6808284d3083400d8029005a028c01880d507ca122410f90f523263cec1398097013e4b04104422183ee1222106c09f012e1ff4091c1cf045903560918235003600c40148f3b013e00b406a811d29150356091823501aa086c17e8215041908268658bd083af3a8c0af8ea6836704440b58000824703540168271012e027c09181b3039e07b20d9c299045903560518031036602f67c98406812f00c40518f9301ae025c00780970572101c0e74097817a035c10f80a3013e03542cc85951a7a082419581d7012d082600d8029005a464c06b821f014602843ad8209038a098c8b4825716890826227878483b30884075c11102d63c9206ac0bd0bc5033e288851d021902f606b821f019e03540508031005a00a400d827104360f1405c84af154e3e14928914b01f60d740398065027618241668998817312a40ce4073870e01cc7124097a2aa0c2c0e2406581ba0d840b2820906fa019405c8097055602f40e784a916a20a8414b823128820e0c10982b0817b03740b28065039e0d84104837d01720aac04b84a928822a9c027825b017a4dac07580ed8b6643e40548af081d701942bc82e4817b08440ac8647058e0b9204bc0dd06c20aac12d821f095a00dc2dc85c11f0603b40058d8301660bec04b803f288e011c134844506260cd4181809112de02f204bc0dd06c20aac10f85c10b7212b46c180b50166073c04b87b104be02a412d8107230a085419d40b981ba073c032820906c2059410084ab094e02e417f8f83062e0a1c0ec80dd039e05941b08065040212ac25380b9062e0a84104864701d60bfc96e82871ea2372c30684c501723e0c01e808b026e03dc058809f048e03740e780b905fe394498d873313422b641bd862e862f3e0c8f287310c96442c05480b302e6222410b808a85ff0b1c2e7406580ca0e040b280dd06c208241be806505560bfc2f142ad855a383a158c209070e2684158823d142a269422689aa85630ac439a8f4d134226544cc83170d650bfe15584a9039e013c2c783bb0c96528c79d406581ba0594100806522260f848df802f07460e5c1d081cf07c60bb40b980b301ee022a032c0dd040201942558f128413046c06e81650412073c14a836106560bfc7e7803709522a9c1c293a08413082406e43878976057c2914209852a066410482ff043e0d842f1804f0f5e163c166818328ad0e1602782710c8e03ac15082c70de21c648b490fe806f087c2568471006d0e0e2cc91768703066410f437f8c16178a1bec06301ba0a640ea8f3302a2043c4f642a793da072c099409387ca14bc049400380060a9a003c003000d068e00181a2838f000c99341498006052202ec003038d000602e8000851f000c1474075800601d206fc0df00010dee0018c7a826b000c09a412b800604aa0e0c1c1000109d6001827486f3000c4134085810a000204ac09500010dde00189e286eb000c7254371800642b21b7c00317c50db6001914e8107020c000436b80064f2204cc00301310d9e0018aae84b7096c0004091800602421b2c00306cd04fe09f8000822f000c08b42c980060b220b3c00302cd0d8e2758000833b0004001819c86c3000c653435d800632b21adc00327710d5e0018bbc86ab000c5e7435380062ffa1a8c00313650d3e43a8000869b1a4c000434b973e00021a4c6cb00010d1e0018776868b000c47b4341928e000219fc00327010cf600191e6864f000c193433780064ff219ac00312b10cce00192068663000c86f432f800631a2196c00319190cae44980008647200400043219006000218ec0030e450c6e0018a308633000c5104317800642ca189c00312090c3e0018b6a8613000ca59430780063dc2182cfaf00010c0e001895c8603000c4ab42ffa852000200fc003003d0bf600190fc85f7000c92d42f9a71a000217bc00325390bd6001930885e3000c92242efa5ce0002176d24d00010b96863800085bb37f400042d387260002166cf1b00010b2e63f8000858b000c84c42bf80063f4a15ecf9b00010ae62a380008567000c19142ab8d1a000214cc68700010a5635b800085271a0c000428d8d020002141c67f000109f633e800084ef19ec00042738cd60002138c6690001) (ReplayFast.packedGroup 6 0x1c016802300660d9406e802105c2015c2e081c30956034202bc00706ca015a019c02105e60b84003929509564e540108273000e086c2e0917703420dec02f4023804600cc0188021005a01742348273000e12442448f4506ca15e4069908f0c1202ac9da818d095603dc06684488067008c016803100421a9c18f80df0b76122444b8b3109ea3192011c03101ba00cc35383490276008a019c021005a09cc03c82e305460be459880db05c2021417880dd0062432c83f829d022a2064409803304f6079203cc079006102160188021005a02140d882e100f316ec03c4085806200840168273010a16c42dd9218810b00b404281410041021601880798b9a082a02ec02104e609ba02bc3551de20372029c02104be0b1411b8dcb234d00b60188021000e00b424480c91e8a02d412f86a503b60c2402e823500f21914029815d05b9014e01680310042017411a82db016a0c2435380c91e8a097c003836508d202dc06983e7031a015c0428053018501e60109107068d0176018802d016a1a9c0648f4504be008406591b2805b0084018805d01be082c353823300f2021c06591a72366372c14383750059032e0db8344810f0b542e740798042017406f86a5041600c405f85cd00f10176018800700ba02fc2e084a503850176018805d004209cc14580f106ee032c10d82bf096643e40438bed06ea4fbc17240f180420c7c19e91b2819700c4010836b05f606b41ad914505420c7c0ce833d07be469a02ec0310042001c25581c30b8216cc05f82ed06b6017205fc63100410176003821b0956070c2d980dd0042445c09d805c816b12240648f45281e097a044c133060227d2018c0890b0602fc07885e304160f8c1f080b5212e00c411d80ca81e33f9405f80890b06178c10540bf800e02242c1802104e6519c1b2848901922d2c05f84ab087a12942f18dfb022a0ba406f8cd118761e8c78293b5122502fe01080c91e8a02242c1827300de178c1a0841901be097c35282a102860b9a044c089004209cca5186070ae64e3c0a18631290600240bd81c31e8a0324037825f068102260b7808900c609aa044c02104e60224102807d00160ba41af82bf01e60c345f687d48113022405f80f100c627ba078c51501a902fe05f8def0396035603189f8817f0bec1f180631dba04244f7408980c62802043c0dd0522062405d88ad053d01ee0b5804d9e3a3ca42718dae805b3e0c87c8068804300840908007005a046c7a2402d8042047c01680f1000e4cec141864b01ba15e4010811f005e0484059802d1f26001c078933b0506192c2f1858f052100b6010811f01e2001c99d804d04ee192c2bc8021023e00bc00c802d024202c4003804d0d4e09d413b908b016603c4120861d268a01ea026c021023e03c40178019005a0484059809f0162422c8ef81ff04e2090430e83e500f60c5418f8087009901ee782831b1d8d013601081210166047c01781ff04e20f94058861d005a0904868904123be41fc9cc81631e0a244a011c213042a2b640e38e2a80430224011806300d602fc044804d142a018c4dd806b040e00840038bc31aae076ca078a3b15b2071c881405d842a2b6403f404d80c6022409d80dd01923d146fd806b009a008400383570396376c0a381db281e090c58e8de3131501360318007004609c4044806b027602fc06e8357252a129c08a830f00fd008e010808900ba122406e804d000a09fc66092cd004601ea02ec08900ba03544cc405d8112008400380d5027603746fd805d28ce032411f8b4b000a051c0ed940f06a23af403a8e92828f001c1b2939481ab0084044800701aa503c01181db2986068c9cc8219212e0f9206ac25501aa3304650831904910356002825504260c6497b407b81ba04ec1938c2e809b04e4035813b049a2eba010c021000e02240f0807b0142028c11f83e301aa12ac0eb81c3034237ec1898813273201342c8828328ad035604481e1252901ee010808903c24a5400381e1080612ac06a83e1038606846fd849108d201ec1894021800e02240f08147053a4a5420184ab0ff6075c95d909710260c4c01081a083af001c0f0840309561fec7c981c3034237ec4098312828f02240f0929501ab001c18584ab0472028405a84870922070a05fc571043651d2044c11b000d00867b0814f01b9001e109802101aa001c2aa80bf286608b2003c2130112001c0a3836f021201d603a899c828f057c74e400781aa084c0449467000e0dbc74b400781aa0224a338edd1db60a540f68641017e001c25c851d1a9e477c05d40d5811203520a0c2e102470be408e40bf8696084c010407b80f60de2044c2130111001e1098007011309c40f682950041001e4d0800703c60a2474e815f01123a5a003c007057a0082003c007017e0a0491594070bc502fe003823f06960082003c9a1000a088c010834b1636001c08481991d2d02260448f6704a501ee00280bf0b5649c2010c07b004203560a380dc80430084a33848902460ef42f1815f1dbd01ee13881ed0d4a008403d815d011101ee1a68021042a01ec0af83b31d2d01ee010811101ba3d148ab89a102be3a5c12b8edc80d7079424480dc804301ac138834d03da1a9401082131d3a3fe406e8f4502ba455c0a08eeb00f6095c4d0407ba7563a04107402180d60ae42dc8edb00f6)))) (q (q (ReplayFast.packedGroup 6 0x12a408a82951fca003c7a2915702e20dec1224059852a0104352923300664dac0358d0f038a12d4257820501de191424f80931fca003c7a28363087a0164a238036812701ac02892de80c301ac0a4404180d60a5401980410126027410281c520e2018204ec04102de02ac087809c81570a5402880330a2a147444d800b038a098c0b984ad115e2fb407483991e76310c0d28213038e007204ec06b00663ce2049c29505f6024a020c0ab008204cc300829513422f145d18ad708fa0272020c1330156180432782950d2e02bc50a89ab158a072c144850908fa0f6c08982670fc21f7c49d8aa30ece1ee4150835903ce0102057c295015e018c4f640af82661a5c055864f039604f44f081510c2902ae0558295015e04cc5d08bc915a62f04a4689ef0a121a5c32881cb10e102ae03582950d4a00cc9ea848901564b6c0078407043e236482940af852a02bc26580d4815f00cc0ad82950d2e02bc128822704ca14543288848815f0a5405789ad142a2b2c14485150a122132057c2951506194434b82950396113428a86151682279c1508289109a140c4b8800b018603cc15a40ab80d60a54352803327aa122400790dd11ca0b4c19c905281270a5401980090eb63f2c049804b00a5017e02f9354810748ac2fe400181060002053d4410001026617f8000812b05fc000408f82aa0002043c095000102161b4800080ff093c000407ba04e000203cd45b000101c6167800080d70a6400040678526000202ac28d0001014613e8000809b0804000403383aa0002018c04f006600c41de804d03060024028805b001e015401c803680b7000414c8df280a3000400482630c0e3df43558299001d0136000800906661d5c007828d03dd00ce0ba8fda80630024019803080970cac06781d8806700cc254800901ae10bc7be833100960382019c4a9001249bc533817501c200cc02a804b8bc600de168815f009900ce00480318bc6003a004c00104e200241008299043600c401b804b1a2a014401980fb03de084493784a902b2222403281cf030605d414b82c701c20b94355869917de17fc03981e5027204fc7e089a880670004004821b006e012c87a8d15040212bc0199224809700040048201006212b410f849d000200c400482990402442c7c9856105f500de000803100120a64100936b000e012c804805b006e05d4082810700ce040c10f406780020a64355820126d609c421a84a9154e038412c8f8b013202948aa832a806f0004004829900b61aac100803104e2078419580f5006e06d4005843501c1016e000800904020a640258031000e40249b586a9026231cc95184a90d9d00c600081cf00020024100805b26d63d847be80312426020c08b836f021e02bc07c8f2480630004004835700b6035c14c8271087a10ec1df803101721aac834944103060dc49f4945680b70004004820101ae3df414c920909121d5c16094390152073c197951b13b60b94a2083cb0a36067200ecca318021c148464009803a0d940e081e104e20024354831f00b644ac00081c1000e002402d806702aa07840c2872b033a1712033c271221d016e0008007038200740f08009063e0d6c395833f06d605e435482fb04e2302402d806700d60bac3d88dcb1e76513405d91250aa62fca035c2fb0356447a033c00103820784004872b030a001c0ce82fe80b700040038271014e016a004c001000e09c4004805b058e45441cd800480b715ec0e082fb04e2175c3ad90f907420e7c259805b02e500260e081e105e209c4035800911124b72004c1c103c201ac00380710542019c0044071800e07040f082fb06b60cf47c993ea801309c42bc819d001101ae0008007058e00740e082fb04e21cc400284a52741019e0c082c905e9017e28993b680bb05940b58ce280b704b4045405780f63cd200ec01d000d014e0e2812d04c5007613982ab052a078418482fb003a1c7c9b580bc803b09cc155829505f61d6c0f0830913b60d5c3538053025a098c02b801d1f06022a02bc00104e64b0487c815480a712d4257933102ee0672025c4b5095e0efc0ce80e7242d00ce025819c80630674190402d83660ab2011c0c10215008604786210055004e000820104e62dec64b94a30495001e0e78000800b000410f820102890006010834f005a008401882730002001432290cb01663d1403c4005805a008400082d900620f7c029400180c6001c05f8053004200c455380050066008c0f085a704e60adc262831310d201ac474805b022a37040f5822b1fee015c2598553193603b407e81010002004c033890a80af23a4010800709560ebc0d080710205014e01181e100c60c4c6f840338062086c2b8802d00be0172016c02303c200c4010802d00ae0b848d983770066014a02bc0230062015c10d85c103c2001c94a87fb095601fc4ad81a080af008c0f09394805b008c018802d00ae017e05980231e8a121c105405783c2001c2e08f450576070a016c0310166008c0f08021234e00b4019c21b03ae4a52016c0b3090e3262011c02d004200c4011803300be3d1402b805d0b6a037c353834480bf008413980dd00be02cc08c81b10372098c03c80db0bb63e0c06c82ae80f3001c010827305b21cc410581c3094a0f7a02fc05700ba16d42e3820a80bb008413990ca80af048c01040338062) (ReplayFast.packedGroup 6 0x8d40f98d3d05950066026800d002600cc00c805911ae4f2c2b28f448033013401984ad095e00e403580e901ee1aac21d9438801b001c0098273001603fc006804d007607142568f7d20e20e0c028802901c231840be82cd00b610ec246801905fa340c4da8a09065205ba00cc00b009a12b40e2800704e60e0c83880191a0500a6005804d115e12b40ef8273073210bc79d90f1024d0066005804d095a0714630817d00b60c3a006c007002600441398305021a00640258263026e09cc1828a3b0652003407d80488033001c139830510a6004e00382730066004c0058019008200a4155803d000a12ac02e8c4117da06e498680e080bb00cc13982ab00af0014255807d04c500f60058f83007a05ca014c011003201040868a3b0026002c02684ad031e00ec15f80290652012e03182068077002c02688af095a0714019826302e63f6c0be839900b61aac21a81268033004c00c804d00c2071200cc00704e600cc18282ab06b6058401d4013800e09cc00980090032012c182820505f60f8c011404b80ba001c0098009009a01840cc84af0096191424f81af023a45541bb847508da015a02ec007002600240198053023615847e7806106464554257837708ea11b4322805781061ec2029c01114e90066008850f0656033c53a4013802201040098019019e00be1018132803301040098019040a3844017814f1bfd00be020801300320814708802f009a044470a401380820814008800704e629d4067805300260134256821f0c92066439885c101660ddc09240538082001c0088a75040a09cc017804d009606642d990f9072e170405480b306ee02ac86587b127ba4672017c007002201040868a3b04e600cc15582ef095600bc067813306520212017ca150ca228ec14d8205021a008c87c802f06ee04cc1948f0080473cd40b58f288033001c0088a150ca228ec14d8205021a09cc01980890626033c00c802305560bbc017805306f20424794405384e6023c9d0402f898a125c32f869904e60f1c87c8fe50132130423985d30fca1e6a011c3ab01120814019804d00962e0412d86b50669006600382730026013401f804b095a2e0424380190c921704059837719f1004e79a814f1e31004629b805300ae013403c82050022004c0178e1b0276008a017c537019e144c0998b4715ae1c344bc40238a0614dc0448091060619440e4814d0c1a183c2ff917506f1004e29b804d098a0ff47c18013007207c40448303092e13bc0b5937c80273e0c0028f8307fa131429b847703424bac044401180f2015c02680530a6e001c02e801100723e0c0d08013091210cc0c484a7020a041c03b8273033e08541bd90d500fe349a009cbed1f0600e40d0804d00260272008c05d00ae14dc03c804d00a600445f68c41020a01b2008c53700ba3d14019853700a6017402b80110d52008c026802f03121ca40d0806f096619142ce809d842a0dec693402f806614dc029805d00ae00442558187005d004600886aa805f014c29b805d28e61124244402380ba14dc03c805307ba11947b0802f004601b67a280f680bb015c29b8079040a0134029809d00ba03ec255806500d211f45f680e5088a017c6bf405d80ba027400380570a6e01e4102804d00a60cfc4e283e11f2602cc1bb80ab01164f7403640ab97da03dc2df82a52915017602b804d000a12ac02981f1025e017204ec00700ae01340298f83000a12ac03e84ab0312004c456407980ae01340298079013a098c0b98bed1f0602060408004813b01e40058057009a014c29b803d000a12ac04e853700f2015c0268053001600f400284ab08da14cc0dc8c40813b038403ecbed188100f62388f83007901e629b885304c614dc02480e900f23d140ab404982e646f4024407982e6098c29b803302fa3584244405780a614dc019805708ee054403c800b038a12b4457805106e6098c355817d1fb501e629b820502de140c28985431c2a1ed4097806303961cdc0e98f970479015e0a8800704e6014c02b80b300c6268403c81c501f604ec032407980660aac29b82050a26076470a81990b6604a48658d7880af14dc02b820500c6268428981d91e6243e40a7853a80af00cc13982ab0a6e002c0ef81c5095a22bc07d818f00ca06cc29e80eb03fa01f401e907107323cec17580a700f1014e29b800905f61d6c1f1805700a602740ec851302dd027629b835680af14dc003805713420d5c02681e100120bec1f1836b04e6001425584a5067e01e41aa87330496045202bc04d098a002429b800705f60f8c3ad835b037e027428a803b092e13a42a2813707fa0d5c02b403b809a078400482fb07c60dac13980330016098c0b98079007605d40bc8177201e0bac02483670d56191c64a84350e6601740f2838e813b14dc1ad809d02660ca403189c8813b013429b800905f60f8c3ad836b013a14542898a79001601e41a98168813b0134780406b81d205f43ae406180120664018800480b306a49e5405188ce455c99f803c808300cc08d85688067001c0358295006601040048357001d0106020806300d60a5401989ed054e054470b404180821a9403580331a1e0a5402884ad0552002c0128205042a0dec030405180b20a5402086a5246600cc9b583bf09521b3c02840938e660a3a028c05100d600cc0208d0f00b2)) (q (ReplayFast.packedGroup 6 0x3c13883050022002c006848911d2154c259837324660232001c01100660004007827105560c1400484ab002e000c00884031f063e4c88581730166085a001c0330002003c13882ab0022004c24384ab000a0034182800900060092002c0330002003c13882ab0d56004425583050026121c00286090911004e00880330002003c13882ab0956100c182800900263d8400d80fe802700cc0078011000209c4155840309560c140028f832216022c01e40118012003418f801303160414008800c802700340a5801180220a8400340118066003c00082710556003418f830505e20024005804509562cd4621400f801e00040e0400f80020034008800f00ce004c37a94671f063f941f0920d2226022c1888f3c8027003c008800900020034009800503e212ac1028023019e3104044807b00fe2fb49fd40139e8a00340198043001e0044004800100260054255801a802b00447a28195001a00cc02180090016000401c84b306c60eac00a808906f20cd418180cf0dd9004e0068033008600240008bed042e3102007c011001600040068033115e12bc00782050026010c7ed40159c3638342718d8c80270664008800b000212b400791bd006d00460098173237e00440048001002a46f400bc16700490056000800f002605cc8df800900ad004e00880090002004c23880ff08ea07c4044830306f204243078f2a8027214429981b901c60004245800f222600240008f7501010046063800c8013002c00680330012004418f801302360bec02183e3000a12ac00a828501860bda00ac011001a00cc009811b0086002417d83e30002066c011831f000a12ac19e940f00be04e416b40138012002c00940118012002c0088013895a12bc7f280308023046c0f0400b8002003401986410c920bbc182800b0012078437a80430009002e01980010c820c1400582ef0022004c0cb801a8027004400580010c820c141028033093e0bbc32480051f061cc404b806880230004320830500660aac253800d063e0cf46204001809a00cc00380170032004c00a80010012035c0028061244a0f0c1654001809a0064009809f001a00cc00e80111ea6214401d801f000a12b40218dfb093e41cc00084891a7a0dbc1148d03019e0dec70a401f800e0064009801d009a005400b800d05420154254804f073645cc00f401d809a0064009809f00aa12bc32282088033003400382a1009a01540cc8f8d0e62002424f80b3023a2f44006804d0332001c1508f8d093e015439880b3023a425c00494e7046203ec01080648027001c026800d0066004c9278019003a04140838027000a12b4021800b009207d2013c017001a001c150805509521654621837f04210076006831f0066493c00382a1009a015425a8191073616542208b58803300340198013249e013400480190f5e12d200cc00d063e001c0048087225e0c94019924f0bfe01340188061000211dc08b873f00e9004e006800705420154009830b003200241b881dd063a06aca5e401980260134019801907ae3d4c7ce804f1e8a001200cc01301f6005c003804d001a006400e8027000a00b41d584a9012a0244189833505da15ac230402780320074009830b002e007c2548f43008e12243048948803f01344578007095a0034176858f00aa0a8412e801700661b3c165401d800e01340198337065e08740da800b0052038200cc0130616005c00680070542015402680b103260d0c175823b04da029c12384a91e8600140008279006a011ca1c80c504c2105c1b781170056043c62286130d99004e0268013003206a45f68bd0803300340038013068602c41508055003200240d581e905d5006602684b5001a001c0099085002e02cc0e6920b095e127c0e28033003201c40958f45009a00b403983128033003400b8007016607341a182a1009a015401981bd05d608140fd833701de50e2009c04d095e127c08e8012802f003402680270136029400f811d002e004e0ee8bd08023013402a800d0066028404f80a3015a455400584ad006201040fc80d3249e030ca39400d800e09cc00c8305001a078400e400d800e0044009801904e60034182820500a6033c017821515b2395a017c19f0911007600380110026006401f873504e60c140868a151476003401784970cbe1b242b5801d28ea122201fc273060a069c16180fb00730894244401d84e60c1410a8ad902ce372200dc205004a02240678f2902da3c6200cc04d003612b400983dd095e00c40068019000e00cc394801d020a51cc02684ad07ba12bc0188221009a12b4457827300664f841658259014a0874919401d84e607bc159843b0d55006e026800d000e004c019804b0012446406b8051003a0dc418e832d0f6208ec00d82b3007e1ebc1b6401d800e09cc009864929ce012c02881d10646003488c8009009a084c01c801d022e01d428e810f045d00e6026804b001200cc00382cb0026084c139864929ce0144006836f000200e40a9405186ae004a025c04b009a00340198051040a07dc159908e80a3004c02680330aca3d14322800704e6432c0088a150ca21224025800d05661aac86b85ff0269012e003827300261924a738645009a00340088033009215940298dfb1e8a033c86581c71801012624f8033040a119c8aa81bb20da07dc05287b10e3e) (q (ReplayFast.packedGroup 2 0x4c0058003001212cc0078271000251dc006935d0aa600444748005060a43e496d80a9212e45742e780928013000c00782710016000400684b3002643e41cb80a9001242d41e1915d0b9d002600580030966260408e8003000200246204013800a002400081f1002200040078271060a059a002c0010006) (ReplayFast.packedGroup 0 0x1001e02cc0098f93001a002c88380068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33521 : (runProg 6 (evenMask 217) (s33521,get4 s33521 0) p33521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h22 h28 h30 h52 h56 h64 h68 h76 h84 h86 h90 h100 h106 h107 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33521 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5178 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),Z6675,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7466 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z284,(R (R Z4235 u22 22) u86 86),Z284,Z284⟩,⟨(R u71 Z1174 71),(R (R (R Z5291 u22 22) u86 86) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2050 56),Z7045,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3106,(R Z7616 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z452 12),(R Z4906 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1470 u30 30),(R Z5449 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),Z7187,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,(R Z7794 u52 52),Z3433,Z3433⟩⟩,⟨⟨Z689,Z5037,Z689,Z689⟩,⟨Z1655,(R (R Z5678 u100 100) u107 107),Z1655,Z1655⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7294,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4051 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R (R Z5209 u22 22) u86 86),Z921,Z921⟩,⟨Z1931,Z6898,Z1931,Z1931⟩,⟨(R u56 Z2888 56),Z7494,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4327,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R (R Z5328 u90 90) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z7075,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),(R Z7696 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4925 u22 22) u86 86) u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),Z5483,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z7208,Z2418,Z2418⟩,⟨Z3505,Z7824,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5072 u22 22) u84 84) u86 86) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5719 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u122 122),(R Z7355 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4124 u22 22) u84 84) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R (R Z5234 u22 22) u86 86) u127 127),Z969,Z969⟩,⟨Z1969,(R Z6936 u28 28),Z1969,Z1969⟩,⟨(R u121 Z2956 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4471 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R (R Z5361 u90 90) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,Z7121,Z2210,Z2210⟩,⟨Z3319,(R Z7736 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z623,(R (R Z4951 u90 90) u127 127),Z623,Z623⟩,⟨Z1590,Z5536,Z1590,Z1590⟩,⟨Z2472,Z7240,Z2472,Z2472⟩,Z3572⟩,⟨⟨(R u12 Z759 12),(R (R Z5101 u84 84) u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1757,(R Z5796 u107 107),Z1757,Z1757⟩,⟨Z2649,(R Z7401 u28 28),Z2649,Z2649⟩,Z3778⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),(R (R Z4196 u22 22) u86 86),(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u7 Z1137 7),(R (R (R Z5256 u22 22) u86 86) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z7011,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R Z7586 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4591 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5406 u90 90),Z1388,Z1388⟩,⟨Z2299,Z7155,Z2299,Z2299⟩,⟨Z3373,(R Z7754 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z4994 u100 100),Z652,Z652⟩,⟨Z1635,Z5602,Z1635,Z1635⟩,⟨(R Z2501 u110 110),Z7267,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3616⟩,⟨⟨(R Z807 u76 76),(R (R Z5139 u84 84) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5852 u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7442 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z873,(R (R (R Z5194 u22 22) u86 86) u90 90),Z873,Z873⟩,⟨(R u117 Z1900 117),Z6886,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7472 u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z295,(R Z4256 u90 90),Z295,Z295⟩,⟨(R u56 Z1200 56),(R (R (R Z5297 u22 22) u86 86) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7050,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3116,(R Z7630 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4910 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1481,Z5456,Z1481,Z1481⟩,⟨(R u62 Z2362 62),(R Z7192 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z7800,Z3447,Z3447⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z5057 u22 22) u84 84) u86 86) u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1659,(R Z5682 u100 100),Z1659,Z1659⟩,⟨(R Z2582 u52 52),Z7301,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4060 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u3 3),(R (R Z5215 u22 22) u86 86),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1945,Z6905,Z1945,Z1945⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7506,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4344,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5335 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2171 106),(R Z7080 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3208 126),Z7709,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z4930 u22 22) u86 86),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1557,(R Z5498 u127 127),Z1557,Z1557⟩,⟨Z2431,Z7216,Z2431,Z2431⟩,⟨Z3517,(R Z7830 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5077 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z5727,Z1706,Z1706⟩,⟨Z2629,(R Z7359 u28 28),Z2629,Z2629⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4132 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z982 4),(R (R Z5239 u22 22) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1975 u110 110),Z6948,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),Z7547,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4490 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R Z5366 u90 90),Z1370,Z1370⟩,⟨Z2248,(R Z7130 u28 28),Z2248,Z2248⟩,⟨Z3325,(R Z7740 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z629,Z4959,Z629,Z629⟩,⟨(R Z1602 u127 127),Z5559,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2479 u64 64),Z7245,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3589⟩,⟨⟨Z774,(R (R Z5106 u84 84) u107 107),Z774,Z774⟩,⟨Z1767,(R (R Z5806 u107 107) u127 127),Z1767,Z1767⟩,⟨Z2656,(R Z7409 u52 52),Z2656,Z2656⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4206 u22 22) u86 86) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5261 u22 22) u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z7027,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z7591 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4596 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z5420,Z1392,Z1392⟩,⟨Z2318,Z7164,Z2318,Z2318⟩,⟨Z3380,(R (R Z7761 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z659,(R Z5000 u100 100),Z659,Z659⟩,⟨Z1640,Z5632,Z1640,Z1640⟩,⟨(R Z2506 u110 110),Z7273,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3620⟩,⟨⟨Z811,(R Z5143 u84 84),Z811,Z811⟩,⟨Z1820,Z6149,Z1820,Z1820⟩,⟨(R u117 Z2748 117),(R Z7447 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u22 22),(R (R (R (R Z5199 u22 22) u86 86) u90 90) u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1911 117),Z6890,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2832 56),Z7480,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4279 u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R (R Z5306 u22 22) u86 86) u127 127),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7061,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3120 u122 122),(R (R Z7650 u28 28) u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4915 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨Z2402,Z7197,Z2402,Z2402⟩,⟨Z3458,Z7809,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R (R Z5061 u22 22) u84 84) u86 86) u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1674 1),(R Z5688 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2590,(R Z7322 u28 28),Z2590,Z2590⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,(R (R Z5222 u22 22) u86 86),Z954,Z954⟩,⟨Z1953,Z6913,Z1953,Z1953⟩,⟨(R u57 Z2941 57),Z7516,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4380,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5346 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7088,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3233 u64 64),(R Z7716 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R (R Z4936 u22 22) u86 86) u127 127),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1571,Z5516,Z1571,Z1571⟩,⟨(R Z2451 u127 127),Z7222,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,Z7843,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z5736,Z1724,Z1724⟩,⟨Z2640,Z7382,Z2640,Z2640⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4146 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5245 u22 22) u86 86),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1984 7),Z6976,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7559 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4519 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R (R Z5383 u90 90) u107 107),Z1376,Z1376⟩,⟨(R u12 Z2252 12),(R (R Z7135 u28 28) u52 52),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3335,(R Z7744 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z638,Z4971,Z638,Z638⟩,⟨Z1606,(R Z5580 u127 127),Z1606,Z1606⟩,⟨Z2487,(R Z7252 u28 28),Z2487,Z2487⟩,Z3595⟩,⟨⟨Z788,(R (R Z5114 u84 84) u127 127),Z788,Z788⟩,⟨Z1773,Z5821,Z1773,Z1773⟩,⟨Z2660,Z7419,Z2660,Z2660⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4218 u22 22) u86 86) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5267 u22 22) u86 86) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z7037,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R (R Z7595 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),Z4624,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5431 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,(R Z7170 u52 52),Z2332,Z2332⟩,⟨Z3386,(R (R Z7768 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R Z675 u30 30),Z5006,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1644,(R (R Z5654 u100 100) u107 107),Z1644,Z1644⟩,⟨(R u121 Z2535 121),Z7278,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3642⟩,⟨⟨(R u1 Z827 1),(R (R Z5163 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u4 Z1827 4),Z6329,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2761 117),(R (R Z7451 u28 28) u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5203 u22 22) u86 86) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,Z6894,Z1925,Z1925⟩,⟨(R u117 Z2863 117),Z7485,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4315,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u57 Z1239 57),(R Z5319 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z7071,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7691 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z531,(R (R (R Z4921 u22 22) u86 86) u90 90),Z531,Z531⟩,⟨(R Z1498 u125 125),(R Z5475 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2409,Z7201,Z2409,Z2409⟩,⟨Z3498,(R Z7815 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5066 u22 22) u84 84) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R Z5697 u100 100) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,(R Z7343 u28 28),Z2602,Z2602⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4091,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u84 84),(R (R Z5227 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1960,Z6925,Z1960,Z1960⟩,⟨(R u57 Z2946 57),(R Z7523 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4392,Z334,Z334⟩,⟨Z1355,(R (R Z5355 u90 90) u100 100),Z1355,Z1355⟩,⟨Z2196,(R Z7097 u28 28),Z2196,Z2196⟩,⟨(R u126 Z3303 126),(R Z7730 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z609,(R Z4941 u90 90),Z609,Z609⟩,⟨Z1581,(R Z5530 u100 100),Z1581,Z1581⟩,⟨Z2456,Z7233,Z2456,Z2456⟩,⟨Z3566,(R Z7849 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R Z5091 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5742 u127 127),Z1744,Z1744⟩,⟨Z2645,Z7396,Z2645,Z2645⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u86 86),(R (R (R Z5250 u22 22) u86 86) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1992 7),(R Z6997 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z7568 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4528,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,(R Z5390 u90 90),Z1381,Z1381⟩,⟨(R u12 Z2262 12),Z7147,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3351,(R Z7749 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z647,Z4985,Z647,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5592 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2497,(R Z7256 u28 28),Z2497,Z2497⟩,Z3610⟩,⟨⟨Z800,(R (R Z5127 u84 84) u100 100),Z800,Z800⟩,⟨(R Z1790 u3 3),(R Z5837 u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2664,Z7428,Z2664,Z2664⟩,Z3828⟩⟩,⟨⟨⟨Z247,(R (R Z4224 u22 22) u86 86),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R (R Z5280 u22 22) u86 86) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2036 56),Z7041,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7607,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z436,(R Z4672 u127 127),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5443 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7178 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3425,Z7778,Z3425,Z3425⟩⟩,⟨⟨Z681,(R (R Z5028 u107 107) u127 127),Z681,Z681⟩,⟨Z1651,(R Z5661 u100 100),Z1651,Z1651⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7287,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩,⟨⟨(R u65 Z847 65),(R Z5172 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1836 4),(R Z6411 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7461,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z5182 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u53 53),Z6677,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7469,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z288,(R (R Z4247 u22 22) u86 86),Z288,Z288⟩,⟨(R u71 Z1175 71),(R (R Z5292 u22 22) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z7046,Z2052,Z2052⟩,⟨Z3107,Z7623,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z454 12),(R Z4907 u84 84),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1471 u30 30),(R Z5452 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2351 62),Z7188,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3437,(R Z7796 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z690,Z5040,Z690,Z690⟩,⟨Z1656,(R (R (R Z5679 u100 100) u107 107) u127 127),Z1656,Z1656⟩,⟨Z2560,Z7295,Z2560,Z2560⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4052 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R (R Z5210 u22 22) u86 86) u100 100),Z926,Z926⟩,⟨Z1935,(R Z6899 u52 52),Z1935,Z1935⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7496,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4339,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R Z5331 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z7077,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7705,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4926 u22 22) u86 86),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5486,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2423,Z7210,Z2423,Z2423⟩,⟨Z3506,(R Z7825 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5073 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R Z5724 u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u122 122),(R Z7356 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4128 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R (R (R Z5235 u22 22) u86 86) u100 100),Z971,Z971⟩,⟨(R Z1971 u110 110),Z6939,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2957 121),Z7539,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4478 u100 100) u107 107),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5362 u90 90) u100 100) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2212,Z7123,Z2212,Z2212⟩,⟨Z3320,(R Z7737 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z625,(R Z4954 u100 100),Z625,Z625⟩,⟨Z1591,(R Z5551 u107 107),Z1591,Z1591⟩,⟨(R Z2475 u64 64),Z7241,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3574⟩,⟨⟨(R u12 Z770 12),(R Z5102 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1758 106),(R Z5800 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2651,Z7404,Z2651,Z2651⟩,Z3780⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R (R Z4199 u22 22) u86 86),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5257 u22 22) u86 86) u100 100) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z7018,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R Z7588 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4592 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5407 u90 90) u127 127),Z1389,Z1389⟩,⟨Z2310,(R Z7156 u52 52),Z2310,Z2310⟩,⟨Z3375,(R Z7755 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z4995 u100 100),Z653,Z653⟩,⟨Z1637,Z5627,Z1637,Z1637⟩,⟨(R Z2502 u110 110),Z7268,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3617⟩,⟨⟨Z808,(R Z5140 u84 84),Z808,Z808⟩,⟨(R (R Z1816 u100 100) u107 107),Z5855,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7444 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R (R (R Z5195 u22 22) u86 86) u90 90),Z879,Z879⟩,⟨Z1902,Z6887,Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z7474,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4266 u90 90) u100 100),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1203 u22 22),(R (R Z5301 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2078 u100 100),(R Z7051 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3117,(R Z7646 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z493,(R (R Z4912 u84 84) u107 107),Z493,Z493⟩,⟨Z1484,Z5457,Z1484,Z1484⟩,⟨(R u62 Z2364 62),Z7193,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,(R Z7801 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5058 u22 22) u84 84) u86 86),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5685 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u52 52),Z7302,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4063,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u3 3),(R (R Z5216 u22 22) u86 86),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1948,Z6909,Z1948,Z1948⟩,⟨(R u57 Z2938 57),(R Z7512 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4347,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1282 u90 90),(R (R Z5339 u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2177 106),Z7082,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7713,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4931 u22 22) u86 86),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1560,(R Z5502 u127 127),Z1560,Z1560⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7217 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3519,(R Z7832 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨Z2632,(R Z7375 u52 52),Z2632,Z2632⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4136 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5240 u22 22) u86 86),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1976 u110 110),(R Z6961 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7548,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4491 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R Z5367 u90 90),Z1372,Z1372⟩,⟨(R u12 Z2249 12),(R Z7132 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3326,(R Z7741 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z631,Z4960,Z631,Z631⟩,⟨(R Z1603 u127 127),(R Z5565 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2480 u64 64),(R Z7248 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3591⟩,⟨⟨(R u12 Z777 12),(R Z5108 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1768,(R (R Z5810 u107 107) u127 127),Z1768,Z1768⟩,⟨Z2657,Z7412,Z2657,Z2657⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4207 u22 22) u86 86) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5262 u22 22) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z7031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z7592 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4599 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5424,Z1393,Z1393⟩,⟨Z2319,(R Z7165 u52 52),Z2319,Z2319⟩,⟨Z3382,(R Z7763 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z663,(R (R Z5001 u100 100) u127 127),Z663,Z663⟩,⟨Z1641,Z5633,Z1641,Z1641⟩,⟨Z2507,Z7274,Z2507,Z2507⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R (R Z5147 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z6151,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),(R Z7448 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3883,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z5200 u22 22) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u117 Z1914 117),(R Z6891 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2833 56),(R Z7481 u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4280 u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5312 u22 22) u86 86) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7062,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3121 u122 122),(R Z7688 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4916 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1495 u125 125),(R Z5463 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2404,Z7198,Z2404,Z2404⟩,⟨Z3469,(R Z7810 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z705,(R (R (R Z5062 u22 22) u84 84) u86 86),Z705,Z705⟩,⟨(R u1 Z1675 1),(R Z5691 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2596,Z7329,Z2596,Z2596⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4076 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z956,(R (R (R Z5223 u22 22) u86 86) u100 100),Z956,Z956⟩,⟨Z1954,Z6919,Z1954,Z1954⟩,⟨(R u57 Z2942 57),Z7518,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4387 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),(R Z5347 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7090,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3234 u64 64),Z7723,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4937 u90 90),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1574,(R Z5525 u100 100),Z1574,Z1574⟩,⟨(R (R Z2452 u107 107) u127 127),Z7223,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3546,(R Z7844 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R Z5088 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u42 42),(R Z5737 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2642,(R Z7390 u52 52),Z2642,Z2642⟩,Z3758⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4154 u84 84) u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5246 u22 22) u86 86) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),Z6978,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7561,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4523,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1377,(R (R Z5384 u90 90) u107 107),Z1377,Z1377⟩,⟨Z2259,Z7138,Z2259,Z2259⟩,⟨Z3337,(R Z7745 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z641,Z4973,Z641,Z641⟩,⟨Z1614,(R Z5587 u100 100),Z1614,Z1614⟩,⟨Z2488,(R Z7253 u28 28),Z2488,Z2488⟩,Z3596⟩,⟨⟨Z794,(R Z5120 u84 84),Z794,Z794⟩,⟨Z1779,Z5823,Z1779,Z1779⟩,⟨Z2661,(R Z7421 u52 52),Z2661,Z2661⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4219 u22 22) u86 86) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5277 u22 22) u86 86) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z7038,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7596 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4627,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5436,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2334,Z7173,Z2334,Z2334⟩,⟨Z3388,Z7769,Z3388,Z3388⟩⟩,⟨⟨(R Z676 u30 30),Z5007,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1646,(R Z5655 u100 100),Z1646,Z1646⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7283,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3644⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z6383,Z1829,Z1829⟩,⟨(R u117 Z2764 117),(R Z7452 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5206 u22 22) u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1926,Z6895,Z1926,Z1926⟩,⟨(R u117 Z2864 117),(R Z7486 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4316,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5320 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7072 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7692 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4922 u22 22) u86 86),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1499 u125 125),(R (R Z5480 u107 107) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,Z7202,Z2412,Z2412⟩,⟨Z3500,Z7819,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5067 u22 22) u84 84) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R (R Z5701 u100 100) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z7352,Z2605,Z2605⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4095,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u84 84),(R (R Z5228 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1962,Z6926,Z1962,Z1962⟩,⟨(R u57 Z2947 57),(R Z7524 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4419 u127 127),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1358,(R (R Z5356 u90 90) u100 100),Z1358,Z1358⟩,⟨Z2198,Z7100,Z2198,Z2198⟩,⟨(R u126 Z3306 126),(R Z7732 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z615,(R (R Z4943 u90 90) u107 107),Z615,Z615⟩,⟨Z1582,(R (R Z5531 u100 100) u127 127),Z1582,Z1582⟩,⟨Z2459,Z7234,Z2459,Z2459⟩,⟨Z3568,(R Z7851 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R Z5095 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1746 106),(R Z5790 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2646,Z7398,Z2646,Z2646⟩,Z3763⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R (R (R Z4191 u22 22) u86 86) u90 90),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z1129,(R (R (R Z5251 u22 22) u86 86) u100 100),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6998 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4531,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1384,(R Z5392 u90 90),Z1384,Z1384⟩,⟨(R u106 Z2280 106),Z7152,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3352,(R Z7750 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z649,Z4986,Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5593 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2498,Z7258,Z2498,Z2498⟩,Z3611⟩,⟨⟨Z804,(R (R Z5132 u84 84) u100 100),Z804,Z804⟩,⟨(R Z1791 u3 3),Z5841,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2665,(R Z7434 u28 28),Z2665,Z2665⟩,Z3829⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4227 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5284 u22 22) u86 86) u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2042 56),Z7042,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3103,Z7609,Z3103,Z3103⟩⟩,⟨⟨Z440,Z4687,Z440,Z440⟩,⟨Z1447,(R Z5446 u100 100),Z1447,Z1447⟩,⟨(R (R Z2344 u110 110) u125 125),Z7180,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3427,(R Z7780 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z683,Z5029,Z683,Z683⟩,⟨Z1652,(R (R Z5672 u100 100) u107 107),Z1652,Z1652⟩,⟨(R u121 Z2547 121),(R Z7288 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨(R u65 Z849 65),(R Z5173 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),Z6471,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7463,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R (R Z5192 u84 84) u127 127),Z859,Z859⟩,⟨(R Z1897 u53 53),Z6884,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z2789 62),Z7470,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,(R (R Z4248 u22 22) u86 86),Z291,Z291⟩,⟨Z1182,(R (R Z5293 u22 22) u86 86),Z1182,Z1182⟩,⟨Z2058,Z7048,Z2058,Z2058⟩,⟨Z3114,(R Z7625 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u106 Z473 106),(R Z4908 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1472 u30 30),(R (R Z5453 u100 100) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),Z7189,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,Z7798,Z3443,Z3443⟩⟩,⟨⟨Z692,(R Z5041 u127 127),Z692,Z692⟩,⟨Z1657,(R Z5680 u100 100),Z1657,Z1657⟩,⟨Z2570,(R Z7297 u28 28),Z2570,Z2570⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4055 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R (R Z5211 u22 22) u86 86),Z932,Z932⟩,⟨Z1937,Z6900,Z1937,Z1937⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7497,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5332 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2164 106),Z7078,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 Z3201 126),Z7707,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4928 u22 22) u86 86) u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1553,Z5488,Z1553,Z1553⟩,⟨Z2425,Z7211,Z2425,Z2425⟩,⟨Z3509,Z7827,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5074 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5725,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u122 122),(R Z7357 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4130 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z973 4),(R (R Z5236 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1972 u110 110),Z6942,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2961 121),Z7541,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4486 u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1368,(R (R Z5364 u90 90) u107 107),Z1368,Z1368⟩,⟨Z2242,Z7127,Z2242,Z2242⟩,⟨Z3321,(R Z7738 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z626,Z4955,Z626,Z626⟩,⟨Z1600,(R Z5552 u107 107),Z1600,Z1600⟩,⟨(R Z2477 u64 64),Z7243,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3575⟩,⟨⟨(R u12 Z771 12),(R (R Z5103 u84 84) u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1761 u100 100),(R (R Z5801 u107 107) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2652,Z7407,Z2652,Z2652⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4200 u22 22) u86 86),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1141 7),(R (R (R Z5259 u22 22) u86 86) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R Z7020 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z7589 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4594 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1390,(R Z5410 u90 90),Z1390,Z1390⟩,⟨Z2313,Z7158,Z2313,Z2313⟩,⟨Z3376,(R Z7759 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4996 u100 100),Z654,Z654⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨(R Z2503 u110 110),Z7269,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3618⟩,⟨⟨(R Z809 u76 76),(R Z5141 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1817 u107 107),(R Z5862 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7445 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R (R (R (R Z5196 u22 22) u86 86) u90 90) u100 100),Z884,Z884⟩,⟨(R u117 Z1903 117),Z6888,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2825,(R Z7477 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4267 u90 90) u100 100),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z5302 u22 22) u86 86) u127 127),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7055,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z3118 u122 122),(R Z7647 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4913 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1485,Z5458,Z1485,Z1485⟩,⟨(R u62 Z2368 62),Z7194,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3454,(R Z7806 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5059 u22 22) u84 84) u86 86),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5686 u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u52 52),(R Z7305 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u3 3),(R (R Z5217 u22 22) u86 86),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1949,Z6910,Z1949,Z1949⟩,⟨(R u57 Z2939 57),Z7514,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4374 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1296,(R (R Z5340 u90 90) u100 100),Z1296,Z1296⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7084,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3231,Z7714,Z3231,Z3231⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R Z4932 u22 22) u86 86),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1562,(R Z5509 u100 100),Z1562,Z1562⟩,⟨(R Z2449 u107 107),Z7219,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3522,(R Z7835 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5082 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1715,Z5732,Z1715,Z1715⟩,⟨(R Z2634 u52 52),Z7380,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4142 u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5241 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1977,(R Z6969 u52 52),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7550 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4494 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R (R Z5372 u90 90) u127 127),Z1373,Z1373⟩,⟨Z2250,(R Z7133 u28 28),Z2250,Z2250⟩,⟨Z3328,(R Z7742 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z4967 u100 100),Z632,Z632⟩,⟨(R Z1604 u127 127),Z5566,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2485,(R Z7249 u28 28),Z2485,Z2485⟩,Z3593⟩,⟨⟨Z782,(R Z5109 u84 84),Z782,Z782⟩,⟨Z1770,(R (R Z5816 u107 107) u127 127),Z1770,Z1770⟩,⟨Z2658,(R Z7413 u28 28),Z2658,Z2658⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4208 u22 22) u86 86) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5263 u22 22) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z7032 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z7593 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4614 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,Z5425,Z1427,Z1427⟩,⟨Z2320,Z7167,Z2320,Z2320⟩,⟨Z3384,(R (R Z7764 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨Z665,Z5004,Z665,Z665⟩,⟨Z1642,(R Z5637 u127 127),Z1642,Z1642⟩,⟨(R u57 Z2509 57),Z7275,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨(R u1 Z817 1),(R (R Z5158 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6247,Z1823,Z1823⟩,⟨(R u117 Z2755 117),(R Z7449 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z5201 u22 22) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1919,Z6892,Z1919,Z1919⟩,⟨(R u56 Z2834 56),Z7483,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4283 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5315 u90 90) u100 100),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2083,Z7068,Z2083,Z2083⟩,⟨(R Z3123 u122 122),(R Z7689 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4919 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1496 u125 125),(R Z5473 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2407,Z7199,Z2407,Z2407⟩,⟨Z3489,Z7812,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5064 u22 22) u84 84) u86 86) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1678 1),(R (R Z5692 u100 100) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2598,(R Z7333 u28 28),Z2598,Z2598⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R Z4087 u107 107),Z35,Z35⟩,⟨Z958,(R (R Z5224 u22 22) u86 86),Z958,Z958⟩,⟨Z1956,Z6920,Z1956,Z1956⟩,⟨(R u57 Z2944 57),(R Z7520 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4388 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5352 u90 90) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7091,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R Z3235 u64 64),Z7727,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4939 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1579,(R Z5526 u100 100),Z1579,Z1579⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7225 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3563,(R Z7846 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R Z5089 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1736 u42 42),Z5738,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2643,Z7391,Z2643,Z2643⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4156 u84 84) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1064 117),(R (R (R Z5247 u22 22) u86 86) u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),(R Z6980 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z7562 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4524,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,(R (R Z5385 u90 90) u107 107),Z1378,Z1378⟩,⟨(R u12 Z2260 12),(R Z7143 u52 52),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3339,(R (R Z7746 u28 28) u52 52),Z3339,Z3339⟩⟩,⟨⟨Z644,(R Z4979 u100 100),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5590 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z7254 u28 28),Z2489,Z2489⟩,Z3608⟩,⟨⟨Z798,(R Z5121 u84 84),Z798,Z798⟩,⟨(R Z1787 u3 3),Z5826,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2662,(R Z7424 u28 28),Z2662,Z2662⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4220 u22 22) u86 86) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5278 u22 22) u86 86) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z7039,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7603 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4647 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5438,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2336,Z7175,Z2336,Z2336⟩,⟨Z3390,Z7772,Z3390,Z3390⟩⟩,⟨⟨Z679,Z5010,Z679,Z679⟩,⟨Z1649,(R Z5656 u100 100),Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z7284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩,⟨⟨(R u65 Z843 65),(R Z5165 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),Z6387,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7457,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3927 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R (R Z5207 u22 22) u86 86) u90 90) u127 127),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1928,Z6896,Z1928,Z1928⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7488 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4322 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R Z5322 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7073,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u62 Z3181 62),(R Z7693 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4923 u22 22) u86 86),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1530 126),Z5481,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,Z7204,Z2413,Z2413⟩,⟨Z3501,(R Z7821 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5068 u22 22) u84 84) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z5707 u100 100) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u122 122),(R Z7353 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4122 u22 22) u84 84) u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u84 84),(R (R Z5229 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,Z6931,Z1963,Z1963⟩,⟨(R u57 Z2948 57),(R Z7526 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4422 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1361,(R (R Z5357 u90 90) u100 100),Z1361,Z1361⟩,⟨Z2200,Z7102,Z2200,Z2200⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7734 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z620,(R Z4944 u90 90),Z620,Z620⟩,⟨Z1584,Z5534,Z1584,Z1584⟩,⟨Z2463,Z7235,Z2463,Z2463⟩,⟨Z3569,(R Z7852 u52 52),Z3569,Z3569⟩⟩,⟨⟨Z754,(R Z5096 u84 84),Z754,Z754⟩,⟨(R u106 Z1755 106),(R Z5794 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,Z7399,Z2647,Z2647⟩,Z3775⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R (R (R Z4192 u22 22) u86 86) u90 90),(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R u7 Z1132 7),(R (R (R Z5252 u22 22) u86 86) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7581,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4536,Z387,Z387⟩,⟨Z1385,(R (R Z5396 u90 90) u127 127),Z1385,Z1385⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7153,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3353,(R Z7751 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z650,(R Z4990 u127 127),Z650,Z650⟩,⟨Z1633,(R Z5596 u100 100),Z1633,Z1633⟩,⟨Z2499,Z7261,Z2499,Z2499⟩,Z3613⟩,⟨⟨(R Z805 u76 76),(R (R Z5136 u84 84) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5842 u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2694,Z7437,Z2694,Z2694⟩,Z3830⟩⟩,⟨⟨⟨Z269,(R (R Z4228 u22 22) u86 86),Z269,Z269⟩,⟨(R u71 Z1171 71),(R (R Z5285 u22 22) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2044 56),(R Z7043 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3104,Z7613,Z3104,Z3104⟩⟩,⟨⟨(R u12 Z443 12),(R (R (R Z4904 u22 22) u84 84) u86 86),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1461,(R Z5447 u100 100),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z7181,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3428,Z7787,Z3428,Z3428⟩⟩,⟨⟨Z684,Z5034,Z684,Z684⟩,⟨Z1653,(R (R Z5673 u100 100) u107 107),Z1653,Z1653⟩,⟨(R u121 Z2548 121),Z7289,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3658⟩,⟨⟨(R u65 Z851 65),(R Z5176 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6551 u28 28),Z1871,Z1871⟩,⟨(R (R u117 Z2771 117) u125 125),Z7464,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z5193 u22 22) u86 86) u90 90),Z864,Z864⟩,⟨Z1899,Z6885,Z1899,Z1899⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7471,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4251 u22 22) u86 86) u127 127),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u56 Z1189 56),(R (R Z5296 u22 22) u86 86),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2071,Z7049,Z2071,Z2071⟩,⟨Z3115,Z7627,Z3115,Z3115⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4909 u84 84) u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1476,(R Z5455 u107 107),Z1476,Z1476⟩,⟨(R u62 Z2358 62),Z7191,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,Z7799,Z3446,Z3446⟩⟩,⟨⟨Z695,(R Z5046 u127 127),Z695,Z695⟩,⟨Z1658,(R Z5681 u100 100),Z1658,Z1658⟩,⟨(R Z2581 u52 52),Z7300,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4056 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u3 3),(R (R Z5214 u22 22) u86 86),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1939,Z6902,Z1939,Z1939⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7499 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4343,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R Z5333 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2166 106),Z7079,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3203 126),Z7708,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R (R Z4929 u22 22) u86 86),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1554,(R Z5493 u127 127),Z1554,Z1554⟩,⟨Z2429,(R Z7213 u52 52),Z2429,Z2429⟩,⟨Z3512,(R Z7828 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5075 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5726,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7358 u28 28),Z2613,Z2613⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4131 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5238 u22 22) u86 86) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1974 u110 110),Z6947,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),(R Z7544 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4488 u100 100),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1369,(R Z5365 u90 90),Z1369,Z1369⟩,⟨Z2247,(R Z7129 u28 28),Z2247,Z2247⟩,⟨Z3322,(R (R Z7739 u28 28) u52 52),Z3322,Z3322⟩⟩,⟨⟨Z628,Z4958,Z628,Z628⟩,⟨(R Z1601 u127 127),(R (R Z5558 u107 107) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2478 u64 64),Z7244,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3579⟩,⟨⟨Z773,(R Z5104 u84 84),Z773,Z773⟩,⟨Z1765,(R Z5805 u107 107),Z1765,Z1765⟩,⟨Z2655,Z7408,Z2655,Z2655⟩,Z3784⟩⟩,⟨⟨⟨Z194,(R (R Z4203 u22 22) u86 86),Z194,Z194⟩,⟨(R u7 Z1143 7),(R (R Z5260 u22 22) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z7025 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),(R Z7590 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4595 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R Z5419 u100 100),Z1391,Z1391⟩,⟨Z2316,Z7163,Z2316,Z2316⟩,⟨Z3378,(R Z7760 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z657,(R Z4997 u100 100),Z657,Z657⟩,⟨Z1639,(R Z5631 u127 127),Z1639,Z1639⟩,⟨(R Z2504 u110 110),(R Z7270 u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3619⟩,⟨⟨(R Z810 u76 76),(R Z5142 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1819,Z6079,Z1819,Z1819⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7446 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u22 22),(R (R (R Z5197 u22 22) u86 86) u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1905 117),Z6889,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2830 56),Z7479,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4268 u90 90) u100 100),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5305 u22 22) u86 86),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R Z2080 u120 120),(R Z7058 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3119 u122 122),(R Z7649 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4914 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1487,Z5459,Z1487,Z1487⟩,⟨Z2401,Z7195,Z2401,Z2401⟩,⟨Z3456,Z7808,Z3456,Z3456⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5060 u22 22) u84 84) u86 86),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),(R Z5687 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z7314,Z2589,Z2589⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z943 u3 3),(R (R (R Z5221 u22 22) u86 86) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1951,Z6912,Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z7515,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4375 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5344 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7085 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3232 u64 64),Z7715,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R Z4935 u22 22) u86 86),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1566,Z5514,Z1566,Z1566⟩,⟨(R (R Z2450 u107 107) u127 127),Z7220,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3524,(R Z7838 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5083 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1718,Z5733,Z1718,Z1718⟩,⟨(R Z2635 u52 52),(R Z7381 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4144 u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R (R Z5242 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1981 7),(R Z6972 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7557,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4518 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,(R (R Z5382 u90 90) u107 107),Z1375,Z1375⟩,⟨(R u12 Z2251 12),(R Z7134 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3333,(R Z7743 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z635,Z4968,Z635,Z635⟩,⟨(R Z1605 u127 127),(R Z5571 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2486,(R Z7250 u28 28),Z2486,Z2486⟩,Z3594⟩,⟨⟨Z787,(R Z5110 u84 84),Z787,Z787⟩,⟨Z1771,Z5817,Z1771,Z1771⟩,⟨Z2659,Z7416,Z2659,Z2659⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4211 u22 22) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5266 u22 22) u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z7036 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7594 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4619 u107 107) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5426,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2321,(R Z7168 u52 52),Z2321,Z2321⟩,⟨Z3385,(R Z7765 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z673 u30 30),Z5005,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1643,(R Z5646 u127 127),Z1643,Z1643⟩,⟨(R u57 Z2515 57),(R Z7276 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3641⟩,⟨⟨(R u1 Z823 1),(R (R Z5159 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),Z6271,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2758 117),(R Z7450 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5202 u22 22) u86 86) u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1924,Z6893,Z1924,Z1924⟩,⟨(R Z2851 u53 53),(R Z7484 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4284 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R Z5316 u90 90),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z7069,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4920 u84 84) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1497 u125 125),(R Z5474 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2408,(R Z7200 u52 52),Z2408,Z2408⟩,⟨Z3491,(R Z7813 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5065 u22 22) u84 84) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R Z5696 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z7337,Z2599,Z2599⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4088 u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z961,(R (R (R Z5226 u22 22) u86 86) u107 107),Z961,Z961⟩,⟨Z1957,(R Z6922 u28 28),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z7522 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4391,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1341,Z1341⟩,⟨Z2194,Z7094,Z2194,Z2194⟩,⟨(R u126 Z3302 126),Z7729,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,(R (R Z4940 u90 90) u100 100),Z599,Z599⟩,⟨Z1580,(R Z5527 u100 100),Z1580,Z1580⟩,⟨Z2454,Z7231,Z2454,Z2454⟩,⟨Z3564,(R Z7848 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5090 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1743 106),Z5741,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2644,(R Z7393 u52 52),Z2644,Z2644⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5249 u22 22) u86 86) u100 100) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),(R Z6996 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7564 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4527,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1379,Z1379⟩,⟨(R u12 Z2261 12),Z7145,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3341,(R Z7748 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z646,(R Z4982 u107 107),Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5591 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2490,(R (R Z7255 u28 28) u52 52),Z2490,Z2490⟩,Z3609⟩,⟨⟨Z799,(R (R Z5126 u84 84) u127 127),Z799,Z799⟩,⟨(R Z1788 u3 3),(R Z5827 u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2663,Z7427,Z2663,Z2663⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4223 u22 22) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5279 u22 22) u86 86) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z7040,Z2030,Z2030⟩,⟨(R (R Z3094 u28 28) u64 64),Z7605,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4648 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5442 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2339,Z7176,Z2339,Z2339⟩,⟨Z3424,Z7777,Z3424,Z3424⟩⟩,⟨⟨Z680,(R Z5022 u107 107),Z680,Z680⟩,⟨Z1650,(R Z5658 u100 100),Z1650,Z1650⟩,⟨(R u121 Z2542 121),(R Z7285 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩,⟨⟨(R u65 Z845 65),(R (R Z5171 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z6409 u28 28),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7459 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3939 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R Z5208 u22 22) u86 86),Z917,Z917⟩,⟨Z1930,Z6897,Z1930,Z1930⟩,⟨(R u56 Z2881 56),(R Z7491 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4324 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5326 u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7074,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u62 Z3182 62),(R (R Z7695 u28 28) u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4924 u22 22) u86 86),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1536 126),Z5482,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2417,(R Z7205 u28 28),Z2417,Z2417⟩,⟨Z3503,Z7823,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5071 u22 22) u84 84) u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5718 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),(R Z7354 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4123 u22 22) u84 84) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R Z5230 u22 22) u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1966,Z6934,Z1966,Z1966⟩,⟨(R u121 Z2955 121),(R Z7527 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4424 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R (R Z5358 u90 90) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,Z7112,Z2207,Z2207⟩,⟨Z3318,(R Z7735 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z621,(R Z4945 u90 90),Z621,Z621⟩,⟨Z1585,Z5535,Z1585,Z1585⟩,⟨Z2469,(R Z7238 u28 28),Z2469,Z2469⟩,Z3570⟩,⟨⟨Z758,(R Z5097 u84 84),Z758,Z758⟩,⟨(R u106 Z1756 106),(R (R Z5795 u107 107) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2648,Z7400,Z2648,Z2648⟩,Z3776⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R (R Z4195 u22 22) u86 86),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u7 Z1135 7),(R (R (R Z5253 u22 22) u86 86) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z7009,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z7584,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4548,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R (R Z5402 u90 90) u127 127),Z1386,Z1386⟩,⟨Z2295,Z7154,Z2295,Z2295⟩,⟨Z3372,(R (R Z7752 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z651,(R Z4991 u100 100),Z651,Z651⟩,⟨Z1634,(R (R Z5597 u100 100) u127 127),Z1634,Z1634⟩,⟨Z2500,Z7265,Z2500,Z2500⟩,Z3615⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1814 u100 100),(R Z5846 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7440,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3831⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4231 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1172 71),(R (R Z5290 u22 22) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2047 56),Z7044,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3105,Z7614,Z3105,Z3105⟩⟩,⟨⟨Z446,(R (R Z4905 u84 84) u90 90),Z446,Z446⟩,⟨(R Z1469 u30 30),(R Z5448 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7182,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3430,(R Z7792 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z686,Z5036,Z686,Z686⟩,⟨Z1654,(R (R Z5674 u100 100) u107 107),Z1654,Z1654⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7290 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3661⟩,⟨⟨(R u65 Z853 65),(R (R Z5177 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z6555 u28 28),Z1893,Z1893⟩,⟨Z2772,Z7465,Z2772,Z2772⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33521 ok33521)
