import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s29717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523944) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 1144040757645852712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 1103490773510832196) (lf 5302214727) (lf 5302214727)) (node (lf 25502253148) (lf 909818389160312864) (lf 25502253148) (lf 25502253148))) (node (node (lf 109960357789828) (lf 109961632350236) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 7231871349203642138632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 7305793449980110340134) (lf 3440925) (lf 3440925))) (node (node (lf 5570207763) (lf 136353669906516) (lf 5570207763) (lf 5570207763)) (node (lf 105565801250972) (lf 9372062992111659581512) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101296856) (lf 972854491231813644) (lf 15101296856) (lf 15101296856)) (node (lf 3457357) (lf 8781623067663315697738) (lf 3457357) (lf 3457357))) (node (node (lf 2214846487) (lf 9371900838335818137628) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1103489670241091596) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742765) (lf 891813891221798932) (lf 7315742765) (lf 7315742765)) (lf 3359103))) (node (node (node (lf 1204359) (lf 954868683179196480) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 864785693569187884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 6051162634893771505672) (lf 5839151123) (lf 5839151123)) (node (lf 140203773386943) (lf 828753601907441700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 95118293082253) (lf 15301640232) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 9371972910223507357750) (lf 11879686289) (lf 11879686289)) (node (lf 14967005387) (lf 101164197216264) (lf 14967005387) (lf 14967005387)) (node (lf 3457321) (lf 8191327239711350259754) (lf 3457321) (lf 3457321))) (node (node (lf 5704425477) (lf 139653278580836) (lf 5704425477) (lf 5704425477)) (node (lf 864796144030826654) (lf 9372062998708729348180) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13134568224772871192612) (lf 7453250294686092181516) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3318163)) (node (node (lf 53330676293661) (lf 1144000075715657756) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 1103489670912180246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 693636811356061718) (lf 1958125) (lf 1958125)) (lf 11543085067))) (node (node (node (lf 2483134469) (lf 116557561380948) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511147) (lf 9371900847131911159852) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530437) (lf 666607517010395144) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 882806693040783396) (lf 3383707) (lf 3383707))) (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (node (lf 105015777091763) (lf 105560230510656) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810645) (lf 999873890375827464) (lf 1810645) (lf 1810645)) (node (lf 3473717) (lf 104465953325118) (lf 3473717) (lf 3473717))) (node (node (lf 86871553228934) (lf 1144000075715117084) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115624304824) (lf 9371972933313251541088) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911075) (lf 8781623033578455236620) (lf 16040911075) (lf 16040911075)) (lf 3506535)) (node (node (lf 15235080355) (lf 1035927976698888232) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1103486373316771876) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859795) (lf 891813891356016662) (lf 1859795) (lf 1859795)) (lf 15301640203))) (node (node (node (lf 73735) (lf 1035951068658057312) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 7305604282303086018568) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 12885770304) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 954873079279550536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587295) (lf 7969660049559096819724) (lf 17114587295) (lf 17114587295)) (node (lf 3440961) (lf 1071975470918910040) (lf 3440961) (lf 3440961))) (node (node (lf 10478164982626875817996) (lf 864776896133988380) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161600707) (lf 134699301470216) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 7305649324896429572116) (lf 2040039) (lf 2040039)) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 1008922871206674472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263322349706) (lf 134702523826218) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114800375) (lf 828753601236353050) (lf 17114800375) (lf 17114800375)) (lf 1116978477548142603)))) (node (node (node (node (lf 155659) (lf 1008900883591462956) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 7379517379178834346028) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 134703462613062) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 104465953177632) (lf 1941725) (lf 1941725))) (node (node (lf 106507) (lf 125354795368476) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 8412670160794827784246) (lf 1450033) (lf 1450033)) (node (lf 123709622493385) (lf 7969741112153366380552) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244321) (lf 7969885243834116915238) (lf 3244321) (lf 3244321))) (node (node (lf 10403094675) (lf 15435874390) (lf 10403094675) (lf 10403094675)) (node (lf 4362592287) (lf 1117009263874195540) (lf 4362592287) (lf 4362592287)) (node (lf 7181492323) (lf 828752500785184780) (lf 7181492323) (lf 7181492323)) (lf 3260753)) (node (node (lf 4228112411) (lf 85769021210652) (lf 4228112411) (lf 4228112411)) (node (lf 1026930679425286276) (lf 1103472078591655956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941733) (lf 7305793440084505690132) (lf 1941733) (lf 1941733)) (lf 3473791))) (node (node (node (lf 1335435) (lf 1026926277217255488) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 900814489246040108) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 7969624018563054534664) (lf 1728707) (lf 1728707)) (node (lf 140203706269886) (lf 828755800930730020) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 774704907479523466) (lf 17046683688) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282388627) (lf 900825484362317888) (lf 12282388627) (lf 12282388627)) (node (lf 122060556353690) (lf 7305766411889671651336) (lf 122060556353690) (lf 122060556353690)) (node (lf 3375405) (lf 101166881570864) (lf 3375405) (lf 3375405))) (node (node (lf 85771907383428) (lf 16643981418) (lf 85771907383428) (lf 85771907383428)) (node (lf 9371810785588483047582) (lf 1144037459110920278) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676933) (lf 7305703363693911605260) (lf 15906676933) (lf 15906676933)) (lf 3490145)) (node (node (lf 10625756967207516209168) (lf 900814488306286632) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1035937878814244998) (lf 1103512760656707606) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15973843120) (lf 6493992586751244533782) (lf 15973843120) (lf 15973843120)) (lf 12885426187))) (node (node (node (lf 9463472261) (lf 1117009263874179083) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 94565114232876) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 5682272789415183171592) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260681) (lf 999900283352629284) (lf 3260681) (lf 3260681))) (node (node (lf 1302667) (lf 123157516910646) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 8486511185782886891584) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 5682263784414951669772) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 107764488208452) (lf 3408183) (lf 3408183))) (node (node (lf 1269787) (lf 774704903586414620) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1117015860944126048) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 7305604288900155785236) (lf 16040911047) (lf 16040911047)) (lf 3457387)) (node (node (lf 2751766563) (lf 105558888153128) (lf 2751766563) (lf 2751766563)) (node (lf 13490512069) (lf 1103500666968145956) (lf 13490512069) (lf 13490512069)) (node (lf 2040053) (lf 882787995705966614) (lf 2040053) (lf 2040053)) (lf 16643981319))) (node (node (node (lf 1122439) (lf 1117015862219309152) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 9372062976718496792620) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 891787497707929608) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 7453277330577507614758) (lf 3277077) (lf 3277077))) (node (node (lf 3288473609) (lf 13422477384) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 109958277021768) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 7305586270103599759372) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 7969903271426765963326) (lf 3211591) (lf 3211591))) (node (node (lf 103914386186381) (lf 9371810766343270563868) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 1103478674856214536) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 6494001592850987663380) (lf 1876169) (lf 1876169)) (lf 3473785)) (node (node (lf 1368103) (lf 123151745466408) (lf 1368103) (lf 1368103)) (node (lf 6241738821) (lf 1103492971191943216) (lf 6241738821) (lf 6241738821)) (node (lf 17114783927) (lf 7305676349792728727578) (lf 17114783927) (lf 17114783927)) (lf 105562176487464)))) (node (node (node (node (lf 548883) (lf 1026915279751708683) (lf 548883) (lf 548883)) (node (lf 1333091880732508196) (lf 819749697295401004) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714443) (lf 1103512764146368586) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 118759604551712) (lf 2089087) (lf 2089087))) (node (node (lf 1155211) (lf 139648446742556) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 1026920777310191670) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1117015867454554312) (lf 828759097586614280) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162407) (lf 7305703380186586021930) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 125359358771296) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 1008922871877861460) (lf 4228309039) (lf 4228309039)) (node (lf 15504007363) (lf 738667310071709708) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 6375858207) (lf 8486511165991677591580) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 134702523645972) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 891794095449096212) (lf 69826438324327) (lf 69826438324327)) (lf 9060024331))) (node (node (node (lf 1597603) (lf 1116998268757737483) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 9150485875051465343020) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 6051198663690790535176) (lf 51132995625029) (lf 51132995625029)) (node (lf 3227907) (lf 8191120070829955956772) (lf 3227907) (lf 3227907))) (node (node (lf 253963) (lf 116559775957036) (lf 253963) (lf 253963)) (node (lf 20669825044) (lf 9371846814931498893376) (lf 20669825044) (lf 20669825044)) (node (lf 1810525) (lf 882780299124572168) (lf 1810525) (lf 1810525)) (node (lf 3522861) (lf 7305793455477668479024) (lf 3522861) (lf 3522861))) (node (node (lf 954848892909928580) (lf 819740897712603164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 126450951569494) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 891813890684928012) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 2886000675) (lf 1026915279751708712) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 134703462531104) (lf 44535120453701) (lf 44535120453701)) (node (lf 203417570787410) (lf 828753600967917590) (lf 203417570787410) (lf 203417570787410)) (lf 14227767307))) (node (node (node (lf 10000375941) (lf 123154631229526) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 8486511174787770613804) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 6493929528659879837704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 7305793448880598712356) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 136351656640566) (lf 1433735) (lf 1433735)) (node (lf 100617327796375) (lf 1026926275271098432) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364418639) (lf 6272559594774731063308) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391803) (lf 108863999836230) (lf 3391803) (lf 3391803))) (node (node (lf 10537361555) (lf 7379517370382741323804) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 1144039658134257764) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 855765297221861396) (lf 15503777959) (lf 15503777959)) (lf 3285391)) (node (node (lf 55528357437477) (lf 1116998268757737512) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512009) (lf 134702523793446) (lf 13490512009) (lf 13490512009)) (node (lf 8121147495) (lf 765696601867157530) (lf 8121147495) (lf 8121147495)) (lf 85770966990876))) (node (node (node (lf 1122313) (lf 1117018059967332363) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 8486367065097252634678) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 6493992579054663139336) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 891813892429758502) (lf 3293463) (lf 3293463))) (node (node (lf 5436219409) (lf 13422641224) (lf 5436219409) (lf 5436219409)) (node (lf 4228210715) (lf 9150593976835685220424) (lf 4228210715) (lf 4228210715)) (node (lf 12986944728738600517712) (lf 7010456379322219577356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342663) (lf 7453376426261984362564) (lf 3342663) (lf 3342663))) (node (node (lf 846763051944411276) (lf 900805694495195164) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6778560579) (lf 1103490769484300296) (lf 6778560579) (lf 6778560579)) (node (lf 61030076604459) (lf 7453232284685629177876) (lf 61030076604459) (lf 61030076604459)) (lf 3219847)) (node (node (lf 30239724199971) (lf 139646433148968) (lf 30239724199971) (lf 30239724199971)) (node (lf 7315529741) (lf 134702926594110) (lf 7315529741) (lf 7315529741)) (node (lf 25233924214) (lf 101165405175834) (lf 25233924214) (lf 25233924214)) (lf 9060401192)))) (node (node (node (node (lf 1138821) (lf 864791193073483830) (lf 1138821) (lf 1138821)) (node (lf 7181017131) (lf 864785692227010604) (lf 7181017131) (lf 7181017131)) (node (lf 6510223433) (lf 1103503968992739416) (lf 6510223433) (lf 6510223433)) (node (lf 1720444884563509310) (lf 972886377069330464) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1155085) (lf 13422362664) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 8412724203990356328502) (lf 11879702701) (lf 11879702701)) (node (lf 136354476007624) (lf 7969786148149640167432) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309863) (lf 7969849217236121141290) (lf 3309863) (lf 3309863))) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 9371972926716181774420) (lf 140200686117047) (lf 140200686117047)) (node (lf 59930162274341) (lf 7305658327697637818380) (lf 59930162274341) (lf 59930162274341)) (lf 3408215)) (node (node (lf 12819095703) (lf 1026906484061798428) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 1103500665894404116) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718415) (lf 1071938082557263892) (lf 17114718415) (lf 17114718415)) (lf 10469212171))) (node (node (node (lf 1409359877) (lf 1008916276754251848) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 8412670155297269645356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995510293) (lf 7010429355525432049672) (lf 51132995510293) (lf 51132995510293)) (node (lf 3350935) (lf 7453277329477995986980) (lf 3350935) (lf 3350935))) (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 9371900858127027437632) (lf 65424633159703) (lf 65424633159703)) (node (lf 761941) (lf 7969885227341442498568) (lf 761941) (lf 761941)) (node (lf 3309873) (lf 8191327243009885143088) (lf 3309873) (lf 3309873))) (node (node (lf 10256777031044682629126) (lf 1008892084880736284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691421873) (lf 1144050653250650198) (lf 106115691421873) (lf 106115691421873)) (node (lf 65427854647335) (lf 7305793435686459179020) (lf 65427854647335) (lf 65427854647335)) (lf 3359079)) (node (node (lf 12013838499) (lf 1144008871808172072) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1103473179177041956) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 7453250300183650320406) (lf 2007219) (lf 2007219)) (lf 15033491552))) (node (node (node (lf 13221666949) (lf 136348770959446) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 8486529189186280128556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721031) (lf 675614716265152520) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7969885242734605287460) (lf 3211535) (lf 3211535))) (node (node (lf 1695919) (lf 12885606464) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 1116998268758081600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321375) (lf 7231790286609372577804) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 111063023091786) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236557) (lf 8486322014807327686684) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1103458883646619656) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 6125057704176870785044) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 125905692565667) (lf 109958276907048) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270217) (lf 1103492970520854566) (lf 14564270217) (lf 14564270217)) (node (lf 8523800663) (lf 84667764310042) (lf 8523800663) (lf 8523800663)) (lf 85767678558219))) (node (node (node (lf 79791760605864921497911300) (lf 10469310492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 7822320307239519846454) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 7453223270889304653832) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 999900283486847014) (lf 3244315) (lf 3244315))) (node (node (lf 96766755176584) (lf 123159530176596) (lf 96766755176584) (lf 96766755176584)) (node (lf 21072527386) (lf 9150620998433449492552) (lf 21072527386) (lf 21072527386)) (node (lf 123709958095064) (lf 101164465258508) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490121) (lf 972885277557784644) (lf 3490121) (lf 3490121))) (node (node (lf 8117414155484147122316) (lf 8412670146501176623132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6778691653) (lf 1103503963624030216) (lf 6778691653) (lf 6778691653)) (node (lf 13355929156955920744490) (lf 792714903646765076) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441021)) (node (node (lf 88859811120682653817520134) (lf 1035953265466703912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 16443179088) (lf 5436465227) (lf 5436465227)) (node (lf 16712130745) (lf 891802890870751264) (lf 16712130745) (lf 16712130745)) (lf 125351036780551))))) (node (node (node (node (node (lf 155653) (lf 136347495235595) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 136347495776296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 134703328395332) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 91264834125856) (lf 2007277) (lf 2007277))) (node (node (lf 109960827576454) (lf 116558702215196) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226791) (lf 9371846809433940754486) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 7305658325498614562824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 882796791798988838) (lf 3490077) (lf 3490077))) (node (node (lf 1812127763) (lf 139652204838996) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1008922871206690900) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 6125057699778824273932) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 999917870841004112) (lf 3490125) (lf 3490125))) (node (node (lf 4228128799) (lf 1008892084881113116) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 1103490769752735756) (lf 125908377182341) (lf 125908377182341)) (node (lf 893029) (lf 101165002522644) (lf 893029) (lf 893029)) (lf 3383707))) (node (node (node (lf 1335431) (lf 954868679756480523) (lf 1335431) (lf 1335431)) (node (lf 95669055742090) (lf 9150449846254446313516) (lf 95669055742090) (lf 95669055742090)) (node (lf 1745107) (lf 6272523563778688778248) (lf 1745107) (lf 1745107)) (node (lf 140204243271902) (lf 7305658340891777351716) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6346382602072256233604) (lf 15435874344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 9371981917422762115126) (lf 12953460881) (lf 12953460881)) (node (lf 14967005339) (lf 972878683709308936) (lf 14967005339) (lf 14967005339)) (node (lf 3195179) (lf 8781623050071129653290) (lf 3195179) (lf 3195179))) (node (node (lf 10182981046450943836164) (lf 15435907174) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1144019871287656622) (lf 1026943867054456918) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1603340847750348836) (lf 7969759128750899150860) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3342687)) (node (node (lf 10625612834976808796176) (lf 9372062967922403770396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 1103490770423824406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960177) (lf 891795194289324054) (lf 16040960177) (lf 16040960177)) (lf 12214919222))) (node (node (node (lf 2483200005) (lf 1008922871206674443) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1008900880974135340) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 7969660047360073564168) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 891813892295540772) (lf 3178761) (lf 3178761))) (node (node (lf 1302673) (lf 109963377180726) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 1116998268757917760) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810589) (lf 8191327221019652587528) (lf 1810589) (lf 1810589)) (node (lf 3506485) (lf 972881985465417790) (lf 3506485) (lf 3506485))) (node (node (lf 100065692762246) (lf 6715389547731715719196) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115624304816) (lf 1035951066711900256) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007367) (lf 675621313334919188) (lf 15504007367) (lf 15504007367)) (lf 3359083)) (node (node (lf 12013887651) (lf 1144014369366392872) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1103489671851704356) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859763) (lf 101165136740374) (lf 1859763) (lf 1859763)) (lf 15436144742))) (node (node (node (lf 188423) (lf 123154362876000) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 9371981911925203976236) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907527) (lf 693629114774667272) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178773) (lf 7969759143044550311974) (lf 3178773) (lf 3178773))) (node (node (lf 3288473613) (lf 136352327729216) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 9150539933640156676168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144037465621381278) (lf 8191020978444014092300) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522881) (lf 7305793463174249873470) (lf 3522881) (lf 3522881))) (node (node (lf 10478164980977407000588) (lf 8265006121918684200988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235342531) (lf 1103472077786349576) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 7453223277486374420500) (lf 1892553) (lf 1892553)) (lf 3408249)) (node (node (lf 125355399856260) (lf 1026937269984591912) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436432453) (lf 1103512761998884906) (lf 5436432453) (lf 5436432453)) (node (lf 16712130791) (lf 6494019610548032061466) (lf 16712130791) (lf 16712130791)) (lf 94560953106443)))) (node (node (node (node (lf 286731) (lf 1008900880973791243) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 819749695953223724) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 1103500669249847366) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 107764488110112) (lf 1941693) (lf 1941693))) (node (node (lf 221195) (lf 126454307012636) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 8486457137089800208438) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930389) (lf 6494019600652427411464) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 972868784883367974) (lf 3277089) (lf 3277089))) (node (node (lf 12013707411) (lf 868438) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 1144030862041071700) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 7010501415318493364236) (lf 15504023779) (lf 15504023779)) (lf 3293521)) (node (node (lf 6375596059) (lf 1116978477548617756) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 1103473178103300116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941677) (lf 882786896194338836) (lf 1941677) (lf 1941677)) (lf 3506559))) (node (node (node (lf 1597579) (lf 1035933476472012864) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 8265042159511796252716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 5534689829625983565832) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 7453250307880231714852) (lf 3162371) (lf 3162371))) (node (node (lf 774704907278172292) (lf 100067101294636) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100067571941522) (lf 8265042170506912530496) (lf 100067571941522) (lf 100067571941522)) (node (lf 122060556288154) (lf 855758701360300040) (lf 122060556288154) (lf 122060556288154)) (node (lf 3440941) (lf 972878686393663536) (lf 3440941) (lf 3440941))) (node (node (lf 954848892909928580) (lf 17046683754) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019320927797406) (lf 1035953265466703958) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15906676901) (lf 7453277316283856453644) (lf 15906676901) (lf 15906676901)) (lf 3514795)) (node (node (lf 1335331) (lf 954857684640038952) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 134702523695130) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974947) (lf 828752501456273430) (lf 974947) (lf 974947)) (lf 13422878792))) (node (node (node (lf 10000343173) (lf 1117009265149542484) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 1116987273641639980) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 675614713043927048) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 1071957877390688292) (lf 3293449) (lf 3293449))) (node (node (lf 1433739) (lf 125356540198966) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 1008911876761583680) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 666609712812425228) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 972885284000301124) (lf 3424567) (lf 3424567))) (node (node (lf 10404098780955983101962) (lf 8264916049926136627228) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4765294659) (lf 1144037459111002208) (lf 4765294659) (lf 4765294659)) (node (lf 16040911015) (lf 693635711844433940) (lf 16040911015) (lf 16040911015)) (lf 3539307)) (node (node (lf 3020202019) (lf 1008911876090232872) (lf 3020202019) (lf 3020202019)) (node (lf 110514274869385) (lf 1103503965503078436) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 891795194960723990) (lf 2007269) (lf 2007269)) (lf 16644104312))) (node (node (node (lf 1237127) (lf 1144037459110920203) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 7379562420672666271798) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 74772159660040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 7969786164642314584102) (lf 3162391) (lf 3162391))) (node (node (lf 5435957257) (lf 123158724870216) (lf 5435957257) (lf 5435957257)) (node (lf 16644513974) (lf 1117002666804428872) (lf 16644513974) (lf 16644513974)) (node (lf 53332689952801) (lf 675616915288408076) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 972881979022901310) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230797) (lf 7822320292945868685340) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899512387) (lf 134702523547656) (lf 4899512387) (lf 4899512387)) (node (lf 2040009) (lf 828753600833699860) (lf 2040009) (lf 2040009)) (lf 3506553)) (node (node (lf 30239724216359) (lf 125351037157416) (lf 30239724216359) (lf 30239724216359)) (node (lf 5033730061) (lf 134701986218032) (lf 5033730061) (lf 5033730061)) (node (lf 16577781943) (lf 7453250302382673575962) (lf 16577781943) (lf 16577781943)) (lf 105557411561483)))) (node (node (node (node (lf 548899) (lf 94565113888779) (lf 548899) (lf 548899)) (node (lf 1333091880732508168) (lf 9371765739143089799212) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966972615) (lf 134704670638160) (lf 14966972615) (lf 14966972615)) (node (lf 69826438225983) (lf 972881979022753824) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269899) (lf 11543085096) (lf 1269899) (lf 1269899)) (node (lf 11215841098488869093392) (lf 1035927976699150390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123159866671304) (lf 7305703361494888349704) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211559) (lf 7453277332776530870314) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 9150593983432754987092) (lf 8523341879) (lf 8523341879)) (node (lf 15504007331) (lf 7969732107153134878732) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 10671579287) (lf 1008892085552283676) (lf 10671579287) (lf 10671579287)) (node (lf 47833655337027) (lf 1103486372243030036) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503516619794991923246) (lf 7969885233938512265236) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060401163))) (node (node (node (lf 7158066364012550996100) (lf 1116998270033264704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 9371846803936382615596) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995624981) (lf 6124985639985762959368) (lf 51132995624981) (lf 51132995624981)) (node (lf 3252619) (lf 828759099465662500) (lf 3252619) (lf 3252619))) (node (node (lf 385035) (lf 11543429164) (lf 385035) (lf 385035)) (node (lf 20669825044) (lf 8265096213702441074752) (lf 20669825044) (lf 20669825044)) (node (lf 6510321749) (lf 7969876220142187741192) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 891809488611885104) (lf 3178801) (lf 3178801))) (node (node (lf 116558702747780) (lf 900805692213231644) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028256) (lf 1117019159478976598) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365639) (lf 909828289194442764) (lf 61029808365639) (lf 61029808365639)) (lf 3457381)) (node (node (lf 6644097059) (lf 1035922479140667432) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 16442327072) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 7305658333195195957270) (lf 2023669) (lf 2023669)) (lf 14228217940))) (node (node (node (lf 11074117765) (lf 125351037157387) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 1008900881645305900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 828744803935240200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 882795692287361060) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 139650191573046) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 9371972915721065496640) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357382309134366) (lf 6493920523659648335884) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440955) (lf 972886383511928902) (lf 3440955) (lf 3440955))) (node (node (lf 711654513434574986) (lf 7822239228152575868956) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 1144040757645885542) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526599) (lf 891794094777696276) (lf 131407143526599) (lf 131407143526599)) (lf 3309935)) (node (node (lf 6778331173) (lf 954873077803057192) (lf 6778331173) (lf 6778331173)) (node (lf 14564270277) (lf 1103486373450989606) (lf 14564270277) (lf 14564270277)) (node (lf 8121147479) (lf 101165404782618) (lf 8121147479) (lf 8121147479)) (lf 864776894657298443))) (node (node (node (lf 40134926016521) (lf 136347495776267) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600047) (lf 864791191127326774) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 828752500516749320) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231))) (node (node (lf 9731940489) (lf 136352864600136) (lf 9731940489) (lf 9731940489)) (node (lf 21072691242) (lf 9371954905720602493000) (lf 21072691242) (lf 21072691242)) (node (lf 12986944728738600517664) (lf 7305604284502109274124) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408201) (lf 891820483728162884) (lf 3408201) (lf 3408201))) (node (node (lf 990878240020267148) (lf 9150485866255372320796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704851525) (lf 1103492968507588616) (lf 5704851525) (lf 5704851525)) (node (lf 58830516477995) (lf 747678907372978196) (lf 58830516477995) (lf 58830516477995)) (lf 3375485)) (node (node (lf 56628540203047) (lf 1026943867054456872) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285802479628) (lf 134703329247300) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 206716307161176) (lf 891797393983979546) (lf 206716307161176) (lf 206716307161176)) (lf 5771689995)))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 1204357) (lf 1204357)) (node (lf 7181033515) (lf 8265006130714777223212) (lf 7181033515) (lf 7181033515)) (node (lf 12396644407632502259728) (lf 1103512765488545886) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884026638398) (lf 118753162035232) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3020136461) (lf 14227767336) (lf 3020136461) (lf 3020136461)) (node (lf 12953460911) (lf 8486511180285328752694) (lf 12953460911) (lf 12953460911)) (node (lf 1117015867454554312) (lf 855785093397463048) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326247) (lf 891806190077001770) (lf 3326247) (lf 3326247))) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 9150621005030519259220) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603340847750594628) (lf 7453232280287582666764) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3490135)) (node (node (lf 14966579351) (lf 9371972895929856196636) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1103472078725873686) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114718383) (lf 8781623037976501747732) (lf 17114718383) (lf 17114718383)) (lf 10470121500))) (node (node (node (lf 2483101701) (lf 109960491778120) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 8486457131592242069548) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200349672429731908) (lf 7231790284410349322248) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3449251) (lf 792723699739787300) (lf 3449251) (lf 3449251))) (node (node (lf 647215) (lf 11543593004) (lf 647215) (lf 647215)) (node (lf 1396180759832092710) (lf 1008911876090413120) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6241820701) (lf 8191246156226359771144) (lf 6241820701) (lf 6241820701)) (node (lf 3375413) (lf 8781623053369664536624) (lf 3375413) (lf 3375413))) (node (node (lf 10256777044239291965446) (lf 1026906483658653724) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691389105) (lf 8486529217773582450784) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 891789697402585100) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408231)) (node (node (lf 15235063971) (lf 900819985864507432) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1103475378200330276) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 7305703369191469744150) (lf 2023651) (lf 2023651)) (lf 15033171979))) (node (node (node (lf 13221798021) (lf 139647037456470) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 1026915280154820652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775720983) (lf 7969669054559328321544) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7969903257133114802212) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574581133446) (lf 123158187999296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925158) (lf 1144019866924957760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862863) (lf 7305577262904345001996) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 999910180299456586) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 9150404801462079504412) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1103463281693196296) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 6493992585651732906004) (lf 1892581) (lf 1892581)) (lf 3391859)) (node (node (lf 125905692565637) (lf 1117002666804314152) (lf 125905692565637) (lf 125905692565637)) (node (lf 972888033719779464) (lf 134701315129382) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523800631) (lf 972862187813208090) (lf 8523800631) (lf 8523800631)) (lf 1008892084880637959))) (node (node (node (lf 9740205152083120300038) (lf 94568469331996) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040468655) (lf 900819986804178998) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 738665111048454152) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 1071957877524906022) (lf 3277083) (lf 3277083))) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 9371981927318366765128) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 855760899175350284) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195211) (lf 972886377069412422) (lf 3195211) (lf 3195211))) (node (node (lf 990895282651824268) (lf 8486457122796149047324) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 117111478853827) (lf 1103463281961631756) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941613) (lf 7969786154746709934100) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 88859811120685952419553286) (lf 125351439925288) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 134704671424600) (lf 5436465223) (lf 5436465223)) (node (lf 16711884985) (lf 909817289648668704) (lf 16711884985) (lf 16711884985)) (lf 125351036780555))))) (node (node (node (node (node (lf 286725) (lf 139646432772107) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 139646433312808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 1103500669115629636) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 909820588183601184) (lf 2007261) (lf 2007261))) (node (node (lf 109960827576452) (lf 10469687324) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 954863182332723254) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438565960) (lf 7453232278088559411208) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178785) (lf 7969876236634862157862) (lf 3178785) (lf 3178785))) (node (node (lf 5570224147) (lf 15033172054) (lf 5570224147) (lf 5570224147)) (node (lf 4362592311) (lf 1035944469373567060) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 6272631652368769122316) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 1071975465952673872) (lf 3178833) (lf 3178833))) (node (node (lf 6375612447) (lf 1026906483659030556) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276696404162) (lf 134699570298892) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693613) (lf 972878684514615316) (lf 7315693613) (lf 7315693613)) (lf 3408255))) (node (node (node (lf 1597575) (lf 105562176667712) (lf 1597575) (lf 1597575)) (node (lf 94569476931722) (lf 9371810775139363586092) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 6493884492663606050824) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271870) (lf 7453232293481722200100) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 702640716170477700) (lf 868392) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 864788446912544912) (lf 1116992771199942710) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966939803) (lf 999900281473581064) (lf 14966939803) (lf 14966939803)) (node (lf 3309867) (lf 855785096081817648) (lf 3309867) (lf 3309867))) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287656606) (lf 123152416637014) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369789637) (lf 828759097855049740) (lf 15369789637) (lf 15369789637)) (lf 3408225)) (node (node (lf 10625756950164884652048) (lf 819749693805658152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927851487757353094) (lf 134700241387542) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958065) (lf 82468741054486) (lf 1958065) (lf 1958065)) (lf 12214951990))) (node (node (node (lf 4630683653) (lf 1008922874092453972) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 1026915279752052780) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 8191020976244990836744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 101166076264484) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 116560447045686) (lf 1433745) (lf 1433745)) (node (lf 101717107957911) (lf 1144019866924793920) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 8781623031379431981064) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 891820490707484740) (lf 3522869) (lf 3522869))) (node (node (lf 100066162565254) (lf 7379472334386467536924) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115624272048) (lf 9150621011627589025888) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007335) (lf 828747003763834900) (lf 15504007335) (lf 15504007335)) (lf 3391851)) (node (node (lf 15235113123) (lf 900825483422728232) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039095364) (lf 1103490771363348516) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1728691) (lf 972878684648833046) (lf 1728691) (lf 1728691)) (lf 15435874315))) (node (node (node (lf 319495) (lf 1117015861950873696) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1116987273641803820) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 7969687068957837836296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 828759099599880230) (lf 3195157) (lf 3195157))) (node (node (lf 5435957261) (lf 139650862661696) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 9371900862525073948744) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 891817185193279550) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 8486367050803601473564) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1103473177297993736) (lf 14161633475) (lf 14161633475)) (node (lf 16711999689) (lf 738671708118220820) (lf 16711999689) (lf 16711999689)) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 1117009263874179112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315529803) (lf 1103489672657010736) (lf 7315529803) (lf 7315529803)) (node (lf 16712130743) (lf 828755800259641370) (lf 16712130743) (lf 16712130743)) (lf 94567328481320)))) (node (node (node (node (lf 548875) (lf 1026915279751708679) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 8264961094718503436332) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 1103512763877933126) (lf 13893198023) (lf 13893198023)) (node (lf 1810621) (lf 108863999754272) (lf 1810621) (lf 1810621))) (node (node (lf 352267) (lf 10469851164) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 9371900852629469298742) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762026697) (lf 7453250292487068925960) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326241) (lf 8781623047872106397734) (lf 3326241) (lf 3326241))) (node (node (lf 14161191059) (lf 16643981398) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211759) (lf 8412724220483030745172) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 7305649320498383061004) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 4228112407) (lf 1144000075715493916) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 1103475377126588436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676909) (lf 7969876226739257507860) (lf 15906676909) (lf 15906676909)) (lf 3539327))) (node (node (node (lf 1335443) (lf 105562176831552) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8486403088396713525292) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 5682263782215928414216) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 765702101975515172) (lf 3187075) (lf 3187075))) (node (node (lf 139275) (lf 105564659515436) (lf 139275) (lf 139275)) (node (lf 2523172) (lf 900825485704495168) (lf 2523172) (lf 2523172)) (node (lf 120960373571738) (lf 7969849198544423469064) (lf 120960373571738) (lf 120960373571738)) (node (lf 3457325) (lf 7305766433879904206896) (lf 3457325) (lf 3457325))) (node (node (lf 116558702747794) (lf 139654620758136) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581121) (lf 1117018059967332438) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 7969786150348663422988) (lf 15369543845) (lf 15369543845)) (lf 3375461)) (node (node (lf 2617548835) (lf 94563771711528) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 134701180551200) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974931) (lf 738672807629848598) (lf 974931) (lf 974931)) (lf 13422362635))) (node (node (node (lf 11074084997) (lf 1144030862041055243) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1144008871808516140) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 6051207670890045292552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 7305766427282834440228) (lf 3326217) (lf 3326217))) (node (node (lf 1695883) (lf 126456051843126) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 9150593972437638709312) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701911) (lf 6051198665889813790732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522871) (lf 999906881764573252) (lf 3522871) (lf 3522871))) (node (node (lf 87421711769747) (lf 8412490002516081475612) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 9372063005305799114848) (lf 5033730115) (lf 5033730115)) (node (lf 16577781959) (lf 7969687075554907602964) (lf 16577781959) (lf 16577781959)) (lf 3162479)) (node (node (lf 6778298403) (lf 1026926274868150312) (lf 6778298403) (lf 6778298403)) (node (lf 14564270279) (lf 1103475378334548006) (lf 14564270279) (lf 14564270279)) (node (lf 2007253) (lf 7969885235038023893014) (lf 2007253) (lf 2007253)) (lf 17046757502))) (node (node (node (lf 1368199) (lf 125351439925259) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 864791189785149494) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 972852292208558088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 125357748158536) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 1144024264971305032) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 6272586616372495335436) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260743) (lf 8191327250706466537534) (lf 3260743) (lf 3260743))) (node (node (lf 103914386137229) (lf 900805693153017884) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692867) (lf 1103486371437723656) (lf 46734143692867) (lf 46734143692867)) (node (lf 136354878750920) (lf 7231871355800711905300) (lf 136354878750920) (lf 136354878750920)) (lf 3539321)) (node (node (lf 56628003282983) (lf 7114244136) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436383245) (lf 1103500667773452336) (lf 5436383245) (lf 5436383245)) (node (lf 2039929) (lf 765696604417376282) (lf 2039929) (lf 2039929)) (lf 109955994943499)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641295883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 7379562415175108132908) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714439) (lf 134705073340496) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640414) (lf 891820483057057824) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1400971) (lf 12214255656) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681310224) (lf 1116992771199778870) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354476007636) (lf 7453277314084833198088) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227943) (lf 7969786166841337839658) (lf 3227943) (lf 3227943))) (node (node (lf 12013756563) (lf 15033253984) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372719) (lf 8486529211176512684116) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 8781388846397831544844) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539285)) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 1103489670777962516) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503584176538181550126) (lf 972858889278717972) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 123154362793995))) (node (node (node (lf 1089541) (lf 1144019867529101376) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 954857684774584364) (lf 59926672416805) (lf 59926672416805)) (node (lf 51133264076821) (lf 6493920521460625080328) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260675) (lf 7010555471708161441828) (lf 3260675) (lf 3260675))) (node (node (lf 647179) (lf 123156845821996) (lf 647179) (lf 647179)) (node (lf 1499191) (lf 954868681233039424) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 7453376393276635529224) (lf 794717) (lf 794717)) (node (lf 3211569) (lf 7969885249331675054128) (lf 3211569) (lf 3211569))) (node (node (lf 47830836371475) (lf 954848888546983964) (lf 47830836371475) (lf 47830836371475)) (node (lf 175926222913568) (lf 1144040757645852758) (lf 175926222913568) (lf 175926222913568)) (node (lf 56631493189671) (lf 101164465651724) (lf 56631493189671) (lf 56631493189671)) (lf 3506533)) (node (node (lf 11208532131) (lf 94565113888808) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 134704670638112) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 747680006884605974) (lf 2007267) (lf 2007267)) (lf 1106006))) (node (node (node (lf 13221601413) (lf 136348502523990) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 9150593961442522431532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 7231799291609604079624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 7969876235535350530084) (lf 3260685) (lf 3260685))) (node (node (lf 1433759) (lf 109964048269376) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 9150620994035402981440) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321423) (lf 828743704692031500) (lf 15101321423) (lf 15101321423)) (node (lf 3473723) (lf 999907981276201030) (lf 3473723) (lf 3473723))) (node (node (lf 1286173) (lf 8264961085922410414108) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 9372063008604333998182) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941383) (lf 81369229426708) (lf 135805726941383) (lf 135805726941383)) (lf 3342703)) (node (node (lf 6778363941) (lf 1008916274136809512) (lf 6778363941) (lf 6778363941)) (node (lf 119310502109321) (lf 1103489671985922086) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147447) (lf 855768595756744730) (lf 8121147447) (lf 8121147447)) (lf 954848888546885639))) (node (node (node (lf 9740061023700435124228) (lf 136348770959466) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 9150449851752004452406) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 7231862342004387381256) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 101166210482214) (lf 3162395) (lf 3162395))) (node (node (lf 11879456909) (lf 139651399532616) (lf 11879456909) (lf 11879456909)) (node (lf 21072691226) (lf 1026930673317609544) (lf 21072691226) (lf 21072691226)) (node (lf 12986944728738332016672) (lf 693631313797922828) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424585) (lf 7969885260326791331908) (lf 3424585) (lf 3424585))) (node (node (lf 990895282651873428) (lf 954848888681562140) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6778593349) (lf 134699301863432) (lf 6778593349) (lf 6778593349)) (node (lf 13355938164705535475786) (lf 7969741118750436147220) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391869)) (node (node (lf 88858040197222780681601030) (lf 1117015860944044072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285399777292) (lf 134703463465030) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 25233924184) (lf 765702099425329184) (lf 25233924184) (lf 25233924184)) (lf 123154362794024)))) (node (node (node (node (lf 1335429) (lf 900825487650652224) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 8412580083304722071596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 999917870841004064) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 80999653353768227677749252) (lf 704552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 9150593966940080570422) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967087307) (lf 882806691161735176) (lf 14967087307) (lf 14967087307)) (node (lf 3408169) (lf 909820588586516522) (lf 3408169) (lf 3408169))) (node (node (lf 5704425491) (lf 15301689444) (lf 5704425491) (lf 5704425491)) (node (lf 140200551833775) (lf 1117009263874359380) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603340847750594596) (lf 747674509326467084) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3277145)) (node (node (lf 14966841503) (lf 1035913683316555804) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1103473178237517846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773452495) (lf 6272586621870053474326) (lf 140203773452495) (lf 140203773452495)) (lf 1105960))) (node (node (node (lf 4630585349) (lf 1117002666804314123) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 954857686116761644) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544200349672429731860) (lf 7305577260705321746440) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3514795) (lf 7969786163542802956324) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723245044590002182) (lf 136350985551916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1396180759832092694) (lf 1026926274868330560) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 761885) (lf 909801896888844296) (lf 761885) (lf 761885)) (node (lf 3391797) (lf 882809992917844030) (lf 3391797) (lf 3391797))) (node (node (lf 84023517546408279781031942) (lf 85769020833820) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557171377) (lf 1026943867457142880) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012121219110) (lf 7969885229540465754124) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424615)) (node (node (lf 11476983971) (lf 1008906378532012072) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1103478676735262756) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023635) (lf 792716003158392854) (lf 2023635) (lf 2023635)) (lf 15033524320))) (node (node (node (lf 7231862348606289805445) (lf 1026943869403299936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 9371972904725949218860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 6272586614173472079880) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 972867685371740196) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 9372062987713613070400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862815) (lf 7453151215494289850380) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375425) (lf 118759604551760) (lf 3375425) (lf 3375425))) (node (node (lf 18143888187405) (lf 7379562406379015110684) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1103464381204840456) (lf 15235326147) (lf 15235326147)) (node (lf 16711999717) (lf 828752501322055700) (lf 16711999717) (lf 16711999717)) (lf 3506547)) (node (node (lf 94569074278532) (lf 1144024264971190312) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1103503965637296166) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 6272631660065350516762) (lf 7986798679) (lf 7986798679)) (lf 1008892087498440732))) (node (node (node (lf 79174032212100) (lf 100066027552796) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 8265042165009354391606) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 7969732104954111623176) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326235) (lf 7453340380972290916390) (lf 3326235) (lf 3326235))) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 1117002666804592712) (lf 12953559197) (lf 12953559197)) (node (lf 15101313244) (lf 891789696731185164) (lf 15101313244) (lf 15101313244)) (node (lf 3342667) (lf 999907975236288582) (lf 3342667) (lf 3342667))) (node (node (lf 1302559) (lf 954848890023739420) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 1103472078054785036) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742821) (lf 855785094202769428) (lf 7315742821) (lf 7315742821)) (lf 3506557)) (node (node (lf 88859811120685952352403462) (lf 1144039658134208552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 134706147819630) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521802424) (lf 101166210138144) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126453166161960))))) (node (node (node (node (node (lf 548869) (lf 864785690750451723) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 1144050653250650152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 1103512763743715396) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 891809487940616224) (lf 2007229) (lf 2007229))) (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 8265096208204882935862) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987498056) (lf 747672310303211528) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211553) (lf 891803991053746214) (lf 3211553) (lf 3211553))) (node (node (lf 10134659219) (lf 15301640278) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 116555346788436) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 6493992581253686394892) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 2080595991) (lf 1035913683047989276) (lf 2080595991) (lf 2080595991)) (node (lf 954873085387358340) (lf 134700106776596) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 892973) (lf 855765298430066708) (lf 892973) (lf 892973)) (lf 3441023))) (node (node (node (lf 1204363) (lf 1008911876090232843) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 7822320301741961707564) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 828739306377019400) (lf 14295916691) (lf 14295916691)) (node (lf 140204243140798) (lf 7969741127546529169444) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 774698310208405636) (lf 16643981352) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388643) (lf 9372062982216054931510) (lf 12282388643) (lf 12282388643)) (node (lf 122060556353738) (lf 1071957875511640072) (lf 122060556353738) (lf 122060556353738)) (node (lf 3326251) (lf 891813893100847152) (lf 3326251) (lf 3326251))) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287591070) (lf 1117015860944044118) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789605) (lf 7010555458514021908492) (lf 15369789605) (lf 15369789605)) (lf 3440993)) (node (node (lf 10625756967207516225552) (lf 864785690750451752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486430125394151096454) (lf 1103500666028621846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941681) (lf 6125057705276382412822) (lf 1941681) (lf 1941681)) (lf 12886007872))) (node (node (node (lf 4630814725) (lf 116555346771979) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 1035922479141011500) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237829) (lf 8781316786604770230280) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 972878685588357156) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 12214517814) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 8412724209487914467392) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 909834889216999492) (lf 3359031) (lf 3359031))) (node (node (lf 819742003734659206) (lf 7822194192156302082076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115490054320) (lf 9371981940512506298464) (lf 106115490054320) (lf 106115490054320)) (node (lf 16577847527) (lf 7010456383720266088468) (lf 16577847527) (lf 16577847527)) (lf 3441003)) (node (node (lf 1351717) (lf 954868679756480552) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 134701180911652) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108019663920054450) (lf 7305793441184017317910) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 868363))) (node (node (node (lf 581639) (lf 1117015860944044043) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1144008871808679980) (lf 7449485359) (lf 7449485359)) (node (lf 65426780905495) (lf 101164196823048) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227925) (lf 7305703377987562766374) (lf 3227925) (lf 3227925))) (node (node (lf 2214731785) (lf 116561655005256) (lf 2214731785) (lf 2214731785)) (node (lf 12886417590) (lf 1008916274136924232) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018385) (lf 828744804203675660) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 7969885257028256448574) (lf 3162439) (lf 3162439))) (node (node (lf 103914386186389) (lf 864776897476165660) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235375299) (lf 1103475376321282056) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 7969732111551181389844) (lf 2040037) (lf 2040037)) (lf 3449251)) (node (node (lf 125355869642884) (lf 1144030862041055272) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436432397) (lf 1103490772168654896) (lf 5436432397) (lf 5436432397)) (node (lf 17114783975) (lf 7231889373497756303386) (lf 17114783975) (lf 17114783975)) (lf 100059182333963)))) (node (node (node (node (lf 286739) (lf 1026915282100977708) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 8412535047308448284716) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 1103500669518282826) (lf 14966972619) (lf 14966972619)) (node (lf 134156258083004) (lf 12348686368) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 614411) (lf 136349911810076) (lf 614411) (lf 614411)) (node (lf 26941055115281) (lf 1008906378532274230) (lf 26941055115281) (lf 26941055115281)) (node (lf 136904298930377) (lf 7969759126551875895304) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195173) (lf 828759099868315690) (lf 3195173) (lf 3195173))) (node (node (lf 10403111059) (lf 17046683734) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 8486511196778003169364) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 7453223273088327909388) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404100) (lf 1103478675661520916) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1957999) (lf 8191237155624174780436) (lf 1957999) (lf 1957999)) (lf 1105931))) (node (node (node (lf 1597587) (lf 1116998269764829248) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 900814490588217388) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 666607513789169672) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195139) (lf 7969759141945038684196) (lf 3195139) (lf 3195139))) (node (node (lf 647185) (lf 109962706092076) (lf 647185) (lf 647185)) (node (lf 2523156) (lf 9150485886046581620800) (lf 2523156) (lf 2523156)) (node (lf 122059885199514) (lf 7305793433487435923464) (lf 122059885199514) (lf 122059885199514)) (node (lf 3506477) (lf 7969849220534656024624) (lf 3506477) (lf 3506477))) (node (node (lf 116558232961156) (lf 774704900767809564) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356162593) (lf 1144039658134208598) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 882806691430170636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391845)) (node (node (lf 2885984291) (lf 1008900880973791272) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 16443179040) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 6494001593950499291158) (lf 811091) (lf 811091)) (lf 14228185172))) (node (node (node (lf 13221568645) (lf 123154362794070) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 8412724198492798189612) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 6124994647185017716744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 7453340379872779288612) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 12214681654) (lf 1302663) (lf 1302663)) (node (lf 105015642841239) (lf 9371954901322555981888) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001951) (lf 6124985642184786214924) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359035) (lf 1071964475802632260) (lf 3359035) (lf 3359035))) (node (node (lf 10671595675) (lf 774704904928591900) (lf 10671595675) (lf 10671595675)) (node (lf 5570601027) (lf 9371981942711529554020) (lf 5570601027) (lf 5570601027)) (node (lf 16577781927) (lf 101165002129428) (lf 16577781927) (lf 16577781927)) (lf 3244399)) (node (node (lf 3020234789) (lf 1035933474257109032) (lf 3020234789) (lf 3020234789)) (node (lf 119310502125705) (lf 1103478676869480486) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523817079) (lf 972859988790345750) (lf 8523817079) (lf 8523817079)) (lf 17046790270))) (node (node (node (lf 1630343) (lf 1117018060974129252) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 8412580088802280210486) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 6272631650169745866760) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079))) (node (node (lf 5436088337) (lf 126457259802696) (lf 5436088337) (lf 5436088337)) (node (lf 16644571321) (lf 1008916274808094792) (lf 16644571321) (lf 16644571321)) (node (lf 53332287299617) (lf 828747003226963980) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 8781623061066245931070) (lf 3293511) (lf 3293511))) (node (node (lf 121506572181645) (lf 8265042150715703230492) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704818755) (lf 1103489669972656136) (lf 5704818755) (lf 5704818755)) (node (lf 59930564976683) (lf 7305658332095684329492) (lf 59930564976683) (lf 59930564976683)) (lf 3187075)) (node (node (lf 56628540153895) (lf 136347495612456) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241787917) (lf 1103503966308384816) (lf 6241787917) (lf 6241787917)) (node (lf 206716307161176) (lf 8781415875692177211418) (lf 206716307161176) (lf 206716307161176)) (lf 116553870016523)))) (node (node (node (node (lf 1106053) (lf 1144008871808172043) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 134706147213392) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640382) (lf 108857020432416) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1663115) (lf 12885426216) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 1144014369366655030) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354006204616) (lf 792708306576998408) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260711) (lf 972878685991010346) (lf 3260711) (lf 3260711))) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372703) (lf 9150611997831264501844) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 14966579355) (lf 9371954881531346681884) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 134700107169812) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114718439) (lf 999880487445594132) (lf 17114718439) (lf 17114718439)) (lf 10470088732))) (node (node (node (lf 872488965) (lf 109960223178824) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 8265096202707324796972) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972254741) (lf 828743704423596040) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 385055) (lf 125355869110316) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 9150539929242110165056) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 891787498379329544) (lf 6510321693) (lf 6510321693)) (node (lf 3244337) (lf 972874282441506864) (lf 3244337) (lf 3244337))) (node (node (lf 10256632915856606773254) (lf 85767678656540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691421881) (lf 136347495776342) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 7305766414088694906892) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 134705073340448) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007251) (lf 7305676347593705472022) (lf 2007251) (lf 2007251)) (lf 1138774))) (node (node (node (lf 11074183301) (lf 136347495612427) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 9371954890327439704108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 7305586267904576503816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 891802891542118436) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (node (lf 135801968320663) (lf 9371981922920320254016) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603743) (lf 7010429357724455305228) (lf 17114603743) (lf 17114603743)) (node (lf 3506491) (lf 1071965575314260038) (lf 3506491) (lf 3506491))) (node (node (lf 18143888236565) (lf 8412535038512355262492) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1144050653250650218) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 972858889278324756) (lf 131407143297191) (lf 131407143297191)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 1026930672914726952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495625) (lf 1103490771497566246) (lf 13490495625) (lf 13490495625)) (node (lf 8523800679) (lf 891797393312579610) (lf 8523800679) (lf 8523800679)) (lf 954848888546885643))) (node (node (node (lf 9740205138888510980100) (lf 1144050654123114616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 9371810780636921724982) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 7305649318299359805448) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 972878685722574886) (lf 3195163) (lf 3195163))) (node (node (lf 11879456905) (lf 14227783764) (lf 11879456905) (lf 11879456905)) (node (lf 172627486654490) (lf 9150611991234194735176) (lf 172627486654490) (lf 172627486654490)) (node (lf 12986944727638820388896) (lf 7969687071156861091852) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457353) (lf 8781541999571487998020) (lf 3457353) (lf 3457353))) (node (node (lf 990895282651873420) (lf 8265096193911231774748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042054213) (lf 1103500665089097736) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355938164705535475754) (lf 7453250299084138692628) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 1144037459110920232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 134703731900490) (lf 1695823) (lf 1695823)) (node (lf 16712130777) (lf 101166075904032) (lf 16712130777) (lf 16712130777)) (lf 123151745089547)))) (node (node (node (node (lf 1597573) (lf 900825483422728203) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 8486367059599694495788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 5534653800828964536328) (lf 5839167571) (lf 5839167571)) (node (lf 140204310257855) (lf 1071975465952673824) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86321394720901) (lf 15033172008) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953460909) (lf 8486529194683838267446) (lf 12953460909) (lf 12953460909)) (node (lf 14967087259) (lf 891813890416492552) (lf 14967087259) (lf 14967087259)) (node (lf 3424553) (lf 8191264189316566958122) (lf 3424553) (lf 3424553))) (node (node (lf 5704491029) (lf 136354743648356) (lf 5704491029) (lf 5704491029)) (node (lf 140200551833759) (lf 1144030862041235540) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603336999258325028) (lf 828755799320117260) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277151)) (node (node (lf 53330676293663) (lf 1116978477548781596) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 134702523662358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712428351662) (lf 7305604289999667413014) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 327691))) (node (node (node (lf 1409392645) (lf 116557292945492) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429617172) (lf 7453151213295266594824) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3547567) (lf 855785095276511268) (lf 3547567) (lf 3547567))) (node (node (lf 1187979) (lf 139649520484396) (lf 1187979) (lf 1187979)) (node (lf 1396180759362191382) (lf 1035933474257289280) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1843421) (lf 972852292208951304) (lf 1843421) (lf 1843421)) (node (lf 3424565) (lf 891817192172601406) (lf 3424565) (lf 3424565))) (node (node (lf 819742003734659206) (lf 1116978477548240924) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 869299194305118384) (lf 9150612004428334268512) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400238163494748198) (lf 972854491232206860) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457383)) (node (node (lf 12013854883) (lf 1026920777309929512) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 134702523777060) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 882806692101259286) (lf 2023603) (lf 2023603)) (lf 15301927012))) (node (node (node (lf 1105927) (lf 1026943867054456843) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1035922479409578028) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 828747002958528520) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 8781623046772594769956) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 126456722931776) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 8265096218100487585864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587343) (lf 666609716033650700) (lf 17114587343) (lf 17114587343)) (node (lf 3408193) (lf 999917876880851032) (lf 3408193) (lf 3408193))) (node (node (lf 51129505521677) (lf 7822284264148849655836) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 1103466580228128776) (lf 13624729795) (lf 13624729795)) (node (lf 15504023753) (lf 7231862348601457147924) (lf 15504023753) (lf 15504023753)) (lf 3252619)) (node (node (lf 125355869642914) (lf 116554004594728) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328513094792527882) (lf 1103512761730449446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798647) (lf 6272640667264605274138) (lf 7986798647) (lf 7986798647)) (lf 85769020735495))) (node (node (node (lf 900799099506311300) (lf 105563585773596) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 8486403093894271664182) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 828753600028393480) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375389) (lf 7969849215037097885734) (lf 3375389) (lf 3375389))) (node (node (lf 1812111379) (lf 14227947604) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 1144024264971468872) (lf 12684992669) (lf 12684992669)) (node (lf 15101313240) (lf 76971182915596) (lf 15101313240) (lf 15101313240)) (node (lf 3375437) (lf 8191327255104513048646) (lf 3375437) (lf 3375437))) (node (node (lf 2214846491) (lf 9150539909450900865052) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 134702523580428) (lf 125908377182403) (lf 125908377182403)) (node (lf 893035) (lf 882806691967041556) (lf 893035) (lf 893035)) (lf 3539325)) (node (node (lf 127005875298467) (lf 126450951569448) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 1103512763341062206) (lf 7449747535) (lf 7449747535)) (node (lf 893021) (lf 891803990382395424) (lf 893021) (lf 893021)) (lf 9329000488))))))
set_option maxRecDepth 524288 in
private def p29717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80a78fc08d1fd9118e231845f1e3d41a637386428c6f0184047863720a141060309040a0cf0d448244fc79f8e02f27cfc2691f3d419625e8f1e8df71dc437d5063812a09d406d465780c202f432b876f0c8601e40029042a0c30a8406d505f80b60e22827c061209d3f3605e8fcd02714176036827701b5416e197895ca0b30adc34c5057856a0caa32fc0bd0cbe415639087530b2941061069040a0a30fe4030835120a1414e030905187720e7a820d0411f3d196e05e865b0c8e01e2827c00700ed198633080bca09b112c24d504b80c204e2824c57107bd3c962758f248c67018431950478cae02f2822c55b03bd410e7d181f6a0833cfc14a475b8eee1d6c2d8503f89ca106a81ec061041600ec03a503b853e0d0a81cc6470d6d3e667cc807aa06f039c10682630d313f5619782949f5f13ac20d469980c23f54390869903ea003c0028fae9fab018432586711fa93f1e7e381faa06b08a41524fb7802a02f47db862e8d4b1c843524fb9812a3ee2819c1072061408e0db9022828701ac0a1503180d6066c0a0502f836e0962378c6db0de140b61e98496a0573fe4814cf7f0559409e0298245036e077232cc65901793c9605e841b1e4a195a803c095200d0cd63708334a04b03d41525023812a08fc11250219fde068a7e0c1b51f81407e2f682ea827f01ac0cc813ea03b018406f809d00ee406e3238652a033040c09b4f9580da3e5280bc2110d421da280ac30b0661404e3c286d18eee1b42808c06101ce06040d18137201f19b4344470f8e1e1b7a806c2af0d8a1b943b68ff8a01703d412482a49faf024407a82491fad1b863b286e0a0130c2c7f55007837a09f411350058ec63fe2801c8ff023e2232800c27704013ffe2f88ffd8c021d8c3bb87748d431d5c3504ffb80d6041c0a14f9584ee3e527fcc5cf0be11d963b387649fef197c05e470f8eee1b4417a46dd8eee1c3a367c6dd0d9d3fd62ec84cd0c311e063c187811f0518e607986388d47087405e8fb70d453fce0268f429fe306c429b81fc8d2b1d7c34a4fef8d12191e3af8646828b01ac0a24fdf80ca08347ef4fed80c602f47e6813c9fd70ab47b482f49fd31e0c3674fe781ae0caa7f2c2ad1fc73dfc2f84fe18122029a35ac6a30d6a0a4a7efc03900e919463b886509f373e6c1494f1f8b62180478f87589faf014c0514fcb8ee21a8a7e3cfcb0d291a460328fd68c73024402480a28c6f1bc405e86390cc118b634886990c5a18dc32186ef1f8d1bae32d80bc8c6702f432b865b0c5a18cc32186eb1f8f3f1c03c4fdd869602f41cf865b1fb71d7c3754fd98d321c843774fd7836207da7eac075000604da7e9c09d0522194435ac7710d693f46025807c9f9f3f3405e4fc99f9202f2336c75f0cd93f363368fcb8ebe196a7e4c65d1e7204da35cc6370d713f1e003839e8cd71dbc3354fc580c600ec0738fc380ea3e6605e8f990c853f06141806d058e080233dc7510cf527ee0ea89fa9f7f074c59140a5812202927d5cfab0d213ef60c381369f771dbc34846778ee219da7dcc1b7044d1b9e3b786e69f6f1dc432c4fb58d0a06927d9c0c305493ec6079807c8d2f041c09f466f8cde1d4434b4faf826e01d47d6c66b1f571dbc3214fa98d0e19963b8866483cf02540f34fa78c6e1a627d2c7850e8b1ddc3a24fa38d3202f431b865e83cf09fc11141df83be00740f34fa187aa02027cfc1b103e93e761488f9b817a1acc7ccc76f0cad3e5e06180c506553e560da8200810301a40404f93899613f27c8c5cf0c2e3c4e78985ee9f1f01bc1ab83a89f1b007c7c5c03103b93e2630b86418f0219043b9c7730c013c5623d8a4c864b173c78a4323864a03541914f8781ae0c9a366c5970c4918fe31f86cc9f0b0bd436786410ec217c27b4cf690d9d07060df81c10b8d18f621e87130be618f43b54f65896a3d927c1c5cf0c313d767ae86ce9f030abc7bfc7630d7b1ddc35e4f7d8ec617ca31dc63b0eca17ba7bdc7650c761b841984f798bba0e6c2344f77833a0c9c7bac0d909c53dce2f285c905ca17f27b8c1bb00651b7632086dc9edf176c30c46c78f061b1a7b6c1a106651afe35f83330c761b827b5c7811ed31e0c35d4f67855e3cce3008f330d7d3d9620c84f09ec707bc15d47118ece1c427b0c5e10c493d7e19d85a90c1217ec2804f5d8f061d8238bc7830e2d145628a85c68d031a047adc7670d7d3d66151829b01b53d5e2d0860e8a2b00b401785149eab0bf4307421f84fe087a7a9c27d04413d462788f4f8eca1d9c3934f4d88e63d2e20f843a9e93006c01783869e8f01641c74f4580d203dc03e4f4380d20f640404f41825200b40f14f3f8d221dbc3594f3d85f6183a1d2c06f07493cee3768f398ea219ba79bc3a70a87150c2a685c6819b033406980329e6b18043988f338ece1de20ddc1b90376171a798c06f081a0e92797c41701b53cb6034807c9e5717242f085fc9e5301a407b807e9e4f01a41eb807e9e4b1dbc3824f238c020cc43ba87770dbd3c8617f860e9e3f1e0c3b94f1d8502088a78dc5f10a3a3c663b1872f8eee1cba78bc6010d5a1d5c3bd4f158be2185c789c7611e231e0c3c04f0f890617d2786c5d50be53c2e212842700652aee18282f2955711dc20c8f0695532aa423c847b15552aa6554848315753c265618acd08ee2aba783c39b0789) (ReplayFast.packedGroup 6 0xd7c1d351458e621d1a8a1c5890c1d45062e4838f85fe162c3074385870a007c1c7513f80b60e3a89ec7130ef144ee260842308a144e62be910aa26f1b74397851b0b5e10ea89ac42308a944ce18582f6a2630e0422b45798eba1d242bc512f8e861aa2896c11b223e1b4c7ad82aea2571d942f8463d88ea18f2894c6d1223d1c9636e84cd0e4a13c2893c5cf0be54496287850d0065058625b8160a247108c253506185324182890c6d9223f022c04682f8a23b166c06d511b8dc20cca88cc11f02c5445e358823aa22b11d488651139fd219fa888c7731fd20be2887c29f0b51442e047808d221544367fe85f282c3022c04481a102c1442e2838578a21301943778fdb1f4e1bac00581f6a20f023c202872aa20b006c0ee510386ae0f1c1d2510180aa029287fc05703c541a61cf906900f143f60ae809ca1f7172c0f150f9898e05ea87bc03d076a0e7c87ad06900ed43ce0c9810f02a542ce04e90b3034943c607b8f27809e3c9a877c32f03064082876c18d056e04da875c52d07120e341e984c108a143a60a98117094d439e02683d900fd439602a8fe08aab168c30745538aa615542e350e38496183a870c4c90c1d437e2f4862286c70d8c1b085c69f573eac0fb5019856e406433781f4a1bb0d6c1c350db825e13240bb50d98b32188a86bc1ad207a3eac0fa50d5a10608e2869c3fd0e553cce79982b0a1a301ac0cc80daa19f0cf430750cd878601dc865c64d0e1a106a864c5a70c1d431e0288fe0a18b066413c833b05920c82861c27b054943062828520a17f09b437550bd802e029285dc19d064142e602880a4a16f0bfc2c5825a9e5f067479750b586960e72859c6510d0d42c620983ac9e5f0a1c79750af88260eaa856cfef034942ae1ab90a988260e92853c03700e9429630086d905e5428e7b482f2a14313bc0d2509f87920e92128c5490759093e128824f0c1d4276310859ea1370d5c1d2509980620e2284bc3c300f542562e4860ea01f13a422d81a5201e04e2849c46502793ed63958fb4a12310dc091508f8cd20052846c6210645422e1ab83aca113008c0ee50878c420caa83ec531075941ce3108326a0cf0ad4173505386960e7a825c0490149095e371860084a7095c3058252a093188414383288e3714b41c545b18e3616c2823c19902891956081817f0ca61954336868b026e068c15a832d0641410e1ab838a86bb1804371833286b70d741ad85c6a083062c395503780ea3eb47de501d8c1e014c1288fe09fe30aec36386ba8d6b098411581af0d6a08727ecc04b1e593f1e3bc872909e1038e131820901c601041198fc69fab041c0a04fd38eb23d6c15642e1875e41fa16cc2d90b7e0b827e8cfd9073d3f1e0448fd29f8b01948214faf80ca3f1a79bc06f1e6d18de20086369e83098c820462d80ce18b2784c1811f892aa61fe8fae8f0709947ea477f811e41223bec08f20cd1dee0338ff08eef022480e477580ae3d023b8caa91e111dbe0c0907c8cbb01a432e476780de41ca3afc18120951d5e0c090368eab0fec829475380ae077203cc06100f101d6030807480ef018403b407b80c201ea0fac06503e90876046821c8297022c0a5439f80ce0e7a04ec08901390e76033839c8747019c1d143a180ce0e820fcc06503f107f603281fc83ef01940fb41fb80ca07ea09ec063027904e603181388277018c09d413780c604da1efc08f07bd1d460358fd08e7b1d9c39e46f58ece1bd2365c7670d951a7e3b3869e8e631d9c398474d8eee1dd2318c75f0c61199e3af86668e571dbc823462b8ede18aa372c76f0e991b8e37286e28db31b9436c46c58dca1b12358c6e50d611ca639587288e371cac38d47138e561c4a381c72b0e051be639586f88d071cac34147498eae1d2239fc7570e7d1c063ab87008def1d5c37b47338eae1cca31ac7830c691d0e3c187428e731e0c39c46db8db61d52391c6db0e451c3636d870c8e431c843a9471f8ea21c7a38ec7510e391a2e3a8868a8c5f1dc4317468f8ee21a3a300c77f0c011de63be86008eeb1dd4300475d8ef618023acc7790c0116c63ae85b08c6b1d642d840158c6a0052318c631002918be31780148c5718ac00a502181ce0184810508584fe089a7cfc0651f3d3ef608180631f79400603690009ea702547a9421f812a087a055c09101550806036820087c3025c1f0420580da0812101c06d0405081e0368206844f02541134221812a0882111c0950445089604a822488a3173422843a780de0e9a0a3c06b028d020e03480828147024405140a9812202a20a0c06b028114be2e5852e88af173422b44538b9a114a227c5cd089d11562e6845480ff01a403f45fd8b9217f20a9c09302a50ea603783a8875701bc1d54f3186be3cc2794c04d1e51408681080748d2f01ac34b50838d821ab63ab86ac9fbf03a47ef417385f609520b8c1730c1a05c2148c26501da0cbc148508184120a4a80cc18900ca0adc80c40a7812208a405343ad80de0eb283fc5fb09311bf636d86fc8ceb1dbc33a507d81fa04da83dc1d31e3541e60da828520d701b4835507780620e3278ec0951e3941d6034804d00fd19762b1807e817b197405e4fb1809201a47d84f45809a3d12839c3d100fd41c607b807d8046007403e4085809e0212334c7510cd141be1148292a0db0cbc0d1506b8a96)) (q (ReplayFast.packedGroup 6 0x1b40118ef91002490e29690fe90032004920ce5d04163a2a91fd1f3246610640378efaa09318843e64f518d7a0aca6cbc41900de364420c83b50776362c7a88d9723ea35926cbc06d1ae601ac6a191f30416365c6bc8791100217d42d2876b1b321ca420482711e1213d26cbc06d1ae6082c01d8d9700d6350c8f99049065a20042fa876b0e5213d42788181096e4082824c06d1ae6098c07481ad041601ac6a180cf1aaa06043ab903d20b20ad43218d871f7641240fb85371b313d460368d7323e614b46b2820b100217d425a8f50a47b3b4491dc3b51d911c6e01280170e3542f629691f49baf030485e4cf399e6375c0ad8cfc99e705740ab8cf2a4733e043e551438b96450a91bc5cf0c2948d6105879c8497092c1525233890611dc42a5231a3e612427c1c30b1f05485e069802507c146060c39180903701b40348c8900d6316c2f4861d0bce187c90b881b195948be0e982ac9f033e042fa522d804a005c2948388a4430ebc90ac49923e747cc90a83af244217ec037806d1ce21e742b391f523f148ae9128c9ea0d3004c0029068a4530bec14f8346a44f01bc91383b9077e3622913c06f00d230f41d88c3aa44b0ee41df8ec490370adc40d522383c6487e2c6860ea3e747cc90ac56b0f5547ce90a91f300de01b400b802324460ee4744921f0f39488e1d7806f00d232e4910c5610f85487e2b3820b03c639626d3c45d1b4d43de1a590f6a43b074c4144e6780de01b40348c831c47388c1078e66a43701bc0368069076e0f0c6414837906e20e4239884e906f11c423e8836993308241058c98a4331f440d08e18a42f01bc0348cc50a6e32e2909d03905254806067806f00d6373c77d82b70a6e3bac8248f04a3e7480490a8069197e1e7400b80232426082c8f98e5ca427159c90952158ad64842909c79d00da005c01181e30f7e074c71352118f721eac23b87b4827b07f4337813ca41f008400b812ea41b0c3c7b7920b86624826371878ca40317ec900520789920e1a902c23f0549203e0e781d3101d480e261860ea40315ac2b0806f1da21f0e3e187ab07361ed28ffc06d00d231fc732820f1c4147f6106820b1c6547ee106879ca3f301bc0348c9f23ef082c72151f5802e008c0f151f38ace078a8cac607232947c61ec8082a3df3cb400e8200a09f192437683b9209e0e728f6c2631f8918b631681f6a3d7064c0a051e986960ecc1ce51e7835a479613881f6a3c7132422751cf8092473a7d0c04f1f41478600f8025005600c47858452a3bf10541d351dd8aa2461284ec0c7018a42728edc5e90c494766031818f1fed475e1b385c6a3ab09a40fe51d382ca04ca8e7c0f300fd0a3e0338537011e15c40d8828f03ee473c34d428f851e474610e86a7239f1b6c2c9428f851e38d671a8592a39b0e0c02b852ea397446c2fa51c982ce04ca3a1c7430d75471e444811f11f547163cb811f0f5d470e03682030052036a8e0c7630e5e146a8d9c583236546fe0258080a37b464c15751bb8d8a0ac28dcc5070a3510f62d6843ca36f131c27e51b58bd20c6431351b386ea146a7d2c5751f4a18528d8c60b0c1205dc863d0c702e907462c281d1051a08f28d7c05501553eae7d58078a35b0f8c73746cd8bce1b328d5c2331a3d46a604b8093098612aa8d3c373227946962b58492a22b174c88a4d4f8b0a18043628d4ea3471c4c21d51a1897244326a7c1d5055935166a78d4502b233528cfc2af0d8a1db42f9519d8122006404a802903c6096a8cdc489089d466628e91938e661b0286dc2fb0122025414f91928f670bf404880930f6505e608d81789c6b1c847fb4d2786260c92685c587221933c6117822b1a4d1f3e35e82ac8f7b342c1168e348f6f141c28e47b3898e05da3cdc79b05fa436a3cdc79b0f4b025c04984c123311e6e3cd87b70f491e6e3cd811f0f651ede3d984b90f36009c00c81290196032404b80930f7a12ac3db84d706561f3c1898cf08f7b12fc3dbc7bd055e1b0c389914f0f6d10f621e8715855e1b1438a50db8122009c00c809321b605c28ccc4230959465e00c802903b915062a085c6a32b43ec12d51938b1609626eac75d0e66146a67dc0190052078a678c091012633ec6784d518baa465267dd1931aa2056c67d4cf199e237528cac2bd0be618fe31f876c99eb05740ab8cf4a27b44f421d4d478c1a0d1a678cd4702ba33c28c9c15702b2335a680c15b1a01464613e81bd0405463e7d68136a31b09dc8c2518b93c60dd44e951898b5616bc23450a58b02086485241c5838607142e35187811a09847fb5185836a080a8c1c065035a18aa8c0c1031f9945fe04784030e5545f613781910dd545ee27484ef198145e607480eb1c7545de07a82431fc145d60ca8152a2e73b2c1df8edca2e310541d547818f021d828b7cf190be114862838520a2db0f9c1f18cd8a1eb43d41ce516b85ce17f28b4c057025d459e13c8320a12309e4152501b845a3f7c80d809c808b0114848516581fa040c6644fcd80c63f328b1c05b22c314b40f1515f8bd6171a8aec261035e08ac10e515b81b2031c101801d00fd45660c9810f028d451e20691469f9f06047e7813aa2af065413f8320a2ab09348a9c0f51fc14546282851ca29f107c238843ca29b131430741338212054a096c133003604b28a5c423089d4526245913aa28f) (ReplayFast.packedGroup 6 0x213e41b81b3020a034c1d7806f1d8a0b840378ec50bf636242658497089213f241fc7690be920de1dc83b50366034c03587b508ca3722230c1b300de48f20d9c3af004a005c1c48461075e06ca400c0d10182433c87182a488c301bc230880102091fc610c8aba8f27009400b8447070d0ae62e985f2820b1e4c069806f0046218c42787f1020a216c41b8efb1c320efc27582b91de920de1d7806f00d620dc1e083c31de6372c226845b107d1fc642783af00d21fc441b83bb076e11641d9883f089a32c23f8c06d00d6008c61583b507723be47458dcf2486119472e820b0fe1213e0108017098e1314095479381a6132c61e88630f26213c42a84f91855215626583af09f24842427c06f00d2132c0358cb71972315c273845b09f2213a3c9c06f00d61e4c42d88550786372c759845b20992156037885b099601ac0118efb1d6a37341df83fd041a098c77a924310aa13e470c84eb0f2a3c223c9c06d00d60eec1dc8e8b1b9e3adc203805f031e11943c9920f81d20834131872b1f9a190c0018074a09b08343f84d93899613ea61ed04d10c701bc4318c3d1b260f0c6c84c3d87760ee46ca486380de01a44318c3ca09b034c26580690046413490784f9247e48640828c2b08b20edc42784e918d54866036806b24320eec1dc8dcf248211943f85219867a0344060806f10b6215410582a50fe21fa43fa82ff08ee4862907c06f241e48cc1dd924987723b72919ced324370f0c768504d875e01bc8648d8f209a45ec1dc83b507763be28bdcc091b0f0efc6004c2b80d601a46368cbf18b613ac232884e820b132c037806b00d231a465c917b18ae116c42740d3875e0414615923324360ee41da83bb01a6361c77c40d381a630ac2804337866e0c82923c1b11f8949162c281d50566148e8c98522a43704140698c2b246601bc011885b24360f041e18ef3248648d691a8e56a43701bc1d78efb077e486c77a469184d21a4291fc2470ea5435e10590d6a4730a241068e66a46730ac0698105075e01bc0349233197232dc1de921b195d48ce03483af246632fc1d8921b196548ce03483af076e0ecc90d8cb0a4431e047fc521b9b0e1402907c06f00d2327c65183b7194131860a98c60a3131a540fb504d80de01a45bb8b7107662dba824c20923d936667f182ae9b1f009400b85cd0b960e2a6c3c025002e11341c34d618042005c2e6812e9a87462429d4c3f80be1e3c3e587b50f9a174c7fc87611e221c5c30c861508d209bc15b83ff08423f22615c10501a611bc907848b247121be2e9919e9037383c1dc8e0c9003112c9074399804a005c1c340d3a44221bc1cc810501a60ee41dd8c3f1a85034e437839923e6219406980cf00d601a46158cc318b635846c38861109e138c233881b0bde01bc03687630e5e20042cb85589b0f0e6c4274d6180d232cc1d88cbe9a870ed4623c3b91df1311617f880890df4884037806910de30ac65c486f90de01bc6158ef5077e3bea437c39923e621944378104987f01b4011924324821fd2615c39923e630ac4324c2f856e3b92437c86f185711ec427486f875e009400b83870896216c0378069004632e415cd2430572215242dc06f00da3a2490d8e8690ab39641e18e56820b041403784619b2201bc0348c3d244e01b46b783af004a005c1c4852d246a35821a9c20d0fe90ae610587f4820b0ebc08283b507760ee41cc88551b0636542fd8d5501ce01b46b98d8300d6350c02f87b50f1e1f2c1cd846108ce0e5c2f7876105720d4c138826f1b32361c7c8904890ab363c396c025002e0e240d9c55b0f8504160348c45073201a40368c3300d630ac61b805f185e060461c8c431882489c1fd83b101de17ec082839b08c2119c0d9872d06a6023c0458c3f094a30b2396c06900da30cc1388263188e169461a4353830202f47fb868b1f4e0d4a0d9c069188630dc2fd806d186606b40d982b918621cb43b0852d0a3e17bc4374353830207f415a82ed065a069a15cc1b30c690416034806d186601ac615805f0f26215415c835304de0adc3758fed1fb6004408283a30a7214d4790435380d2216c62342b98a6e09c43758fdb074600441aa83531fda0ae4790c5ef197b18d43b04c3988ba1ed2431cc43076e310242dcc39064a188442d480186d2140c292885d10c615f428d439980d2139420c88010732310264bc6ed1fb63ce4375800902710e662728801083201bc0348399196d318e01080170c1e0bf40944399a3e648cc20c8801073201a4010801700462dd463d8cbf22d2112409481e30ea614ac79047278a0e15f428e4399883247cc1cc923309ea1c9c3b28f0f0f950e66400841923e601a41cc9233197d0e660348419198232845ba83af23e611bc8268cb109360d2c02384490f1e0e6464b86598b4e183c19e82ee873301ac0348c59030201b464381ad041203b41cc826300be19648f6862f0a7214d408286350ec217bc3e5439980da01a4643826300d6316402f80b5073210040fb8cbd0d2618bc08184a518c520069108419247e0eec40085f50ec61dac3b686bd0e521b8c27a84f1096e49140e382b2a48b01b49208d9781ce01b40358dcf1d163c0c72e8181007606b403a90210c860cb47dd8d970662480613790589b2f01b4745806b1b9e098c3ab81f7056a4802400d23f07760ed46cb841923e6))) (q (q (ReplayFast.packedGroup 6 0xe4c1cb81f10c5d0e660c7836b88ca04e20f8c1f10e550b86119809c8497063c09b4105831a4802051c10501a601bc036824b1c1a37fc0518e0705c20d4c12682491bf2082c0608017014a01bc5d88801098e1fd420c8e1686a7030400b8fe085c301bc0358da301fa01b46ff8039075e017c012801719fa022406f82e106a6194c04e8229187a37e481e81ad0c8a18bc332836b02463854216838686a70b840378cfd01be01ac6d180fd00da37fc01c83af0c8e199c81e81231bf210b438d8e15077e385a170c06f019e00840aa88648147034c037824b020a033c01082e102aa21940698105049601bc170815500da37fc7ef864b0d72098c10680e90182005c83780a285c301bc0358da301fa01b46ff8fdf0c8a199401c83af024610b41cc83731c29092e069810500720ebc037806d00d60d4c12582e1016e06040c18dc11b66372c6dd83bf07863f7c1068dc71b9a190c32285fb1f7619941cc842d0246003c0fa8d510f950b8608280d301ce00e41d7806f00da01ac3ca8e871b963acc07e8fdf041a190c3a9866b09ca1d7c17087a71df51e5608280d301ce00e41d7806f00da01ac1df8419034a1a24323866700ea317c3cb8fdf1b661e54740479780de01ac7588dbb0f2b1c6c07e842d0245092e1a9824b020a039c069803900de046c060806d00d61e5c40484190f2a2fd47388dc11d3606043a984c721f240748fc47959012106408283bf0f2e0d4c12580d301ce0ebc02f8c3f03021e5419d81a50d1219b4833876e8f2b092c3cb810510120efc61780d3075e30fc07e835301ce00e408d80d100de2e0c1968795085a1324091817b0cc619a4805866b0c9243b481e8e4c8f2b0ebc069810506a620241df824b0f2e30bc61f80fd17060cb40c080e700de0344060805f004a005c152858b0b4a0e1c8bd8ee31dee183c13782b707fe131c7e484190f2930be03783af00da009400b8bd7185e3a0261fc06f00d6009400b8ba31b8e30be90390c89707039c01c806f030240440d19021056e1a241058ee30cce3934091842d0e3520263cb835304960414069806f00da01ac7688e871b9603f4404832d067630bc808480981a20304152858b00de3024901479786a61e5a3d3c18101fa039c01c86450c9219943458123034a10b4272923086a7034c067806f004205540ab835302a637ca1a9c0d302ba055403780c100d6005c1a980a519d10d4e0aa80d302ba01bc060806d002e0d4c0528d1886a706040698155004204141df83530786057412580e700de0ebc6eb8d39170634f43c990c91a521e9c106905922ea34da3d3c06f0042098c13791751d590d4e0aa806f0182005c65a424b820a034c073806f0182005c306824b09fa14041a9880902aa055c61f87a7196b02946794c3f80de34ec6308df29013092c272810501a6039c01c806f00d61e5c61f8dcb101206043a94c3f820a034c125860d0a0213f43cb835309ca039c01c806f00d61e9c40480750c921a2c0d2818102fe367a404c2fd05fe03440608cb48f4f11bc265806f00da01ac63084d71a3233a469881810bf630fa1a9c60d049613f42658501020a034c08d83af004a005c04c815d0f2e05c417e84d7094a36dc1df8353070e122c3d387cb0f9a1f46185922086a701bc1f38ef084970414069803902363a6c1a9824b0132057440481711b121064036806f1d0e1f44733820d187a091c759424b9d360d4c069811b00de092c0b88cf31a76093e20c87dc84970d4c30686070c160414069824f1cce10643fa8c5f219e092a733c0e700720344067806f00da01ac7438dcb1be6395c0c081570416408481b832d056a0adc1908ee486a70414037806d18c2399c69d8d190832406c1a98d28a03701b40378d190c1a181c30580d10182433c3fa82a50416091c6864e9b80de3b4420c87b89ccf034c0ae8c611012041401c80cf0042362420c81531b6f01b40378e8701a2030401182ff05fa088474d8db7054a3aca6dbc15d01ce00e480d4d898302039c06880c121661f743a9822905fa32d61528c3d18bd2026069806f00d637046e58ce908322022630c0cf004205a40a948098c160344037806b004605743ee82ff044220246db822d045e1834303806f187a30ac71b424b81a203041254c5fa47201bc7338c57841638da61ec017211130ae06880c1219e0a92432c15319e5218e308832890b70cdc280484fa2760e1a19bc025002e13141c34105820a213c26280d300d201bc64f810509ca31a465b80ef066e2dc41d7860f245a485c65783e319690cde034806f00d6315c0c080fd00da320c06880cf00be216c0d286890cda1dbc87682b5066e32a242dc0cf00de01a4010815502ae3182127c0170046093c0ee484f8f5e0ebc0378069004a005c1c38373195d11262e08454820b01a40378105193d0b8623b847b036747cc432410580d201bc1d7921120fe32e2069c449036601bc034884f020a034c170484f993e32741d88ca088c345d462f40d3889206cc0698f930042005c26284c70256118241bc06b00d231541d88c5888c301a49138c40889301bc0368837109e0efc7438461109e0efc41b81b3020a01bc7688d9122f6112491a4855856e1d5a3a9d0ad00e911262fd8021002e008c09782ef0ea6112479e446190aa213c1df846090ab041406983af0bf6182426584fd0931) (ReplayFast.packedGroup 6 0x2d405980890442079406c828104ea0f841af88471a22343468a8c211a06341c1dc8537041a18b21f9c5370c5907c60f886af07e6182427e87c70b1615ec0478089011a16243f18e9f1d3a3814275880b197a217a1f9c58b0af616247f08053009202a40aa80ad000202c40478089011a1bfc74f8e2b191a204470280750c921a2c0d284eb07e51bfe7f0805100a6012400e80a9106e088413f8275108e05540478e3918f2358c7128e4f041a312c6fd46af83e2182435780c707c200c400f835906ca12a42c586ab0156059422a858903ca1bfa357c6090b1643947f0801d003e014c35783e101b2088437fc6090af602342c486ff108e38c471684fd1bea13ac42f83791085211e69b881183a6073c40846ff811e02241fa86ff10273fa488f46af80a244d2355c0c5018e088401883e083e318242bd808f011202340f888130b1221b40ea823b0d561abc7ad870307ea0da41bc8847084633da0f8c57b0112023468d81f1196a071c30091171a0132d62d3808d011e38ac0448d210b12162c7498d2b01e632d2695c089011a023c6908fe1009232d6646820f1a6d07c62c581f10fc7031411141f18b1620dc68d85890fc6169c0ef8089011e343c0f885891a56082469b4c85882e0a0406d47e3906e16242bd80a91fc20074024805300a2088413f827502aa023c044808d190a32543fd87e3196a34de3fd81d50fc5325664a8c79041a38e264ac20904163252642ce251cfa35c47348e01190a083c6254d1b8b12162c2bd80ad001a000405a808b011e0224046840f07c200c400f835906be12940f2822519da37746f38de91fc245540798ded1bc631741d8820f00f2190c373839f0af314242bc4d198826440a340c681055d34062c587a09027162c4094cfd83aa08ea67bc45502360aca675c48909f133a60da820087e71d7438083f2997b442c0ea91170e9532d611d912f2215329624585fc98c30c648ed4c5f84ee081a62dc02d0036078a62cc2c30409315e0da820498ab3eb403b4c4b807243ba148c22b052118b6834862c988b06c48ea4c3f86f2148261cc883110212044474393872634046ed4b558bba174c2ec8b54985f0f0c277841a985703cc8254c1f847e2ec629681b703c12e0e25f8b5d884612a2432c1970265218e28980328f73173c3dc485b8a92477a41bc1bd1ea52006711820d18ad1f7619390df06411f0e3e181cf03a625323e1c92f03aa24ea1c7c4c7071d1e5e04b806b05ae0b440e085c706ce00ca3c9c5bb0b6a17040e0872d84ee080a349c68f0d2519660458103030e3eda233c0f723e10e560418081018e0cde00f83a4849f160c28d41eb8ba214148e085f081a71414068ccbd0be1029e29b91e4814701ac05381eb014603441dd83b91b9d0346035806918b60edc62c40a780d601a40f580a301a2029c62583af004a005c1da86590f2e119a053c0d103d6028c069824f075e0ed432c80e7077200e403580c100da009400b84671b6a0e1c1c484470a2e14b48648dad1b7a082c0d6903d0c8a194434782e103ae029c675424f80d207ac0358b5d01a20cdc05183af08ce31643c9841921923144034806b00da313c1d78025002e0e242968c4d04121fd2068c1eb014603441b483b5106d0346068833700d601a40f580a301a60e546258c5518b201a40f5806b01a2034c20c90bd189a1cb4628824f183e31841a98c4905fe055c3ee424f8832034c0ae8233188a093a396c60d0c0e182c0358069100230ac60f82ff02ba1f721cac60d0c0e182c035806d00720ee42338db5217a36b41058da501ce40f432186450ca20e546de8801185633ac11490fc872b3eec035806d1b6a06b413181f7072a0b846758c611b42022c07f918285c30574170465980d6363c5d0433783d61cb403580690146119c19b90bd18990cde03581eb00d21cb41d780d10146119c6c783370bf61964628806d189e08243ce472d875e028c0f58467066e03442fd81eb014601ac1dc83af08ce363c068872d0cb236f2396c1eb00d6028c1dc806d23f636d2233c06b106e0ed41dc8dc883d707ac1d7921503d6034423385fb0f95119e39681eb08de028c069811b075e01bc03685ed0f6a1f0c24b846508ce131422a85ef0b7a17043b085591e22163c30a85970f9920261d784968f733c4c30a472d875e1cb405147a7835a41223cbc3870712111c294860e8f2b3dec2fa4753830203b47e6471b83ba14ba27ac5cd0b921242230c2b522ad0e5e2ca833b10c507c6044808f1a3507ae1d781f1014607ac1dc83bb076a216c77c439382ba055c67b41f183e247cc3e541f1814607ac1dc83bb076a3be40368e8b01a6046c1d787b508ca119c2f7876b0eda44ec39486e30e36397410587f500da3a2c72e820b09ea13c425b8d9683d707ac61c80a283d701a405183af197e0ec420c8cb310b61ee2068c1f100d2328405183fb01a601ac62980fd00da31fc06880cf00be319c3c7818101de10643dc83930cda43b43b7813919360ad42328ca503d602f434581a7065a135c19441eb80d201b463f81eb0f390e4e034806b18a606040368c7f00be008434486eb034a09bc0aa815708c2326a0f8c1f101ce01bc40d41f181460ee4037806d03e248f473a903d217a39120f8c0d300d61e3c321866b0c8a028c1dc803900da017c7078dc31cea1dbc0c080fd0272)) (q (ReplayFast.packedGroup 6 0x396e7178e5b0ae2397a2bac5070ae9403e0ea900ea503123c2804dbf8bf636fa93fc4db0c5149f625c8b0ca4f71324228527988f2241a93bc11b08a114860ea8520a4eb3d641a34fcf83aa218e2be8fce8a23144443147818b9e1e0241fc83f0a391ede2be87b6a4e712e488a483f8e6620fa938c0f104ce3e6a78cc5d51e411ede2f78f190f6d49be23a8904a037075480d526d8b4e0d1a39ac6f90e691aae3558f6b9ed60ab2935c591143d1cde0e98fce847708ec3588736a4d307bc29e4fc788323f1a8ccd1990559296e2bf8a5aa4cf0d8c1d6526582ea05dc931c051025d497692e88e6a4bf497c47552618226050a332c6650dd1497e2398904a4bb11dc47b472588fa1c947a64e3b839e0a3471d4f8b80b63e2c1c3525b818e138a92cc40f07c1495e1b98f4ca4ab073c6d052538ed21cfc29e5251829205d2927c4cb0c4d49362ea8ffe947b161c2bf8a3ca49700740188386a2bf44342d6913c8a17172c285915ea48712d456f523f8afe161c529523d8afe2c42573c47f15cd48e62ea85d1151548d60e78fd2a467175415d5231851a0cc23d5c0a30f552bae9188aeb242a2402918d23315ce48c2919cb03162611ec56f523195e211cc59348559b8a39dc6518eab1c222154761522d8b9e17542e88aa2a44f050416c471b8062007c286871aa433103c2088fdea42f1264227521588f2120c474521191d611ec482520b896a02d2903c1231f5206928fdc6c523f312d430051eb86b20f828f2c57f0b0e299a8ebc47909062bb28eac4b5196947062bf858714c9466e20e919aa377482c30b51a38236467a8cdcdb708a946560e38fe4a2fb06ec0ee4179813205e28bac1cf055945ce0f58a5ea2df0e6c72c514fa3264542897c1d503a626ba895c5eb0a27144c2e3511b854a16a288bc0f50b51444e08d8f66a21f17442e98b348d031a040b1510b9e3217ba87ec05907111d1e3a38f529ed316247b450ef94ae073c4fb50198a124062515ca2b08f6290a875c1cf13e5265625e84b51329438e25a90e292c712d425e8962927312f449c50e3897a263a86fc4b5097a265a864c4b5168142f626084232167016c02b84549d67162475950ad839e08e2844c58b221d3dee7bd85f09e37163c78d507f8afa45bc8dc5069a3461cd24d3c1d503a6269a833c2010ab1413e2e8910ca09b16442eb8614a0970de489b4b2988ea2ca2824c5830e99407638a843e8a4339f4290501b83a626e280cc39b08f617cc3b4873f0a7540462ef86349a7314242c88d38a01f074c4d5500b8e2a1972573c47509022b9a802d0291e193f7e2f086229f9f3f3c36082ac9f9f141c399851c9ed33acc7b44d018a0e34021b2c36523ad3ede0ea8f329ed33bc41f04eb38062007c7594ef181b2031c7784f538a1216442ba4f418a0e37521fac09b07e93c6e14485a89e27047c2bf8f6694b7160c2c38a5a9def16f42544ef1854a358a771cf1704751c0e3bc870307e93ace1b383590e353ac62978569070d3ab623f8e9f823e10f24bbc4b9097a12d44bb4e9b897a25fa4afc4bd12bd3a4e0d0835c9cfb46ec39b4e6985120952733c5071c9f0de4127443d887a467a726c209066138e62e785d3131938c608f8f669c5b15fc6464e238ba62b1270bc5d10be138560e991509c0f160c7ff4e01823e36626ffc5e90c4d37ee08f82ae9b6b36d459f4df98afe44326fac3790b0644f26f9c36507c1379e1af840d07c137762bf874c9bb7141c2be8dd79e6a14726e7c2870b513736889911e9b9706844884dc9812e3c2c227845106b20494019488d8342223231dc6d30b9e18ea6e3c2fb212936f60848128903b028c40e4c3f8ba630fa6ddc02f003e04ba6dbc11b055d0cd619a85f29b6b11c45964db385de2efa068c5090ba203426d6c30b1ff23d741794da58e261cd23b2c7650f0d2ba623a848115d1368e0e3852e9b4340a42fa47478b9e44ac3a34d9f8bf6319a6cbc11f1121363e7a8876290ff047c43f463d883e18f26c4d173194535c600f81e29ac710442d44d51853a097269dc2f91ed20ab23c0c7810be534e61cd853a9a6f0ddc7a64d2b8ab215941d2463d823e174c31e4d1ba2363c323b2c7651ff134463a690049a0f018c7e74d018b9e3c6a67bc5e10c4d33c6084813095d711f423f847115d532f623e847111d1316623c88f6976f316427384ef176d32d62e7910c991b3ff42fa4c798ba6443262ccbb509d6306261fc47922190a3e130828e985f016c8754c1f81c242ca554c185201d21b60758c2e85c303b4170485f8c064652423c0eb209d1ef667887bc908703c414a483780ca45f2408c0e70349202e13790188c6f03ac31b47e381d23d023e3c57d187d1e0e0778aa88eff03b43c14405880a1dfa3bec4010ef91dee136877a8eef00dc3bb4793898a466a3b7c1bf18b11bfe02d8c1e8a4315f429046af821e47aa355c30f1edd1976259914e8c5b018c3b7457981ee1d9a0f8c5450f2502d60f880b50112023c2c585890af2077c68745798b12162c42341e587c2108c1ac8454816b162c0f88089011a162405a80c70d560f84018801f03c902d605a81f1011202342c5858903be15e20f2c1e50af3211c68240b58b1602d400e801f044203641f040b58f8e02d42bd808f011a19742bc87c4816b162c05a803107c2036411140b58b1620dc2c481f1015a) (ReplayFast.packedGroup 6 0x1d8c35e929d0b822b3c0e39028959f1624567852e82a305442c48da30b52163c9554da38b9e43bc66285f50ec61af42ad815100a6162495d858f0f72132c94e84910b8210a496f85ff25ae368c7c58387003a013c8d08225252e073c8028e8d1c5d4b5e50b84b314354aee0a891538b1216a26d1cda3055943be0a890c38b12358c7704f05a1de0ab2780c04d010129ce0a792ba8f1702fc06582a482a3054466292cd1dc2156c861828900a616242fa87630ed21db435e86f70dc60cc45398a5715e61e2c2658d41a2a60ab23c5ca57253a17042488acf0a5e071c3c54acf86d245d496b4a738fa2184c2488d411e0a0f9c780472d84ea088a0a8ccc5259a3ecc2618ee102a2138c2554151998a4b3477090910ab6430c5678a731f6605240a8864109964a742e084290e5a071c815472d8b123ac400e872d244d3b8675983e094e729cc2658ee0a59b03649664ee185d2124477052df959e32d451e923f087a046c0b881490c821334560858114314b6e0278080a57703e406d4fb381aa3eca848d2bb2121430e95a90c2a59f161c65a52cd818e0a92954c2191a7544160169104a42f0d640195085803a00c47584fa5827200243954f6b853e0972777c2eb24513ba636882f29d773dac30b4eaf853e3a8e12a908506853a3671e8c7d0fc6389a73fca55039e27d210ec5710439387e17e914280a7014c662c2fd257d014e66285890b96014c0b6928e80a7014c2648fa52269384e2649216998b172c0298589198a43826cdc423242d331602984c91f4a05b424c845698cf32444ed4c4b88de1402599c4c709f52b2624b84fa957f2d5459947479ff21db4371871b866208ac6d6405380a60bde26384970a010336141820280a72bac38d92c11f4a156c02980cc851f0a1c2cf405380a607740da9027038e130c8e781551fc2030c06380f525764ad41f083a709221e2c27184ab0292059417b8641051e3bbc75d8e8d1c3e366c662820d1895190632083e485ef319c147830b1ddd0a3e309840b1c263abc7738e991cfe0a3c77440cd9f4a156c960871b0b12172c297850f1d46170426192cd019a4a74254809f07ba0f840a780d9054a0c9c17b849125522afc266923f15962b343a38ac8a5530bbc95452cd8986496496642f787ca052417b8640a56f104c1d346418c8208c410c8ad885ef1f448e082f72013475480442f785ee279495b89f49d47170426191e5259e0f8420784a902923a8c2fa876309221e2c3a684b521dd4b3e26192cda59a12b2751d1e5169a460425a91109d433a8c3098ea0829b05340ba5181a59e29a2776c46523012a9e1828aa69d730c2c1994e1da5b648c238dd2c11f4a162438d4c679c3a3bb41978eb89037206c63352dd89864b72770cec31dbe184c77052dd88560544066929ba4b212b2066c4c3253a12a41f0815101991e2e94d878b1b422c823c5cef90f154b6e3e786dea587276c20c89f49f4b156c7d252158432428a8fec5eb24d6171a827c30b25852bfe2bf8b1e95f700e403b4af395ca2bfc57d8af3096616048278b008d9f073c69d42f7861648c436782f694e71f445394c91992231cc8fe8e20a423485490852d988464a7296bc9f713e227745558a00a5ab45d44e34211839e0842969c2df25a3044c2e352bb818a030c19352b9a56a16a28eac1cf0432280a118cff90eca1f443b192bb25721af4156823123a94b3e10c8b56a2a708a42fa876b0e523d948774fa580aa4b048a98fa4a59b05a430752cb9496133452a46158c2a1ee2935c2a725953e962c492cd0b5118563e886149e2b3c5453443e594ae0f9430a87d114ca16445304615a4d628821f2c7b914ca298430a8a55238214242eb83e51f49295e52b8a6914c6479425a904ea59b4b0402a8fe1256b0314063859e99234ad464852cb855200ca147c185051d4a5e1428202a41f239c23f88ea8f172b945798aff0966186e2bf8fd28c2b185430d85d706162b52278c065241d0f963c587291e2212d427883e50ee52b3e567929715b92afe55f8ac1158615fc3a352c989924b1e17f9142a58b132421184ad02ca44ea27bc4b509ed4b0e1898a7489ef106427b52c185fe4afe2c485cb24054af673b8e470416328a95dcacb0b222b22567cadd159e2b6c25a8df8a0270c2c30c901305ed29ce3dc9221062629cc2c88a708c834ae456c8acd15aa413425a857f0c814ae67fc87630da20be295bc4b322214ad6107820918fd4ace94588e2a56313247858033024a1142957d029224d4ab61858616a5570c2c7c852a99d863aac1978e10a4bb0c2c1794cbd997a4972648ce6523fa3242953c2ab06b54a9602c812e8d971b2c3c352a3898e4252950c10b021a171a94fc2a905b54a7626184a6a1470ab418590a28d7f1afc156529b9b422d3277cc4191df14a6615686c50eda443a94bc5d115ad2d164fa81ef16894a560508176a527174c4f8522785de489a887c5f11ff2443a59ac5d116694a461858324a343271c4e4847523413be61b9847d1df14a3e263860e8ecb1d9491b528d81420962945c8d708ea2362944c8ff08ea242a943d28712013c5678a8a3295d3120447b4a35916211d44594a27944e120423a8a28944f28d423d8a2695c32ba4570847b160d4a1e47984731219148e29182aca50b141c8d9528383aa40aa599c5d71665397e06280c30651)))) (q (q (q (ReplayFast.packedGroup 6 0x4662842c11f097610f283dc0e9242601e2675c4c519d50d9e2e084a9095a0d9c92c4a35946a22f2785cf0b089d40ee39f8788a0270bec81d5009897a323232dc0610cb53f8e0e082048fcb025404882530fc93f462a8908a938b00e407f815701ce052c4e280769f931dbc1d6926700620b341024f8b880e47a27aac3fb08ba47a278ac09504fa036a783c40106a20e72782c0ff02fe052a408c4e9030a2042778c18f21252d762608b5c8de71b7437944b389661ed2774c31905d53b7e2c58f3c9d9f0c0c92747bf81d201e2259c7bf23e6028c25987ca8f7f47cc2378495093213043e585d305721e743b18ecf0d7a0ab41c081d30f7d14662b5881c896711e42e982b9233e1d8c08d86bd0dba44ec15687af038e12cc20f91151e961d6c2bd851906d2140c29787be9d9f11bc2f6919f092a046c89a4ebba4123ae2210c0fd084211aa750c30b0f013a6625a874c9d2b039c0d18e7f9fde01da726c4c91ea9033e06780210c1e0bf40a9443f897610fa430c06f00da39c42328e7890bb170c2dd82de8feb1af431a874d0962466a0d9cc7f0a6e327a051c7f5014606ca41cc3050575028e05188390ad2217472688610a0a17442c1907a9c9b028c2b18838889311242974e3b8aae4a5a170c03f05c1210e13388428aeb15f42ba4e2f8afa46e2714c4c1229538760318fc8992f018c64b4dcf8a6e3f440534847877e00f403b475f908e0ee479c875f0022000c87a429d809a3dc214bc29d052e036a553c4bf154d366e02c8f49025535462f08623050e33da6a0c49717f52e0e25c925696ab3d6493a8b4d8c1616a259ac059070d2b7626e84fc95ab166488e4abf84f2373a553c4d709f929a60d084b709e5298612e825b052e089a511c0a11aa1286e049809102ed285e049809709591c962598724942b3b7c2328ed2940f03cc7f049dd96722c042398b20938b19dc32247d1890223a23dec2fd21f11e1e25c92428e8f12d461f4743860a1afa387c4c92285014e96080528d7705ec0bb810922d11ac65538adc8c2f39b41058c9a8c2b143c71745f396aa2cd229ec2a125710fbe12d825d0532089a029c55b00a505461858eba80a7014c0a883e588de08e62618500846b086411c405382a2014c78a870f23ae2d1c78285d11fc5014e0a8846f0986014c8a58aea80a73314261805307ca286c29e8617046a1ac21f2d21102a3156c0a891e5198a0f9445f8a61198a05448f283e51ed24afc261805304620da41f743e595ba29a45039181051a073c86a917482a317cc2618cc51ed24afc0a883690463108c256816708a9054666281511ed24afc2f984c300a6185429e842325b212b42658abf0292059c11883e506161aec8ea90128c3308648ba87430aed18566628f690be6014c2e791270ec23c4430a92d9099642bc30c830b13891c6e7d481228c2b185426592d88be7331402985f30e361e1c511471ba24e1d8c368871b0e8e1ef238dc9dd0e3517ce66285f30a7a1e1e3e886b1861628644f284b90d611c6e50b8373142917ce2618cc51ed2173c2f9876d0dc61d8c35e871b0b9e17cc3b186dd0da218543c384cb09562ade0a48a5693bb40346a08a5687df0dfc1d488bf0b0e17d43b486f70ec61af4156874d039e28044ee83ef13e129961cd8b3894c317d43b186bd0b0e323425c917513cd0f961d48aaf15aa0f942c382ad0d821b1437b860107de2b0a35dc2ad0d763c447f586190292132c5c143ef9e0e0e6c1f78a60938b173c2f987690dee1d8c35e82ad039e273c4e2858713920bbc65a8f0707360fbc6984a6185de34c2511ca3f06e628c250cc1cf1c391f4655b83e50b0e12e47e9471b8f7a0c2c38d82ac8f7b449c3b186bd259e12e496a4787942e285425c8f4d143105460a891e50f0e1ef45344787a3ca1e1a3decb4d140e073c32047878bea32343b184b50d7a3c12387cb4d140e073c3c34641896a3f4a118c37f084a11520a8c55b046205442618d9a8463054466284c300a608c429e8a1b046a185e73f8640846b0c2c2118235095a052438784b50c2d08d629691eb01b2035c96683270f7a08d230bc30b24621ac2118c15106d233142618a2308464b6425684cb02921f4489387690dee08c430b4747a24e1d8c35e830b0e8e0ab2511ccc50b123bc48f542358616428c11a8ee90dbd08d619882f3046a1b648fc4a1f883238ea50dca23159a0f943c3c2ad0b0e47ea39ec5870eb1185e50a8a1f14362aac50c453d944626dc5308a650616175c28485910c2e1e143c3878d0d7a1cf437182ad1c9a14f2358ca0306164292320d21516910f960e789d082a3054466291c11d1a180435883e515ba29a45039181051a42b21f2ce2902a233148e08e8d0ab6130c2c483e50b8219042978e8f838e3f4a320cf8b1d1d0f961f291c11d1a1dcc7f4929d095a132c0a48641201244ca747ccc502a2156c1f280530a4a38bc1128491159e16941f28e8d23823ecc96690911fa6475424884e31d423a62746c4b9096a2c4a717c589210938a66628f689b474b342d443e5a5960f926a0c149023605c2696ce8f235638a2691cebd1d9a184c7674af3812e485a567cacf1d2a34b41178e3c959f2b3c11582331a452b3e689822d1c5d295e18582f482a3156c0a88a5715e635042658ace9a8317d43b186bd1a812b3e2ad85f502a2295c87787690dee) (ReplayFast.packedGroup 6 0x16cc2dc82dd17e208045e8820b035a202a05bc021004e00b430285b30b72181c2e485b705420a6414f82ef25b207e408c8b9f016e036c0a6819505ba2fc410092e9056e2f4205bc5b90b6e07e408c8fbf053e172417785cb18b62efc5cb8bfb17f203ac07d802f003600b42e6829906e20e2c05b41f98b920a7c17785cb18b62efc96c810f1756172c2e68baf242a055c8e381d310f102de1fb85cb0b9216942b68399016e190c8dc903d108e0ee45ea8551180102de2e485cb0ada14c41fb866b0dca07e432280b7081a15445ec83e317a902de29885b50b66419c15a8137016e063c0c685950f021a3c1dc8d868d1f172c2e48af703a6276a322c531180e2f7c87b8551181907e67dd866b041643b40fc91e70d220ad45ff915717c50e662988ba917422e9442385510c862e747dd820b23cd0dc67df803b07ee03ec017801b005a172c2e6829904520ebc1e680770c8619143358fbb071a16942b1820306e22ea45d18b9d0a6e2e921b8c37117ae2f541cc83e317ba103c5ec43718d1e00ec03085cd041606b40eb8c1118020de41b887ef0c5d30461cc80a7180e306c1f1840f18214b662e482ef17212e5e14f8b96a19b226c08f8878972f11bc3028501172d41de07590cc967f2cfc0694b978b96316c2e48b97167e36ca7dfc01b05420a7c9874b3f8b9617247df907708ea2cfc0e989f49f7f172c2e485cd08e211e496c4b978b96034c5c48b97170e13bc7df5311882a0eb2987cf2d26114c368c8918d04b54c2e1c28c02a61317241778b6a90bf00c400f885ea60f410c24b8c04a60b0e145c0504380aa410a981c5cb0b9a0e12980c0eb2372211c5e152ff9f9a325c97ec01107394bee18588c0a53b227c44b81a110f144c608a8152958b2a5c1828ac4a16f269c4e64f5d81ee0212428c0f70105211600e803107152106420847508fe2142420c84108f221126a6c11f25392aee7868f5d15750e4e1c98d4c9d2712242804d49898a12248984cf38122025485b4c25896e3a4a611ccf31a91308661192fb184208ac61252fb845a08bc63840c9819603243cd8320a5f312fc25652f782b20692645cfdb073d31be3ff82190fc9308e6118c6f0466322a97ac1d31b1f363c7fc42ab806200bc15552f38992387a978c57f097a1d3239bc57d0e6d144e2f38512a5df46f4717510ba21638ba976c5ff1ec54bae25b874ca5af172c96b52e98b9a4b9e462811f10f94b962e485cd092d2e965d28ba3174203ac87b52e38b064242970c0eb01d22faa81cd03905294b7e0d682ac83f306b410581f8a5b32c5c0e989e4a25f17547f250eba25e43ac5274fbf9f7e27a296bc24903bd495e1f68bf8a0ef172c2e68b0d03a627823e8d07703c5034e2e4890d0b9a23dc92b842f0fa2158c0698908a4af172c4834c159ffa385a5d9c58524ad034e2e880d289d311bc5db8bb309d213bc60a52d58a0a3752969c0eb108d3d062be8f40a087172c2e69042a59f075448f52cb88fe244a95fc38516dd4aee442811f11ed0be610c82f8a557074c81552698bbe49a2734c30515760cc410b8e68a54f028412e529d89763d9a870c5cd05fe4382933c2db05be06649698140a4af07548485137a26e3df2927cc7b0776395a84cc01d21313d8e0e990908c7f0c4c2ea8f630c7e3fe2921c5cd0982183a918c15d007e03842c3809ca40f03f40c092069e1713247854a078092281a6e9c5cf20fd33be02c844e95af2b5c6e98ceea42b181c302817495af05746774a7195ae0c4c53843f388120fca904c281044d20e62ef81ef107135266a48cda9aa7007c03f4d4d99c235340ac8d569a93354c0ac8d489b9f33646678cdb081206b41a583b31b9d33be67c815719dd374e0ad8dd2a3f3074c0e78a0e907715c441d51f3807647ca8dcc03b00ed46661038203059a07020afc15f0896312287fd2a102511c6e0dd90fe8ca30bf40bb41a9838a08820afc0e12372057c04c87bd241200fc21684e5065a4664918871b110a06a444786870ca2027462484891102485443c4c49898a140238dc32d098a1394216848b1ee613ec8fc91d5189205fc07f871aa463139419680e1241200fc04c87bd02be131444281a90d121a1c323865123ae01d404e9215111e485e2458500a42b11ec2e985ef24273dfc8ba520982be1314280848b01321ef4280846f110a21bc44751fb837a41aa8fcc4c509f6128c22851f3841e01d28ebc03700ed30b61ee84a682bf13142e685010912122c0af91d7185a162c04d8a30985b173426291b90a021224245844b02be475c27e8d1902ba05640aa8c2d032e47cc2c691aaa3e71314280848b02be22fa8ebcf3d117f026c45e415f898a17348eb815f1e7a2a9c45f415fa3ae1314280846f02bd46ae0a98c79803646aa0afc57b02be2a9c63c890e985b35246a583b91859475e0ae900ca3ab066c0a251b9898a013c2808489010133b6046808b19d922fe04d88bea33303f48cc51ab805e0e228d0c031005e4a9a8ccc18102ba00fc38dc71b034d4606046826104563e728a5ce71056e3afa850c0ef2141449e0de827d04013f8e7f18207022603540a3511d809604ba88ac40d06be0eb287cc00d00263f1287ac8d903422212877c1f1231a14ba86ac35924b10afe0318065057d05ce2c58172a15b12fc26b84a8a1470a14103509389aa13e2848cfe50b56)) (q (ReplayFast.packedGroup 6 0x18be7968c1c826b0d44033803b20a218dc37481350c5d4c8e2a581bd19a206d466680310052008c9888cdb08ca338c797903f01f14c860de8cd1036a33340188029004609b467293211e5e338c2328cdb0aae4c42990c26d19ca0984669854b207d35066a08cd0a63f0dc4665531d86e21c34339531b840200b40a151e984ee463410391fb1999373e66580ef07220ebc1ec83d719c233646e78371008f011c1a580ef07f6019c383870d1fb63d548f4839f198e11642988ce32322066c668808d035e09b4318866101f64c2c0a35319803a080a98bc263262b169466951878a6209f4668808d04ee334c1428ce500c6097c8c3872b0e421a142ca80d901aa18443098ce309c61394665832f034d4c4e1788cc89e7f063403182b7027a1bac7f68695001e07f209ec009001604f23a7c0f104be0a0c13f8ccf19a20d246038ccd0d223cfc3a7530f865e1cac34282b505960bc46638cc91c3a202407d9256a61706040c182d3998e0b4c66b429384c208ac14952d182224b4281fccdf261e037407b8c1d19be332c9858ccf018a40fc66d9313040540fe66580f7183a0604046806119be037406380c307721d7c23291b919c6190c32686470e561c3490a826d19ae3394310903f09c54c4e01880c707594c3e1fc83fb19ba445466d530b811a0604134820b21ae3c2490082b507fa0ffc66a8cd719c63394984c33b21194bee2328e3a9e4b0ff47924fa58e0e1c143368fa4a5d30f442a8915b074d4b6600c8097017e337403f8cdf07a2416466d526380d203dc06d525782aa054a923c18304ca1caa90ac08d04d61baa907c3f907fe336c66e8ce50a9244528fdc20b19aa0b2c66751f380da2dec8f98075199a00d40da803d00660d6c66c51d1831a420666a82cb198d4166840905919a545762d28ce4a10343c48b65059a0b241c60c0817f198e419e3578cc8a0b3413c033808f07f203bc395870520b203bc1b88ce0a0b33e848b6504f84be0984131826719a2333c8fd8ce4a07b0ec466c804f075e02027dfc0c708223374793916c9747063c0c58ba3198d3eae669820f01e2099c8c8829304563342267c4cf083538ee0a38cc69b670ffc6724d9780fa031c1e880310749361e1d280c700fd03ae07580789a8b03c420d474f84564202372c349199e06d407886e50e0a1d3c7ed87210812019c1dc841b099e14c48c8918519a20a0c8c38cd7031a331c10286a585963352267c3b908121d5482883a10d4a3374267870319c530be13691d0940309d4152823f185e333c66685c10b7a089c6f980d7082210342078ce519b6156467190d90a6e0c9c66b86131402082c8388c1c9a83449c623c2c719a930be8c8856105de33521a6c351069a336c66c83cb0109306e0469246982f0ad4608ccd1181b455c6644c0784122e966668cdf069314dc20480f117fe30747f98ce119960dc41db87071fb60e7c1d0834906a211645d24bff81e209c410683f387720fca5fec3fb19bd2fde13180651f8a3e6c0d581b10452087c6684be3999603e40c18f2f19ad2f86000800b1f552f7e7988cdc97574164663470382fa4964252802f199206240c38cd7198e0b4c0a346a586a233741a58cd9001a0d2413380f107f6019c3308ff70e1a1b6c352841b0e06164c2988537199e2eac67184a1185e33348ae8bafa32233425d5c78319951c0e25a8351069615fc3814ba9865e335a5d2ccdd24b2338a5d1d1591991151e0be81448a83151c2a04ba18792216a5cfcad50b512e765ce8c4719652e761d883b5197d2b9e9078ae7172f120c47c4b7f9106221c23f888e95af2b5c6a24a7194e20c145514b3f95420c145694a6f86160c4c5374af7861629c2458c85f060a239242fd2fb11a51ac682786b090172f1c5e183ed16f9202607381a28ef7365c48146b59162047c43d468f87da0e661f18cdc829b03b435a40b7816e053414f868f261102de05b829f0732173488e877a8fdf105471d855700620eb23bdc6050b920bbc7a292d917f6140459f8bbe8d1f1dec7d88fa10d1e495c5bf477b8b920bba3bbc18108ba04ea1ccc14d053e4c221b8c3fb09de0edc20d414d8b920a7c177814c83f30ffc83b414d8732181428085cd016e07e42e48baf029a0e642728605054213f48188b9f0302202407391b90c921a2c0d2815506e10e660fc814d016e173414f926325b22cfc5fd85c90b9a12521b8c6050b6e44040528bf3003e2fe41cc83e317ed07e614f877b03f20a7c114877702aa17242e682ef025a4b640ae8bae83f305342e585c90b9a0ebc2d2856d0a6207e45c28c1706e22f6c2a88781981219161da930a86e3037c10591e71f76190c81e41f98b920ebc2e6829f07860bbc6a0414d829a0a7c3bd8645029a07e411f885f053e0dc41f6868f8b921a3a3bdc5c905de2dfa322c29f0c891a3e1778bf28c8b17241778bf887330f8492c80d702a612a2121c0550b96173412143718b96173402d838c84930ad43bd424386b20e320fcc29f0231053614f8249023317246d940b78b920a7c1778fbf016e039c5d740b78042009c0a6906107ee02dc0838b9f02122eac0c3808b1f7e172c62d8bbf01f600b430286070b9a0a6414f8119025a05dc1218be1064e0c842cc82b517fa09b470e414d816e041c0848bab0b96316c5df8fbf005a18142db8299023206742544119973e) (ReplayFast.packedGroup 6 0x9dc82e8ccd00ba464462f820319a200b481f84a10f2e331a319c3fb03e643da0fcc1f303f20dc466d41f9875e07e43c18ce283f3336427783d10c663074672803d03f118ce27781f3082a01bc14483d10a92422c60e80f919b2211c324868b0d1e025c5f18f2f1752069a2bcc41500e609ec93180190af109be0f9806519960f647d08cd904de0ec467187ed1e491876073807684930924285c185199509261dc81f30812019c136808d017a1cac3308f390c861bc428582490a6e333c8c68c5f199a0ad401d807923d2331c23292fd1de10926046826d0812142c03381f31fee3e9c33086f1077201cc31983a1198e47a466782490289142e03381f30cc21bc41dc80730a6218cc1d08cc702820514154811323f6142c62d8ccc866f0ec47ee4291a322080c66881ab043b09b410e426f9996416466e840f012e01cc1378cd301ee41742d28ccf0a6e3392137c53101663fcc6668209199e020c04080c5263102ce66590710166413c2988ccb20b233741fd81f300ce01a45bd826f032633441488ce50a6e46446674291818a4ad4250861d1b2d09be207809707f607cc033807301b609bc667853719ca3cbc1408cd719a20cbc8c0426f80e63c541428cd119ca02341159270832702341158f9a82fb325c1ce40b39fe63332039c0b3183a01cc1d7829119b6035c0618336816701cc66f829119b6035c1e183bf1e12338203ec84719b101ce66f80730522483a039ccdf02fa332c0398cd7033206540ce8cc722ca338c03e8ce108b604e479d867280fb195c32f407399be07cc03e8657183a02cc6658073199e01940be826f0326331c0cd8f2519c5064e0398ccf00ca337c0f980b302fa09bc3758695056e07f40078e1c8167337c0f9829119b601cc66780d7011e022c0598cdd19920d7c0c98195032e331c66b8ce31e7e116c1d283cf19c1195e66f81f300e6333c32b808b000200246648193032a331c66b8c5521d93eb63268f3b8e1a1e0a32bc073199e3cec67293171e76339466f81f300fa01cc667817d0cae083498a4f3b99be07cc1488cdb00e6333c032817d01ae09c43758647108e33646a0c357213d1dde8ae8cd283e703bc665407d8a620a4466d807d183a0f441488cdb01ae0eaa03ec07d0eed07b68b68cdc80fb01cc667826f03e607b466b8f3b00f91dde298829119b6035c3bb908b19b11dde66f8073199e01940be803d108e350432181ef0cd61cac0458009199204dc0c98cc68523337c0398ccf00ca05f41488cc70332064c0cd8cd71992338c665826f011603bc3bb8c1d07723c923bbc7771f593ef61d890b48eef337c1488cc703263324045817d00e6333c0328ccb01de066466b826f0336338c1d78f248523337c1fd8073199e05f466580ef05221194671819d032e335c664916504de0adc993465f8cbe3072148ccdf19960fec077875f183a0a44670865f818647c2148cccb19be03bc98e8073199e1ddc148865e9eab101c7aa8cda9f5b030c0414f558816100c6728cdd06be216a79dcfad00f53c268818cd89a8301cc667806502fa3f0c0458cc9032606546a04d97838a089a6a0cbab19ad197e15b8cd686d703b4665429182fa06640ca819d198e45941b58ce280fb06640ca8fbd198d01ce03980d526363352039c07d00e504ee6238cd680fb01f415a829119ca331c06180d51a82336c32f853104060074018813b00fd350606a8d971a0f15441014291a65a030c00e8f2d00e7332c6638c1d00e6039c6838ce5265a06d40de8ccd19a200ec03a86430c9619ac35c8d410522335a6a0c17d032a4c8c8b281389a0f30749948d07007647746664d0780e63c24073817d1a0e01d4004918e9a0f0184039817d01ce3c2481b8fc3199209cc0ca8cd6866f0cdc03f407d818603548f740738186035403991ef2102341c03e80729a0f0354100801d01863cb4039407d80fa14c42a5855119ca336c32fc0c31e4e336415a8ccb19be10241a580ef0762341c1cf8cd70dda06540ce8f3922ca3bc4671407d8186035403e82028277332c1ec8f2725d2338466c8cdb19be1ddc79d8f5480e7035460e8073230a081c66691fb198e3354163813a80e73074030817d0a62152c2a88ce519b610240398cc70332064c0cd8cd71992338c66582730c26022c073865e80e7152c672855119b6102460e8d4100e6338c0ce813a9a83035410081b5199a33546a0856105d1350660e8cd5041e334c19d813b9f92332a039ccdb08ca3394298817d056a04ec33986f107420e8c039800d00223874139826d1a82335a996c0d520d50a461489314a657131422a531b85964c6a994c3ff19bd0e8623283a09e130ad48938cd104da023406a8201036a333400e820701863cb460e8f090812154466d4fc9983a039c66b817d01aa01847e482b519d2449c1038ccd19a215442a58cdb19ca102490a864723720ee466f4fc9983a039c66b80d716f64774666820f19a633542d28ce51a0e336c2a88fc89a0f05f413984091a0e1194671819719924594993c08b1c39341e64b8d07011a4c960068cd1074614c48c851dd983a039c06a81b523ba461466d85310a96339420490f722c633627decfbd19914c86893808d19a1144e15a8200826b06f4668808d036a3334663932108ca338c0d5853116f6144c66e813519bd144e0ff81bf0506067425085130655))) (q (q (ReplayFast.packedGroup 6 0xe5c089c11319a50e5e0538cc703f2333c2028cd5056e335c03e8cdb0812061c09d808b00c63fdc39083cf0a6e01cc1cb440580fa336c20480a7198e061c09d808b01f638721e7c07d19b610240538cc7030e022c09d80fb056a41ac70e41f9805a07e41418c47040107e666b82f1015f401c668407d814e331c2a980a7198e01f42028ccf19aa0adc66b83cf183a07e40578531056a04ec03984630a6a334c19d83208a6b04ec1b581f9015e14c41e78c1d041a306c66880a7198e01f415b8cd7056a2fdc29a808b065a303229ac36b17ee0a5400591890d6d118e13c827f19a633441b5820d183510162a880ae879f0f44017801b1b0d0f1e06383a483f302bc66f83ff0a923392057c02f075a029c663813b01f60fdc209840d19c6337466f818f011e07cc7e68cdf03e6029c663806307ee104c671818f0276103466e808f0e56190c017845b075233841e383cf19b2211c60e407d80fa104c67180a7198e0fdc0c78cdf03e603ec09d840d19ba023c70e407d805e0e9429a8f390c9207e460e807d199e02bc6698cdf06d6211c7e88cd8815f00b4202827708c501f60fc8c1d0a6a3ce432486711f4e0ebc09d856f00fa334c057840483f314d4339870d07960f3c6658cdf19c207e466984050af236ca03ec3c900fa337a2abc55700f115be10686330aaf00140fa4535814e331c29a85538302332a29ac0a7198e03ec09b4405814e331c031813b005e14d413b827904ea333c66b8cd1031a0234202906b0dd514e63378c448a6b029c663813b01f600bc010802700e62dec06d926301ba30746658181026e387479c808b000219246648077022a045c1d78f3688c74ca467285570405117e13b802d0a25101634a907d188909ce106862e814f09cc0538ce5021e3324201c28719ae0a0435240a7821e332413980a719a60d3613c8cd704ea1a92053c0a7199e33541658fdc814f09cc062801b014e08346038c1d0ece336a089c36b0a6e1e9c5d240a7a65201941b5840304e6043c664808b0226044409d802f1fee1ae47d380a719ae1dfc66540a781b209fc66881b1014e0d3466d4403821e117c664434d96f6100a139c113022200bc5bd834d04e6336c201c54307590f7e66e8531222909ce2018ce507be009c0108073069a036c06e903f19ae09cc667810f199204ec29b84090809100e201834d207e335c0898111005e2dec14785310aa6336c23183df004e0084039834d01b6037481f8cd704e6333c0878cc902761004202c40508bf05fc665440581163ebc15a904688070f7c013802100e60d3406d80dd207e335c1398ccf00ca043c664808b027600bc016862119c6062c1f08cdd080645fc7fb86b31f4e089c6688f9f056a0c841968f59052a334a1efc027004201cc1a680db01ba40fc66b8273199e01940878cc90116044c088813b005e2dec1ef8cdb1e6e0ebc1e483d119b2337c60e803d041a335466982c90676397c665817f0c3a3c543218ce30e5618846d943dfa07e335c1398ccf07be101467243dfa04200bc087811102260d34013802100e6036c5bd8273199e150483880dd207e335c0328cc9011604ec07d845f0c42338c0c580bd0cc219ec38f86fd07be118e1f08cdc88bf01cc19582c919a90f7e0c5835107be052c2b9856f097a0a3c308846309a50d3681f8cd704e6333c032810f1992022c09d80fb00360fdc8358fc919a21a6c1a68cdb080a339420b841119be338c66e818b207a0d4405e86eb0cc219ec7ed86fd0296420478383df0a6a14e422f4405980e41921a6c69b04e6333c8358fc919a20fdc063903f19ae01940878cc9011604ec209840d082a338c66e8ce50316198437e8405069a3074106906599aa4314669469b821e044c34d8cdb08261034257469b99be09cc667906b1f9233440d883f700ca043c664808b027603ec34d8ce5082e10446718cdd031640f41a880bd0dd619847e2867b1fb61bf429a853902963c1c1ef845f88be15bc832469b83620fdc0878cc90276006c05385370d36306c378818b2102338c1a8909f881e3372840c3f7018e0e7c3aa8c1d075e01fa838d31117fa336a835c1f319bd419e1138cd0a07f043c6649037805a089c352c2f119a109ce35282729fbb01cc0a24273805a080209dcfdd04be00b41008fdd206e3394139813aa07b0ee481e8c1ca06f3f7412f802d20d540867e48cd09fbb333c1348cd104be3f2601682269e7706442a382c919ad3c5603083fd03e61bac32388469e1305046634c8b806244541d48c8b19b9325e0c28f2499170f248b64c55865218442ca4be3830203ec001916524ae40825d7cccf0a9646423dfc18d00c607cc3df8ba90c86191c373866b026e0024008879719ca1fbc66d83fb0eaa48542988bae975307cc5bd884719b20d6c03b83af0772336c2a883a88f7f063403181f30002001c001803b026e3334339866d231a1bc4298875519b6155c672879787fe09cc375465f99ae06260c68cc70312419a32bc073028118ce10687be808f336c1d786330a6214dc66783d9231a338466680470f0518ce66d834b07f60ebc1cf8fdb0e0e1e0a02eccd919b60d2c1fd8067012e0ebc0f98073081e16946728ccb00ba01a407b926320ba418c13c8ccf19a2335c29b81831916485202ec097081e16946728cdb19b201cc5bd8c1d0c6614c429b8ccf231a) (ReplayFast.packedGroup 6 0x11e1698ce5008e336c1e8885b003e0202023c2d319ca011c669904f19be07cc66580a7198e060403183fb001a33841ec92db1fe6336466683b102fa1bac7ed81bd0652333c104826e82fb02343f68cd104122eba006c3fb03020edc22e817d001a4bfa169c04719a6413c66f81f31996029c663818100c60ffc1a68cdb05a633841b8845d1f490b4e66d82d319bd05f61db817c869b0f445ef8cdf25b645b202ec3d10aa2456c1d5404799964b6402e804719c9017666f8ccb00e615e41a68cdb20b23372023c85121e2336466f8ccb07a2336c023905919c6017466e434d882209ec9314349a062338a0bec18108ba05f2194c3fb0762414a169c3d91996416466e80830102031c00f83e0837b0fec0418fa10102031466c801d07620d2c1018531073d064e66d80c7199e06f4666819319ca2ffc60e8dcf010506f6131806703e60fdc063801300e60d246728411082e3374671808f06a240f42858ff70e561bac7d386431fb60e7497d8459056a33842ab90e71839064e131841119ba105c671903d011e07cc1fb8fbf183a00ec285865a8323339420b8ce300ce07cc1fb81b5037a3334668826103262e8c0c7819105a50b366458d0684d7104c13583ac84e707cc141827d050a335c6688ce5031a02343cb426b86ae0d7c0f641fb99aa07ec669813d19bd07ee1358217011a4c2c073806d00c2004c039828903f6083c66a8ccd261e06d41fb8273069a01dc1668cd900b60ca21a6c3f700da004c01a803d19b20ca65798fd119ba100466d4273865e09ca166c3af076a3d5466d8ce30aa242ba139c01300e6192434582f11012495c66441fba6160ad4669836b002601cc6238cd7065e07ec66a82cb059a0b0c66391f317c6463a0fdccd719a2024c98941f998be337c0c3ccd5027b0ad416582c7059a0b0c66387bf19ad04ee106836b0c8e01ea08bccc7031a2eaa089cce107763f0462b8cd70596331c22e818d25fd02ce142854b238502be1ab8ba0814f004c32b407d85863352009c07d19b6004c66480a7080e100409e8ce2814f332c05981f920d602bc0538cc7027603ec0c08fcc816702bc0898ccf00fa336c0538cc7027641ac0598ce50a6e3cfc66b827919a61d3c66f40b3815e044c66780a7198e04ec07d82870502335c668818d056e3c7a057d06b014e331c2a98113199e01f466d827319ae02bc13c827f050e334c6688ce5011a06c429b8c0723d902be0c380a7198e044c667811719aa0ad41398cd700fa336c22e8ce1015e338c031813b00e61bac33086470db602cc19481fb19a64c2419d8c5519c907ee3d3820d03f50ca60898ccf002633240538cc700c604ec0168c1b1f8a33440d6821f22ae33348118229065a3e7466940b3856a14dc0f7839b19ca01ec9848c1d19be02cc6694117814e331c09d80fb022d09ce0538cc70226333c09d80fb056e045e08b81f91c3907ee2028ccc830f02bc6718013030e332208bc0af19c6004c6648117030f023c09ec4a519b9045e08b8cd3018a044c66780a7198e018c09d801b0dd61a5409e8ce5050233441398f9e827b01f466d813b0a6e301c0fd41178226333c03e8cdb014e331c031813b04f609d46728cd10a6e02347d18c44822702bc671811304fa33441428ce5011a04ec13b8cd306d6029c66380630506335c0c686610dfa004c664807d19b612943be8cdc8227004c6648117005e006c0108027005a2dec10082030a8a47f2057c02d0226333c09e82830a26044c66780a7198e063c03e8cdb08ca04ec07d906b1fda0234057413d99ae01f466d80fb014e331c09e8ef10ce61bc43368113199e063c2328063027641ac7f69215264904f60898ccf08be334c1b582b5014e331c0c7802d040a461c1004113814e331c09e82b70226335a09ec07d19b6061c6728537014e331c0c78465027603ec835813d1fd9044e0898cd300fa336c0c38ce50a6e0d342658073056a335419d83291fbe0bb21a6c07d19b6029c66380fb04ea09e46688cd7056e14e477841878226334c13d818703f300b40469066830f41ac0c34113814e331c0c7807d19b6119409d80fb06d6044c6728fcd005a07e2089c36b014e331c0c7807d19b6119409d8537180e044a0fcc08d241233420c3c0a7198e04ec0c7807d19b6119407d8fcc8227442487c83a2802701f466d80a7198e018c09d808b030e07e4667840319a60f3c1b585310226338c23284070cc21bc41d083a3075e004c1a58fc519b2083496d8c1c822701f466d8bfd022633941cb8cd70c420d340399057011607e466780a7198e061c2018cd306d60f3c29887a7199a01f466d813b01f63fb47d7845d041a3384202cff31839100e0898ce503f2333c0538cc7030e022c03e8cdb027603ec8358cdf07f633547768e1d19c60ad415b930919ad0f3e669836b014e331c0c3813b0116018c20186610e4607e466783cf056e335c15a834d02263394039908719c60cac03e8cdb014e331c23281870c22134a201c0a7198e07e466783cf056e335c15a834d0226339403e8cdb00e6101c8438ce2879f01f466d8bfd19a60e5c66b836b022633940538cc7030e022c03e8cdb027603ec01080271fda1194671909d1e5d0e5e81b834d8226100c672411383f2333c0538cc7030e022c03e8cdb0812044c1a6906b00fa336c20481f9199e029c66381870116)) (q (ReplayFast.packedGroup 6 0x4f61fe8cde822715248b840cb99be0e4403e8035199e098c0238c1d041a0dac0398bff03260ee41fd8ce50196334404a828101b601ac66385530f22044a065c035199e011c60e807d041a2ffc67283910326004c0658cd7050e04f42a98cc721a2024c664818b069104f601a8ccf011a0fec0238c1d077201f4131820d06d6044e0308f98819700d466781b1011a0fec0238c1d00fa098c106836b00c2004c03981890dd61a540fa80b3856e3c2201ac07d06d6011c60e80610166097c142827d050633946688cd7011a337c1ff80cb19b60ee40f98ccd036a1b9401a85310b2a164c309857119c633748b18703066e336201ac047183a01f41b580b304be0a14672827d19a2337c0658cdb077207cc6668289006a0ffc0468cd5022617ec8a9856c819700d466f80b301b23f442a88cd9228e0e6201ac0b3050a339403e8cdf04fa3344046828319ae097c065836b008e30741d781f3199a07b401a81fb19b500d61d783ff06d6011c60e81910a62315c09e81b500da011c60e8013006a00f40198cd906fa078a0c8c191038107b603e80b304be09f46688cdf011a07ec66d81f103d907ee2a8826f04d6338a0f6ccd9008e307403e836b016609f4668828319ae0ebc0f98ccd19be0d2c0fd81ed18ad07ee0238c1d00c2004c03985310eaa05047ed8273198d07ce01d820f00f2192c35c829283e3011c60e820f199a06d48b141ed83f6332a09ed1d10cb502ce66f807d008e30745bd813d19b60fec05985310a96153c2a28ce504ce06440e0820f199a33543728fc119d20b2c2ca8cd70586331c30985c7031a338c31b84a119b907061b58047183a03ac01a8007007a00ec3aa8cd9199a1bbc29681b50d7241bc0f0419187f6011c60e83b906d6190c32686e70e1a133a059c13d19b601f41448047183a01cc8c28ccd0076083c075864b0d723eac1018191238501f6669807d19be02cc6678277027b154416640b399be334c03e806f00e607b405983ff07f2339466e827b012e036a059ccd322ba334c0e080b319a209a466f81f3008e307403081f1011a1bac34a8c45056a07b403e806f002601cc09e8cdd012e036c13c824719ad04f666981c1016633441348cdf03e6011c60e8061027a07c60f680b319a206c466a8cd300fa01bc0e080730172197c13c833b01b61694152809719ca08a466e8571185d07b60598cd104d2011c60e8cd519be07cc669807d038201841fb8413081a10546718cdd19ca04f479d818f198d04f62b8808d1c6902ce0238c1d016633541058ccd19be07cc669807d00de01840399063027a1bfc209840d082a0cec66c8ce319ba33946658cd7077e023c13881831e4902ce66f81f319a601f403781c100e633540f6906301660fdc209840d082a33346718cdd19ca06b404791e704e23e9c10e8fc483db335466f81f319a601f403781c1008e3074030807319a2023413486910d2a3e9c0f881ed01b60fdc2098ff719c6087679d91d9198d07b666880970ffa07b466e41f199a202340f98047183a018413d827919ca335c32f879683db152467285710ffd02ce66f8cd300fa01bc03990630dfe10340f6407d80fa336c0238c1d00e6337c0f88cdd0166334404a905d199e1694672916d04e20d3437f820b199902ce66d81c1008e307466f81f119ba41443778fa7043a02cc6678269188a090431b82b50a8e331a059ccdb0382011c60e8cdf03e2337482886e90df601f403980b30efa339210ec1f119ba336c0238c1d19be0ee403e8073043a333c13b91c3016641742b1883b19c908760e08047183a41443748fcb036209a431b85a519ca197c10e82792069091e15b8e3a84830fec0238c1d03e6018466a833b19ae197c15b92150d2a31120f8c07d00e6025c82e8ccf19be336c0238c1d0b4a3394138834d041633340f8829f187a3d620f8c047183a16946728cdf04e20d341058ccd0b4e2dec09e8cd10492338c0f8860f048e3e3492c41f1808e3074138834d0416333409e8cd104921274671413d84ea481203eccdb0382011c60e8b7b04821824306813d065216946728cdf05a6333c0f8930d0522153c2b1855b072e33742078ce304923344500807d0b8d0e5e0238c1d03e641447ed870707c633641c28447263e3382169c22907ee011c60e8271069a082c666823f19a209240d882d2869b011c60e81f307e50ca614f813c8523449c7ca825a827b07042d28ce5008e307466f83b903e64b341fb80610652333c1488ccd19aa0cec6658cd7027a060c8938cd12372191c90a4329808e30741dc83f704e2335419d8ccb19ae060c31b8cdd081e338c3c1861320aa1c2a148d0452319090666d8b7b04824b342d382908483169c11481c107ee011c60e8b7b0b4a339466f860f0482091c6688ccd035e0924169cc2f19c615c484f4291a19e3352075c3b901d5070666f85a519ca0704667853719b614c4148914719ba0f8c7c78cd885230f2466c8531222a1a3c66f426f879233640238c1d0a163c520e0ccdf0a62464466880730b4a339413682772386070466d8047183a0fdc0f983b90492338c2078cdd06a215c413792cd04520a4435386fd0ef909be0238c1d231a333401d8277040606ac62f806116f60a7c13791fb198e335432c919909463322137c9d9136a15a44fd41c184ee0b3466f41bd8382080a0bec2670dd5) (q (ReplayFast.packedGroup 6 0x35846314231898608c22a3c5cf0be514e617d8f6a8a6b0b7c9434513854e44aa288c4bb1d59015e02b8f708a17038497b42d7805e050c16882d706c513c602a83590711134e19c860e826b04d45ce83bb076e0ecc6584135826a134c1e083bd196d134e77983c3195d04d609a8ef4899f48ac768449d8b76170c0da4463824e049428844618506081a22fc88d11c110fe25a837908fe44da206c26904b9101639a8aaa8807162c87043f78b2e31821f9c4df21b10f7e2c5829f04d23daa100c39b04010f3e24584508747046c92843a18972412a1ccc4b9234d0e5e2e5921e87230c1417a81571a350df62fd922886d714142c18f3523650d362e6914c826b04d477d413b85f604ea1a5c11f087d0d260f583691c2e1d8c3fa8760866f15f42c28a20847b43a4255409b813612f478b823c8653161c97542df85be11ec57442df91ce11d447442d3997a497c47c42cd88963d1a159c08d0d450a96155836285270b7416f828303790a462658b5c84fb074c7e9427b83aa1f3a053c471014d09ce1858ff484d3077c0f1858b205d09261ea8384819f105c143862109860674134827b05fa05ec067824904e6024c7ac85cd0212447407c4273850e0674310832b019e0924143819d0c42130c134827b05fa05ec0848093082e128c13a860f0bd609cc2e382c124e9033e261827b05fa05ec6b0827b050e067431084c304d21684067427b850e067483942758c42105c14742738a22012c2d180f884df0fec3af426b83020692134c651064d0926310819d050e3cbc049832709861942123c54b214509062f384db0b3a188a10ec5d11fc908062ee87170e72350a0fec153032e129a04cc099045a34b20fdc363074907e614190ba83ef462c0fb837313ad07de1bc918a83e7222c08f88fc83e30c141898ab083db0f044088fef0c3907068508fa9008906fe2c1857f16a101f617d807c836b0d8c1d441b1861629b20c5c1d303160aca0c9c58b2361064617f81748317464c28f4189805e007c0944187a59623f20bec17d122e2404238890c82fb05f493788f882fb11fc62c413d8b7a171416e413b853e0cfa09acb9d077e32e208bc4230b9e44ec22a846f06d2442a065c4bb023e407205dc587013612f477140b181da3e6a053c41f06f212e421d407d8b16490a039c19d09c5011e2e185bb05b500d603483d52561004e076817c801f217c18988b080170bf41a1400981de434a003c05515e500160028007199e098c1388776800f001405d8047183a001c66b826519a6337c0c3807c800f001405d8006800b00145fe8cdb0026031c9948cdf19ca0fe466e835f04a100160058005199e001e62380a7198e004c06e80c5008e307410082070aa2337c6658cdb026a1d7a002c007002603740048cd3001e0cb481c8007002603740238c1d00ea00d40008004801f001c00580a7198e003c2a980058012334c00380a7198e004c06e80c7008e3074030872b0dd63f0c27886430d2a001403d81f7075e0e6c29883ab19b5003e0538cc7002603740238c1d011a022c0588cd11992118434c4009800e002c0538cc7002603740238c1d1996060434c8cd5056a0cec004808d01163042004c0a7198e004c665818119be03740638047183a01843958fc30c8600f403d9097001e3362003c00b014e331c00980dd018e011c60e8061041a082c6698ccd19aa0cec66f8ccb0302002439586eb0c863f6c423807319b2001c0018e1d03de1d546a08cda8013029c6638ccb030202340458c17001101ce00980dd018e011c60e884700ee33641e1800f877233848818cda8017029c663801301ba031c0238c1d00c2335c0c6800b19a6337c0398ccf056e435c0078ccc80e7002c669807319ae01f60238c1d1f2a333401d801303f2029c6638cdf031a03740309001224e06fc668854f242a191c5d4400b80e6011c60e800b041e083408b8ccd036a333a005c01301ba011c60e80a7198e335c0c6800b2402333a005c073008e3074005803b199a06d400980c50401002e0538cc719ae06340238c1d00c2004c06e8fc300e6335c0538cc70026031404680010016334403e8ccd036e045c06586431f7604ec6748cce82770adc0fa4117802603140238c1d041a080466740cb802603740238075183901f603980a7198e335c0238c1d041e01f466782b70fcd01f6990807380e6333c66f8047002603e40238187183901ce15a80a7198e335c0c6801301ba031c0238c1d00c2480486b820d199a334c66f800f80121cac3758e1d0c861a54001800f108e01dc0fe8cd9077214c48458cda8013004c66f80a7198e03740238c1d011a002466881370dfe3ce466c8649108d004e0098035814e154c663401399be045c0658cdb00fa00d46678263008e3074106836b0026336401e83bf0cb62f8404783de8027045c0658cdb00fa00d46678263008e3074106836b00c20d5c00986eb011e3374039853117c202ce1d78f3080e7032c66d808f19ba103484540138196336c03983a500e6045c0658cdb008e307403e8035199e08341b5840d19ba023c1d4853100262fdc66b4073808e307403e8035199e0ebc09d4013822e01f401a8ccf04c6011c60e820d06d6004c03980b31f5d045e66f813d19c601f401a8ccf04c60dac0238c1d041a029c08b8cd70196336c03783ff07f2339466e80971e5d) (ReplayFast.packedGroup 6 0x7c45354855860a0c2c541484785ca0c6463085a506891bfe37f9258904323b44108898906f09e42d4483589c233dc0ca8b5c905f0754954482d8b9a39321a4c5050ba20d2202fc4c500bd20ae25e84b512dd20960bd805522a9208639b88f087d70fac41083e707c634ba410cec707da34ca1f5cd351db20fac764480f89ba189a3fec00b1dd20d1a3e7c3690ff91f361b4919b1e311f2e515847914511ed635781748f5f45640ba47ab823e22023d1c4df0c511e76151824f0aae49fa3c7c97308ea25b23bec5d31ffd1cc607a80a88e2f464c28f4005800a1df2215c0050855015e002805688c700142314007800a001a336c005173d18b600291248b5b00147854297800a0a5a2d0c00516a9155e0028ad48aa700142d04519800a2bca27dc005256112ce002926a88d7001493a43df800a155a1d0c00520c50d4e002906084ff0014797424f800a3d6206dc00501b500ce002803283c3135c8568df30955077688b80a8825f135c8db412b8eb2443439885ab1c9d028e25c8379014616ac2d69069049d03061d08f7c80db089c904827f0c4901ae23a8aec80d3135c311405f89ae13ea012d2d1028100163e780048047131424b4005800a1e72010c2fd068d001600287aa802f08245b240058966017c036806b000a0bec14f858b069a005c31685531e7a146403485b90b660bac8e282e3236e0c0c18c84cb0cd9005e02f856905f6030400b84c7014a0f7a002c569025e13142638353002e00941c6802303c2008409591c5101e357c6b283ed000901a6036806908d60774619820918690776105820f1ad104be0978717002e0084094802303ba017c2b485a7101e20448e28b89219e357238bc017004204bc094802303ba15a4407846b10224712097c05f0182008400b8811025e3f843de466d8f9648843e6462d80be0bec00b802321f6488a235c06d00d23564618820d1ab511a61c78fe0887f130489a4335841636ba199d28105dd017e3d5856b00bd0c361fd839c80bf0bbc02f40e985fe095205cc57f1ffd028e2c1843e80df160c96a405f8f56017c3d788110965017e3d587cf01462084259811d0242047c1d7806d00d61394412846f0f961ed42e982b9083e1db4371805f09960c34074806f10c236c2037c0770c921a2c3c7806f00d611a405c8407034a3704415833281d3039c074833488d301dc32486470d1620dc1998355830a0692186c06f00d601a46298465193d017e23782b90eda1b8c3b087170ba61e3c272806d00d211a4235805f06660cc40c080ed034a1a2434286470cda01dc3168c7f200a3c641aa918280bf1e3c272806d00d601a402f8303031a20ac16c8c7f0f460c346fe8e7501ce0fec7da482589ca0ebc3e588250f6920ae036806b06060adc16c87a2904b01ac03485d308ea0ae46e28ca30eda1b8c41281811053039c73f81a4904b01b40358069066a0ccc144830310a9208621687cf0042005c41088250f6a04bc23a8d84904b1f3c3e5482188de1f2c25c843c903b112c95248199032390a3f4c5e30bf91f3e2b587aa8a3301b40348c908147207405185631055028e28c806f00da028c3e787e91c86388440cc5371c951fa640e8569243a1fa23e7c01700461f3c40e40a3905e01ac28c806d01460c0c16c88190b1e174440e85690fd220a40f78e170a0a494a051c58f105e174428c806d00d6211c40c82d9106a18844168509104a12cc051881d105e33ac410841f1e41028e417846f08f211d40518821098a13e241ac82f064a20d2423c81d0a321fa40f785690b4a47d48ff482f903a15ac417483b841e322228cc51905dd20462628e92901317442ea89c08ce309fc33847ff9c6617ec71e47fd8992115a2bad1450ae91fd63fa815b02b235523fac00502ae33fa3f6c0bf00fd1f9e1158d08878f0d5c1e583c68f9f15a40f147bf898a115a215c42b085200ca3d3c47508fe27a21ffc3ff08351e5e25a8938897712ec08f8f328f2310441f0477d812a32123bbc08b20811d9e0ca91308a3f14140e9851e8ebf40a42f74757a0620b8a3aac4bd097225aa3a7c4b91d351cd620b85a88e4723144688475118d1c86261817a8e3f023413086ea8e174844479449f8946219424f84508e07074c8a7922e8dff06240f246f388e63d3437983c48dfb160c0e985228df714148d946f18bd2135c31346ef85fe223a374c6270e52132c53441af861606ba372ce471d56082473b42b381da0aca370cabf064d06be19986e11ff104c6017801f026106b60d781ad1cc51b6e06f90a68d6f240408f888e8d4f068475c46a58b860a4a351d1310a2a054a34dcde31ba2377c6ce875718b91a6647d857d11fd1a56306860b06ce14ba31dc63b14ad117e22f89148d23055c75c468f86e6032a339ca6f167d19c62df85b90b8a365a09fc111027d19be0fe84ac8a1705fc28543a18b060e82330c17f138907b601e81ec801b03bc006437181de0dc211ac5810469197e25f90928ae300b42b8465b85fa288a32cc4bb22310f3e26283ce893b16d424e465787f63ef231bc0df23ad05ce14f81728c5f11647c5461382ae3c122a3c5ed0a8d14e62c585388be7130489145a3811233b22d0c09314e50a76034829c8b3b162c757459585f629822c9c58b07dd15e62c48eb08ae7178c695457180364b722b7c58519f9155e2648dc88aa7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164493447238b16467234cc4b51ffd157e6798353254e036a29fc5bf241219c431244498c1a182c224447b896a260a21ac4bd24990d3e211929b16b90bb62668f6481a3034446780d105da0d3c94440d185da17b40688723086a034417688c708f615a4461443581a20bb446385d3119611bc83f83691c5110be2b48a7a81a317542f887630d7a10bc06882ed0bda28d42c0924d0a7e10d4157453f885e0bb406885ed146a17542f887630d7a45d444d442f85da0d3e2ea85f10ec61af423782af023644ea15fc88308ea2212068c53f05da1a643ad85d50be21d8c35e82af057e471c97885ed1872220c2af842f01a2222a15fc5d50be21d8c35e82af225e1d8436382bf25e20d3a3adc5d50be21d8c39784c508de366408d845706d238bc3ad8d4925e21fc6442847b11011d6e97888888d3317b429f85d505da17c43b186bd0eb62b9c5bf8dfb11f212dc92685690d311d6e3f884b10eb514fe176853f107217542f8876d0dc61d8436387630da21af417f8155055a0abc15f81c7069e225c2c68e68912f23ec21a875b8afe49321a7c0430be21d8c3a28507227241fc0e6875b02020d3c84780449073132464287f18baa17c43b186bd0e5e11bc157811b08ae48446068381180d14fe2f682ed2566321446d847911b10bb617688cf05da238445285d50bde1d8436387630d7a0c1429f42ed85da22543f8925511551fc617685f50ec61fc4978887c8fe30bb444a883911961fc49648ba91c5920e6283857d03a620fa29fc5d5055a3dec10492328723473c8df817a85db0bb41c88c8b0a7e17542f787610d8e1d8c2ad889725e220e44454897a5e221e229fc5d50bde1d843b4873f112e156c29f487f90fe235a29fc8d911aa314c46f85af03de0e6c29f42ed87220bb43f8855b0baa17bc3b086c70ec61af44e089c922ea20e445c49c985da0e443f88abb138317542f787630d7a225c8ba88ac8fe3172c1c742ed985e0e444e085690bda0bb424d8e470722156c30a82051cee272454787f093830e442b485ed0992156c2c48b2905da275c72389c1139239dc657cc5f1563428c2d449c18baa17bc3b186bd0ec22704284901115620aba4ebc3910ad2275a55dcabb1125322e2b48390985f071c8974b2987224b1c25887f09393082c1048ca310a23aaa3f8c5d51bf11f361068b28872327243e687f10baa17bc3b186bd055e1b441c888888fe31fc43e685d50afe30bc88647f18f9a17542f787630d7a100c3f89175116d1fc64e487cd080617542f787630da21fc44d84c59896e32323e6c7cd0baa17bc3b1872f0e4e074c62c889a990b0bfc51147cd990a12c43e64c858afa32324e4c8dd0baa15f47ff84b10f9a1cdc4e44c63896a2c4262cc57d1e1a1d842ea84312219315625a924c98a7237c2849010988f22246e588dc988b0d8422740a388fe028a57ac2fb25290ffe07883fe84df039c1374571888a2bd2167c02f0ae104fe167813e8aa705a42a94035809e00d22cec2fb0b3902661448098987b03b49234009830a00223d7cffb0f5d1f362fa87630d7a1cbc28387cd1c5d30362be8e2f181a0da42588456986b11ec4854a238b160d32328ca2307c2035c09986509453035c5144c318b8e0d6c2228b34985f12e447d4c1d88f6243a60dc4bd12d1305e1b48e2e8863141c83f84310c6901ae035847b09022c2a608c46f0a0205f2606cfff0ba617544634ba3897a2e8a603d27912212ffe25e899a829f030c0a74a8f897212d44f0465f891238a432f8b9f06f60f82543cbff151e2a1a5ffc47f08f22a125fec11b087d25ee25c897a97ef12f425c897c97c7174c2ea8a9097c312f44444b2984c641ea57bce0f19f20fb47054a9f8baa174454f4a8f88ea2a3a481c90308fe2ca2538caf714e12ebe25c8bae939f17444e74bdf896a49f25d7c4bd12f125ee25e897a927b15fc49e4baba2ea28725d4c4b509722a1a5d2c2eb067d255625e8954930312f425c898092bf12e44af4955896a25525d1c4b513252e8625c84bd12a52ba625c8ae8952712f449d49cf8ba6175454949c193fe27044d98abb139d2e7e511913a945f161c2bf8a2e973b12fc3374b7b839e401255dc21915752d9698890b10c452bb68c88aec8eaf17a43ab91b4863b0c742cd91da96ab10ac2534b3f896a12e45874b159ea6132c6164af5821a4a92574c4bd126927264e3927313910eb606c83ac852716ec2e185c10b960a4c083814101aa06645744af3818a4402576c20304ee09524b7c1cf255d1e9e3d3896e89b312fc26c84fc95d3143c101804695cb222c0d08912932312d425e899094d313345344ad584ee4662407c5e9063e203a446c88d120d2afe47e847512112ac620e927694e729a47678f6c94df244423f88fa94db0dec27d4a6b8b063a62530c4bf0c1d28ae5958b3b0cba2c5209ec13d037919465ae840f1445053e17e84c3029e1942514c43f23562d72328d0c70ca1288e21184c1140319bc08484ac93f7030c92d49d78bda12624e2c5cd0846171a025c04b08a925be4ef847913c125ae2718197095925762bf858315e9118e26485c108c6114249cccef08a123fe52d874c91a3243c23a8902916346d420b8c608137161c04d488d88ea23ea18bc31701b5219625985c690c312f44ae485f8606404a42ac6bd1bf501ae0358ae48f1f1e3c4b541f190aa) (ReplayFast.packedGroup 6 0x17d464687630dba1652065c0cb198a0342194c6150b390b7e2f68cca82bf16242e5928e819715a4065815f05bd032e0af80cb0c2a03441a58539185610bc2ad80d1065224d2217c0d1069614e461582fb0ab6057c06592390bde1d8c35e86150b12172c15790030afe31641948a6113c10ca614f82050bda0ca21a5c55b02be032c91c85ef0ec61af421784bd069510be4a38934869717bc51e8ffc8197032c23a848108aa10ba065c15f08aa2e842ad8615040a03442f680cb053e14e46158e9f065224c2065c15f08aa2e842ad80cb0ad210f408f837312a1032e1a587630bde1744065895886971af436e834b126245d44a144f78afe253a241c56915d511560af80d108aa15a42ea85ef0ec61af46fd86dd0c2a120c5bd859d1289120e49b8b83126511562f6848108aa15a43c744558baa38020afc56902bd10d607b825c86530bac648415f81a2057c2f68eee82bf11540af83290ab613dc2418a2f086913de2ad84550652057c91f843488ab057c194855b10121e5c2f8876308aa120c31f44558f3a1d32194c6c711561b1c1948c550f950ca636384550652057c91f88af0ab6317c2ea85ef0ec61af41578731083213dc2bf8a5f129e07bc0ae8d1c8d8f495422ac55b101217bc3b18455125e4bc44da445582be161c3cb84548653057c194855b0d8e206c21ac435105617442ea895514fd20ae90985f090371b1c40d87cb096a1b1c64647cb8ab6057c4a587cb097a443240dd25506511f2e2e885d515351b1e0af86c70b0e1f2c0af8483247d1b1e51785870afe28442fa83290ed21bdc0688587103615fc3b086c70ab617546cc811b14be07bc91983030686292422483691555206e0af923e886b10d4241882b249a282221ac94b086a2832194c15f0ab620243cb8fff02be1e742ad88090be21d8c2c485a90b1e24f419489ac8f3b161c4d7463f93aa26a4194893288ab323492689bd090626ea0afc569098a03440af82fb072d057e45288510ab6229439880d1112a17b42c485cb098a1e6c62f82eb09a613f4280879d215e11bc63c922d0bde1d8c35e91a3098a115431f881b13ae057c64582ac912b229406885890b9613143cd84d30f3a17b444a479d95ba1e72452c55b114a13148a18449191e273c08d85c1089e11bc8cf4ab19c8e328c1078eaa914b46bc26280d10bda0bac66985890f362ac46488cd5112b22544518c87114933562d48add1291334e96d91bf08920d1a668c1890ca129fe9268a9b090629fa0f8c0d702a612ba0d8c1b103e20e6c5384ccf8c1a0972666c82b1919251e8ba894695e715a490845958bfe16547a5834b126d16562c389aa87eb12f41fa42278b2a2bcc1134ccb8ad2014a577d0f125720212556c971155a1a9c57741dd81524ad40ee4cc9a3ca323245dc57f1175324e2e78fff190b160c2c389b08c2f185c71f4187830e32324d6c9b3136a26b447c89a88fcb024441d8acf0fc9061e60a8186929316944a44c8386ce19bc0a980d707c109667d88f4504b131e62e0852f088240b23d1cb9d114d155612785550f4527ce4008c830412324a4a4c0f90aad25164a38949170625124e6c9f30e8e27aa4e5cc5f0015157e2c5855e938f27344e580a3138d07160e2806c962f36d458b406f86f201ba5cec89f08f22272238c7a713ea27bc23889e490fb321443e4b1b873623ca532ca6516012c5658a904c826728041f0925901ae04cc2544ae396122c6c1cd8ae2945328a463c8b9c998f182c34a852f012618b216ec5e905ba40c43134cbd9e3a079c3124cb9887e44ec1e9849881d700ec0754cb18b0632c239cc7390ee532de2e985d1165532ce2d58dd68817132c2f940b1881602c2658c58714b9326625c8df490d321a44474ac591ce0de44764a29a1aa28a40f241b1958a0c4c0d84869922e068447148599dd632b41dc8ee690972b9446f48419082212c434847110b1323e2c4852e9917082c6134c898a5a15b263ac3b51cad2dfe63a8b7e98cb319465682f1191d321e2c888a8990b07bc4454c81805e0e2a629c4c9070930e62c4850f0a5d27264e48c5293af30e463f470b8e1648444eb4c29996630a41f68cbe98fb320c1d98c8098eb31d464383c11d0531d61e183bd190131b67448e8507623a2a631c01f0751225645388951a4e22a2629ced32492328a61cce71077239d241dc83b193231f41068e3c907739ac41d8e26985f31f472e83b91cb13036920820b077e395231fc89911de23cc461863f11e92dfe5bf8c889753390c1dc8e4496ff3a141df8e8a96532ca464383b719052ca61dd83c31d0d2aee55d8c8895cf322474483b91d1515365708b37163a11cc57e41fb8a9a07ea55dce85076a3a22543ca3f1df2295253dcc7718f60ec463a45758aea1c9a4b2c0e7034d133e2678965247632824ebc91708ee24324e4c9c919420edc64f49c98776486a4e0d0af22e23f7a430c8611d95259691283b11939258606c8fe690c3328c1da8ed28d3b3914650820b1ce9085634e82148ebb1d7439983770a3616bc89e46f386e61bca208cd9f18d908f61c18127087d078660d8861097a258469c896480d3203c2f484bf09ae01a411e841107c2078401781529307108c1a78359095923e62e990188d23295c34882ae89ef120c27b8f4f1e1d225e5438c8c907312e4631425b812a024412d475b8a12)) (q (ReplayFast.packedGroup 6 0x32c2f48187008e172c90181e10a5e02ac34a41e182be011c0c385ed03ba032c2f483f31dc22bac2fa87610922172c2c492030c2a0c741118293063e0a8431081e110722cfc5478e5b0ba214240e784b51f0218d42198a3683c3011c0c381dd01960c7430a85e907e6172c2c492031dc20a4c18f82a109960782150c4c3094e1f748d484ab0856169402785528527077406591db1bfe163c265815f0bda2bac2fa87630e8a07842ff8839167e1e1c28488f90aee086425a8a4283c3057c2f68aeb0bea1dac3948c8d247e3d9451741dd83ba061a0afc569030e0f940c381e1019617b402382ed0bea1d8c368815f05260c7426392c7101e4b6c17782a10052009c3c58203244e32441818c6f05e50a861bf83830bd2172c11c84b308820a82176c1870bda0bda0f0c2df030f061c2f6856903c2126411341e183c201a406542a18a4a171a0f0c18703c211bc11341e183c20a848048890854315fc49541e18a8e17bc3b186d1030e15a4023834b0a1a078415082ed06d2194421f42a19a2212c4150896283c3061c2c48047019617b40f0834d05270bbc149434b8b1214bc0f08369008e151c2f787690e7e15a41768d11199a2e8c4c884bd1a7211ea176c76d0dc61dac39487690dee1d8c36886bd0afe2ab4176843b08aa2aac348899285db15fc1a582ed159507860c3837f008e15a420e8d11098a151c2f787690e7e1d8c368834f029212f42a38a5703c2259a20ec18706fe011c20e44558eda1b8c3b186d10d7a1a444ce443b8d22262220ec4c5069e05242bf863b11c10d0624c8e2885432adc1b340ab8d5e0bbc055418781960a840c3833d80d225da0c3c187067a15fc2b48ae0830f0cf41508187019617a402383410bea1dac3b687290dc601a42bf8b1114e625f20c3c4b901960a840c3833d00d211520c3cc8d030e16342fa87630ec21b7420e85d3083e3d2c1b4852f0a0618d2150c5ed0542120c21d445588fe11d42bf8b248877151c02382a10be21dac394876312ee10ec886834108aa2bfc2bf8b1114d225f222ac97525e22c1a21dc547054217c44bb910d083a11542b4876b0e5210ea22ac9771d3e15fc4d0443b8afe3a7c4c982ed12e110762bf8e9f13110a862a38047054217c43b08f1108de12fc468928b1b263e0a1a5c57f15810a860c382a10a8e17bc3b686e30ed21cfc3b186d10d7a1634023841d0ad214bc34a850302920d2c22a895f17ee25ec4c087551a7210ea22ad10d068218ec57f434b897217bc3b0910d068218ec1a5841f0c691076150860d008e1074269895f08aa2602269c2a10c1a151c023910d06822bfc22acf931d4110ee3488974883b151c25c83690bde1d8c36e86d1221a10ec7a58341083a0d2c55b84488543061c30a858d15da0a842b4852f093a17b402385690c2a164c61582ef092e4af44308898869742144c642a1830e163430a834b054244042c9434b84ba4ae488043418afe259c74f8ab4830f0d044bb84f7030d0d062c480470b960c04530433d9ffe174c2e889871c622c1219cc0d91f0d0a6e40089f318ed02ae2e086a4808f15a402380ab2421089e5cf913b1c520d6432840ab815613146258046844b307447a40ab8bda14d4023c0cb008e08940554047808e07762f68052808f156c055829f0156032c11280ab0b12172c14d84b109a602ac065804703ba0ce415180830bda0d0424c8f8f044d0ce62c4833d24850a6e14d85cf19910a6e27b910c83bb011c26280ab0b12172c26980cb0156011c0ee834103ba131414d898321e60b64101802d09b2054a0eec33d03b9089e7698ca32492089a023c0ab053e02ac39880cb06720d2c11285ed008e126c09685890a5e43bc42e90f30726151c22a4047819602ac19c834b0b96162430a829b0a5e080c02384bf09a511562f787630dba25dc685894486830d04305852f21de011a1a5c5ed0672032c64785bb01560cec2e585c115aa170c17190f30e6204b422a849b072625dc39682a3010631941138b7f181a24f40c3433986720da405580cb044a25dc1a584f7196a316448c44f78b0e22ea1a5c977030e0d2c27b896f23c9112697c90d509510ce622a8f49249602ac065829b04061124306833905b240c427e445581560cf4224c5cb0b122982112c5a518c102ae2ad80aa8403334421f40ab81564bcc065820105f608942c682fb04ba167400e92b901490a4e647829308910ca639a84e2844b0c641a142018402430c05585ed0449089e5178ccc844b12645cf4201819601a405585470bde1d8478887630d7a162486185f3099616a42c7923708aa29345318201146507762c4834c815702ac06585ed00a60c6400540ab865202aa099d29f20620b62055c5890bda04cc065849b0c2a08940ee8227063a318431c91af0156080c00f883b10b604d449989d30a2227520eec1dd044f2b3c35a8f8082671e3c2c482270a5e143c09982fb1d4504ce11380cb0a5e143c112850d0b8201a425f879d0266077495c801b00fe1b1a3cec4bf1905089e113878f85fa057a113c58924961e3c17d822704a91e3e92580cb0bda46bc3c7831d18c2203c1108203092e4b6c3f289488f1f46bc6cd858924964ae404282250d8f17b424b8acf0d6a35ec6218d67041e40344dc463f898a312a2cac4bd0fe111568ba88a8887b17b42b48534885f0f4c280434b95d2) (ReplayFast.packedGroup 6 0x11441768128883b227c44e88a306ba2262202c1d5136904f62f285c9027a0b621fbc37911350b760ea81d3112500b601682a705b90f967ea87b4874717042e2926680df12e4037435d86ea101437d434d88321c9219ec4b5097228da192ce511ca60ee453d422384462a3a182cb8f16b62e2c3f18b8c85eb12e455942ed94da16b215ec2a100ad0ace0839264854300c46b84291855e0e8c17a426d8bda095c14f834d0161095e28b821b83be017a0e6d195008506be2c18043038e0bb2058c04300d3071c9714043843602c4023804321c61df4023805f0162086c02190e300d2095c6888b23130a2cbc7b683031ffe1b3465b4069957a30fc56340438162011c0d7804304da2ebc25e8069133607347fc426d8086086c3be821b1a2202c40238069165d010e0218047016212f410d8be31ffd010e0d78043008e02c45f040438162011c4ab898517c6139410d8fd3060a3c8c939874d1ece010c1ae80ed0d92481c15e421b808e02c42bf891c839b1d8478887630da2295c7c18149052106be02f804711ba02c61f280b1035e07340348ba3044e11bc2fa8f810ec6046c39782a0839b06bc2c18f6706f6046c1b4843e835f02c41f2833d07ca160c7b180b1191a01a43d340b18b06017c058821b07ee2ecc84884bd039a10740d78e3920fd06be4d087df0b9e36b418581af131248841928f7b030a134413682b28437017c058821b097a306c4b385cf083a41fa10dc5831a22388c7ff40b18b0610cc7b183f7176612f425c8bf713021f543eb85cf1b5a0c2c0d7821b24420c947bd8185016110ce2c1895f1a2225a455c848315b5107625e836906ea107486f8bfd201910762118e29087e1e4c237811b10de25b21fbc5831ec6344423f43e580be03421bdcfff0b56375217bc3750a450a8660b843e852712e425e8882850723ec1b988ec84e30dd45624241838614fa11ec4c11305087620786fe83c312fc28041178982045a0a7c0ef192d028e18c8756806b0dec01a405f8146017c0a78c6106321694005414f8146017c2f6814f0b160a7c86d865b047a0c6c336414f8146087402f879b0b320bf42f6814f03c10876051805f043a0c6c3cd82fd0bda09042f383f303c1090605189cf00be130c10e831b06061e6c17e8f850292090426f901f08d5090677b8622843b1e6c2f6823d0c4a16cc17e814f098615520f0c2eb08d501962408e9e80bf017c051806503bb0c6480940658bda3bbc02fc0a3008e017c03281dd07ee296c0f08797176630544d941e194b63d8a0eec0a300ca0c64378406580ca017c0238293190a1e5c5d9924d134901963cd80a30bda0904032805f112607547e7821d13fd019602f804700ca17548fc8863119d01963cd80a30bda090402f81d30f360a84032827b0ec617bc2378c490e6e4a22032c0a30bda011c03282eb0c7e0a0a032c31b0f3615b403285990c42093c27f82eb03b901961d7846106361e6c0f087310676093c7108df71a12392c72284db00ca09c404480e5192e39220f0cb4d05d628d40f042a18bda028c15085a505d60d12150c62909b613741278b4d1749017e051804700be0a841fb8a5b139a438c52d8fff0c021744362917514b10a86023805f21c60a84642924d137d0a8602390e30542175450791f90b0e3f4a150c04714b6438c7ff405f814601a42f680a30f36017c120c2410d9a165c18d82eb0b41017e02380a300be2a4c20e83e480bf2a7c15088b7039e1d7c237805e85432ebc17b82a1086622345bd4433948a18f451c43e5927627ac31e89e285ef255c544863d15210a864a68979130a11d45bd40a3808e10cc15083e501460bdc0df8f6313ee281425a8f67191a3d0408d834b88de1f3a17bcb4121920d2a051c2a10866011c22a82f703a606fc0518507120620fa051cb4b01462c7a1f2c2a108f50d2e0df847885430f941a582a088ff4a4c7ff43e585420f9423f8433052625044f38a050907047c8de8e6688ff10cc150834b008e06fc4cd8bff07ca38c458c447b88661154150807d052625044f3851113ed11e661f8b2e88ab10cc023892088772ddc5f6820f179110ce1508173042e3fe43b186d110be0bca20ec4c50846197c6688a2904010f9617d8a22869f245423c890a869b0bac010434b898e1ecc2c5901309fa196c13f90888543011c1a582a119622ecc7b189b885db32cc7ff42a186960bb4023834d25064aac15089ae869b4a0c7fc87630e5e4aac40889a9250a26d2176c34b008e0a4c176434b808e248402388b71ff21d8c35e804722ea228219fd0eb05590bde4f380a313ed0bb66428ff90ec60bb494189ab09721d32176c9e30972324a167c5a710590a8625a8c928527160c7b142839c8e12242b6423d85fa2e92111d2ed17bd078619f84610dca0f6464841dd87b23244103824705062d3419f41d7a38e075435a41ad85560d920c3c093012e12aa0afc2fd2405011e2ad8046819714645aa40478ad2011a055c37f07061e9425982cf0c5a2712023c0cb03ba057c0c380470bda162405582ff0806185457681ad09360bbc2c991cf15d6362495e8898835b100c57584030c2a0bfc11485890bd20ad428b8aed09364b6c1778ca3257a391c73b803b00da06b474b81d70d263e7a055c0cb030e07742f480ab0e1e0b3c3d2823d0c5a331c4e2837f096502ae2f681dd0b12))) (q (q (ReplayFast.packedGroup 6 0x13c1ea83e71ce60d6425283871bc2112c0bf8d6b02b619ec73d43d1815e067c0fd8e711bfa0c1e68b8c7f1cea18b41e880f90d120a2431b8643060e0cf628583e71bc212947394307811239d41fd806701ba13b41f383f11ce612946f0815902fe068c39583071e45067e0fd8e71015e18b473a80dd01e603d463f82f51cde067c0758077007235ac1e9833c833f39d405781fb1ce20bd473783fb0c5a0374321864b0c9a1ae4386841b09ca37f407a8e6501e639d41fd80670c5a03741e985411cda1a4c73d819f1ce613c429680470ace319a0cfc26700ce441c0cf8843104214b464846938c4227ea2a0c303065e30f41a2881e85eb03cc63f8e710c5a037401e80770c86191c73a8dfd01ea39941fd806701ba2f441f18e73094a3784045817f187a004c38f8e6d1cf6150473041fb815e031c5e883cd03f642ba057c0af1cea39e42758dfc84c30f4c82f40af9cf202bc738826105ea345a33dc3ed0cf50bd617a8e7507ce0fb4739867b9cde0d643c843d18c5a0f4217ace7b05ea399407b8c7f1bfa18b473a87830e0e0f46323863685eb02240338e7507fa18b406e826707fe1c143958777031e0bd2130c0af1ce239e41308e731cea39e41f18e6f1ce6023c6fe80f51cca019c73a862d07a2053c73043d180aa03d40798e7507a203ac1228bb081d731fc64880eb1c410f46326870d07a1098673a83fd0c5a0374130841a87a318b473a83fd01ba106a130cdfd01e631fc73a862d01ba002407a8e65018e099c1308e7b1cc20f840189208815f0f440578e7306be19ec68b80f50d2519ee73c83d1015e39cc1af867b18fe03dc349ce6504ce1e4473d467b9cea0ff431680dd219619ea348c1591bc119ee3168636815f39d40578e6501ea196e1f38d16815f39d41338e7b015e46b21e8ce751cf20ff41e88d1701e603d4732865b18fe37f473a862d01ba002603087070e0a191c004800100ed196e3168d451ce90f466fe80891cea39e432d800907a2197e1f38e7287a3018463f83d11e61196e3168e7501ba190c1f683e71cde39cc79883cb23ae31fa316ce75018e0ebc3168e77077a0edc737909b1ce118b631680c70cb6440c737465b9cea0efc63f863f81e618f61f68d168c773cc4737863587c639ca316ce7513ae39c41d88e6f01e6183468b45418ce212842a0909c8c1b39d406383e723d639ca170c04f07ce39cc1ac82e1070e112c6b542e187120b842968e208bb305642528de0867b112c30642f59bc21abc6d842f38bc23f7c85d862484471c144364217842e088c1798a8f046a20e2111c4b112ee387c5ef821703aa218c41c4217842e0bd4111876285eb3a342f885d3097212d458142238d7a3a3415681c7008e088a179c4b505e9085e19e897709624502074c6010db23f4c0e38f2305e60a2410b80e8829f09840a7450f90b2176428746299d163adc1068cbe8c331eac473460d8a5a0e1219ac3351075102601c907682b7056c07f808b00ce102413380bd0cf6052a074c58b01d1176e04690be8a2b145476045d987860eec77245bb96522b9a2d7c1c7008d0aee2ed82bb0d963dba139cebb04e516062c086188173174405c4235851a08d228ec505055a1b0439985830a3908d60e78235210645d22d5cc2f249e0f0c1db8c768b4331c471b83bb1c79167600c87ec8a2715fc7a944fb8dc61b1436c8690888b2c041858aae849703f4125442599ce0adc68b44058ebe229a1f7c0e700f50dee4f7847713e90d2e2b48589069614bc87885a886973ca42d442bd95f22c042c88afc83ff019c04784010dd505ee0bd817702124472097c9a7216e073c50e412787ae4b6a01ac5930bd600d208bc05b00aa0fba01ac4030a2e296c01a81270a2e07fc15e84b521d6045c097901a857b0dec1a58c8c83ff3d8c20241278a2e296c84840358a2e00d417f812594b60b74848403583fe11142e685930bda145c09282ef0a2600d4093844b06d2046c2b1838906ae27244ae8f6325de276201ac1271e5a020405f8034824b04942e682bc83ff164c28b85ed0b3a07fc02f83a38806077a0ffc4c9089e109409385cd05de0e8c0ff8a1b09f51676237811b1f01166602f908903bd0af602f8cfb0579164e13680d08aef1e3413945558e2e48ba2a9c20b0412327c8788ea68a7f07548604219843222f211fc23f03bd146606280c3064114561dc8ebe80d701ac4ee4507807a01dc96980e71c05050e0a181450036030c7964335866a141c28a820913e61174627451598ee117462645079002083c1068da686c70d8c5b243358a0e11746d4833518a1144687a89048a1f32a41db8caa886b162c21a450d8036320221acfb1086a020a119cd3d1cb208cc75a450793e638da281c46121463d8226fc3ab0752031c6a944dd9a62309c1dc8d3489b742bc8b8862289a31c2c24c84d10312134e1d48ed289a31c2c24c8e1111c6243458d8ae485530aa428a44a7a59e22f21d1c5bd0745012e03f8f270095026e4b9809b1461126e1d591711b45026e146809a89071fd46ec87f519ea352a066c0cd252e3d8223fc6b71f221dea23dc6f90ef10dfe2f485cb0a4a0dfa1b0d0af222a0ea41b084a688f31794652446b8bb2413481d8d388883108c2e690bd22f90dfe1c1844106fe219222ac5851f6d114689e85af1ba910ce0e9840485db171415382a91272) (ReplayFast.packedGroup 6 0x11a2008c00302aa13940fd8e6f002231fc6fe8e7501c2037e06f86370206192473c868b06a903862638501236e34644eb40119bfa39d400181fb1cde038400381111cee055427284ff01d639c41db83fb00221d446d84011830209ac22e80110d0903ae1e590aa81c303846fe40dd8a1637f203dc69f0eb1000e73a81591cee043406e8e6f02b239dc73a814f075e001c6fe800307961d447388db108ba0fec0c080110e0a0dc2008c6e70cd60e740088138800737f406e8e6f00b2000c0c9807b1a2d000e63f8e751bfa03ac73c814f075e040c0018d1682070f4431b400382aa31fc0ac8e771cea053c1d781651bc205fc85086890d0e191c33b861d0006052a075c0eb020636c408380dd254a39ba081c1591cee116c0b78e7480f703ac6788691110d00263c1818501de1c1c38480090c8e1a2c31b807b2372259468b828b1c423f5c73240dd82b239dc73a800701ba39e46fe81031b621d4463f815b03d9040e077819f1bc2040c0ad8aa8833f05b40b2863c82df139c48240dd9bfa0da40ac8e771cea053c075800717a213bc0b78db103361d4463f83db25a6104c32484e30d2e1a2c1f18f2b01ba39cc4208de106be4454250850b0a86345c02884b28327001c85c416f82de03ec63f416f9cea056473b84ef01de4b4c324868b04d6056e0aa816c8027001c00982651cf609fc73641599cea05640ad416d800e0fb485c8d1682b3064c73780eb000e0fb468b816d02ca05bc0ac849483270f4c0a7415b81d604b20acc1932129053e0a780eb05a639da0a7c49301d739d40758e77029e056c47581591ce2067c1ab8e7501d639dc0a784e7215239e20cfce75029e056431d8e7082b7001c1de83c31cde31fc02c807e82b303ac73b8e75076e053c08a88e8829f03ac71480eb1cee39d41e48e711bfa13bc08a8904828b18dc324868b028a116473c8dfd09de0cf20a2c6370c921c740868484827f0ff42739076822b116422e8e79206636c2086c4ef1bf903ae0758e7481f7001c7ec40eb889639bc02bc00707da345c02890b91bfa05540b28de100ae3cb463f405782fe03bc96986430c9219d434581a509d639e48198056819f04b4094810d089d0286083881c808339dc01fcfa11cde39d41f68fb11a2d00361f18e74800f00fc68b80f318fe03d473280071cf237f473a862d00823984006824519223eb41f7404180c202340a7400d801a03140e18220807f39d41f6860d1cdd001e006862d1cea37f405780071cde00fc63f8507007a190c33a80eb1bc201041f68e950142345a020c0cf1a2e37f40758de102ae35ac028800d0216010409440eb800e39bc73a80dd894a18d2067c0071cde37f473a85d90c6901060038e6f1cea18fc0208de102aa001c737800d1bfa02bc3168e7518fe141c01e83ed0c863a5468b8675014303d4732832f1cda04fc02bc14b020636c2020c0071cde00346fe80af0b7e17143168e7501ba03145e8803f18fe018428383ed0c8e345c07a80a11cca06a42528e611ce60fe438f403f800e067c7374007801a37f4057862d1cea03740038c7f01ee03cc0278e651a2e02240208e771a320f54738806707f603ac07d81111ad600fc02b809d0c9e15043958e6d04ce033c73d411187aa46fa07dcdfd000e31fc02780f31a2e010473b80eb07aa03dc732800d0c5a39d406e80c3018a03ec09f87671b62378432a82e081f739946fe8e6d068a416a075c15502b205746f08d6b089633c2020c00718fe03cc68b8dfd1cea01042ec865e8083001c63f80f31a2e39d407580bf008103ae73a8dfd001a02bc277800718fe03cc68b80f71cca015c60f40bf87ce0d6473940af83060604736813f1b6101060798d17001a16fc2e280bf17a2010401f8e211ad6042c14e40079bfa39d406380af1b62001c73b80eb1a8239c2075c45d04dd001e6fe80af1b6206040388061001a39d406e8d191ce20fec18380f500aa399407586470e3e39840e180fb011e022c7398de1022a001a07dc00d00e237f468c8e71060e03d47328061015e36c40c08e7507f6037402a80eb0c8e1c7c73080fb0ce239b2075c071001a39d407581b922c103ee0388dfd1a3239c418380f51cca39d41fd80610c5a30f432180eb07a614b441040af801a04448184057801a16fc2e280c517a208a411681a91cc1003617a8e6f02b639dc07d8c7f07e2345c6fe8e7509de03d47328061015e18b406e80c3017e2f4420d8e7107f6088c73d826707fe003483b87051b62000401c803b187a1cac0a28d6b1c4239b40bf810705aa37841ad84a300ad088e73a841b1ce20fec1f88d1702b639dc07d8c7f1bfa03d473280af0c5a031c33d861d0002088c736862103c201ca111c061187a088a33dce75083639c41fd815b1cee03ec63f8dfd0c9a1c34436441b85ea39bc0638d4085eb056c73b80fb18fe0fc468b8dfd1cea13bc07a8e65015e18b417a85070c9a1c341ff83e31cf639cc1af854921610fc66fe80fb18fe00dc0ad8e77015e18b473a84ef0c3a0f46324868b067903ee73a80f31a2e03ec1e3c3ed1cdd03ee07d83c71ce103ee0798d171bfa056c73b80af1cea0f9c73984a51bc205640bf83d1029603ec08190311b610f4633e870d06e1067e07981fb1a2d056e0cf8d1702b639bc0fdc3ed1ce9056e1e88dfd01ee39940cf8d171cea07ec73880af01ba)) (q (ReplayFast.packedGroup 6 0x442ad8589257216a414291c28023159c035855b124a15a408785cb0b122984070811500461d3c0088ae314ca02fc08380ed073615fc077813081db16442bf80ed05f611147c440ed9462073c25d40118ace156c035892501c203b4087874f0ad20454082857f002104c63a791c1002338c40708b211612004458e4105963a153434740ed8ace043c035874f0ab624942b48afd057a14242bf87390a75008e011856900d6159c47940238b961624530806b021e159c2b4855b124a0454011839b14ca02fc59b84bd0afe03bc5258b370b2203b2077c2fb158613ec300402380d6159c49680230ace01ac49440238ace156c035892501c215a425f83610222043c2e5858914c214242c8853b0e821be409882fb044e11bc10082ef06d214b457784490046390c0018ed71c1a327c1e290f309aa154c14780ef0a2a04146e041318ab601ac2b3892501c214242c8853b0e7e1e2439d8745097e04448e08b14822b03844cf89731346262c69c873b0dba1d145c1851312fe0f74205846a8223159c2b48423092e0782087caa7021b159c665406b954e0b7c2b4855b021a011c0e385ed021e135c2a3875f205601aa087c4bf021a15a42f68ac8821b108c0868cd1265504362968046820f2bf41cd8b36804715a42b380228207156c83c8615252d040630c81f307364aea07dcafd1462276c076c5090b0103ae17783ea81cb175c8dd40e18bae177459c402389fe008c27e40df917e223a06ec035008502fe49289ef0736276a059c20b103102be8fc89a503aa26fa052d01b13fa073c52e400985ba0022042d1cf02f501560d091cb0bea0c0c374876a80a307bc0014049a59a3ecc1d040458b4e4252020c1b3194d004e00980451619004e0208adf0026158458789e106ea1552022c567002501062b580139626085c91e8fff0ba62c0a008c7391a7100361e48f8e801322dc0e788a0800f26dc50184a72551000e6fe8007001a061473a80e501de13ac68b80111cde44040aa81a50d12000c73a80e51a2e00447378007220201547f082ff00260024739835700a20e2426483968007004c0728d171ce2000c8e789d68007002473983510c8e3f6c73a80ef000635ac186804115f631fa009ce75001239cc8d680491ce20ebc0728d17001a39d42758185000635ac00383cb18fe004c0224049875e039468b800d1cea06140048e73000e0d440088e6f07a639dc22c830d0dda1a2c00990a08083003422c8040808b00e4414400d801239cc00683f91ce9004e0aa9100801b003473b80031ad639d42778013081231fa009ce75001239cc8d683d701ca0212006ce79001a012400980e5010a275a01fc77f187a1aca009c0031ad639e401f8c7f0072039c03b86430cd6191c02280091ce60034738840100ce023c0728d1700aa02946d880fd030204dc3958013033a0c4473640a59cf201140728d1700aa024402488e9001a39c40048e7308020d440018d6b007e31fc01c80e700ee190c373839f0bba191c033846f011e001c5e8819b002605fc05781831bc239b4087915904fe0b5473d835b0a6600cc0d5862b020216c4210401381220024739840100ce023c003872b04be004c06d8e65082e39ec2ed91771cc102168e78d1680930f4c022ce6f00230024008400d801239cc68c800d1cdd00260018d6b1bfa00240428d168013011463f8a071856002400184a509860642022ce75009239bc0048dfd000635ac96986430cea12943098de0801337f473a80ef009239bc73c818509d601140d28155185631fc1df8008808b012473786890c8e4b4c63f803f008901260018d6b009203ac68b4049808a0f4c02a8007014a43941ac8387259213c2022c00301da345c06f8049008a02cc73783cb01b902ce07d80ed1a2e037c0248007014901160768d1701be012400380a5020639e473b8e7108b2037c0018d6b017e378407f8155008a39bc73a80b301c1037e08180df1cf1040e0018d6b21aa39bc05f8de101da345c73b8103009231fc1e086611bf9040e86a8e6f01da345c00380a501f705546fe80031ad639dc05f8de101fe05fc0e08e74817f02fc73a8e7709ce03ec6fe818501de0694346870d01661e0a07dc0ed1a2e037c0aa8c2a81db000c6b580eb810a37f2072c0031ad602160ae808481bf39dc0018d6b18fe00e409f8e7481bb0d6442740b3876e02cc73840859cea0f1c73a865f01ba02cc0428e771cea37f427780df18fe0f2c79840dd810a39dc73a8e711bfa0f9c73980e509de0dc4384868b034a142c0c28de1017f129473c40859cea0f1c05f800707aa021205fce75000635ac63f80bf0c6e190c32683e70cea1c3473980dd1cf212946f086131bf903763c18dfc817f39d44eb80b30cbd015e076906c808b18bc332804480a30f9c1c380551a2d004631a8e74800700440018e6f02da39d2001ce75017e39c4075810700a239dc1db80590022000c27280fb18fe015c0818d171ce618dc1c686490d161c742968043090e116473c84a501ba3782083c0110261040e02b865a81d710b473880eb18fe014473b83b700ae051468b40eb9ce2014473b83b7022a03861eb88e8817f39d402b8d1707ce379c7394057800e004485c405180a239d402b8e6f0896015c7378011000e440459a80bf1a2d01460018011091204b2008cbd10006004468b800700a2) (q (ReplayFast.packedGroup 6 0x44ec2fc80ce8317007c04084c9026a05be2b383848277062c29888e9075204ec26484c705a60bf47b9885125b6473c0a7816f01023c04230801d18da07bc10f8acf1415062e2b3853111d20ea409d8c53026904ee17e8e1f072204d41c290fd2275008e0c5856b0046078471482d2804704ec08285670316008c0e98d851c8e38a40c8cc5b22d104ee08285671ee6232c0c8813a8317159c0c5856b11da1fa47c7813b2452241c0ef839b0012390a0c5c13b0a0a0da401182af03161b04399851b0a2e48a464241b3957631f41e083bb1d0104ee2b385fd0b7a078410a822300461fa409d822908aa27e40d99234844712c4227821682771fa409d9229136504ee0f080230fd2088c0e982b10d821ccc3938b430fd23cac493822303a6008c7a8878505621b0c38986c10e661c9c112865d042a1fa47fa8303027638a451d42258fd22cc2111c21503c2008c3f48e290e2a28aa10ac1e100461fa41b492290ad6159c10a81df044629645238a2d1366074c23b8e468447159c1b480230fd2088c914856703be1fa401181e106d208542b581cf248a23b472384771655088e92289f8842b2cec9228a50840315ac1c241b38b06161c2b38a588047008c3f4856b0ace06ae45188ef021e246a0c8c7e91ee60642011c0230fd23dcc082819183de000c2308c5f0689008e2b3856b023617f42de87e91ee6008c1e781ab119a231c465835d0171008e2b38f7300462a242b58a790fd22a2c542835d002608e410089528047159c2b58f73070a231c2b3856b00463dcc461811f0366255c11c8191153106ce23983771d95008e2fe811b0b7a1fa47958f73152e2a8c2b5856715062a840d98023151906ce4e181d3079e0d740d942019ee6047c46241fb839e291209bc201026e2bcc603413783f604dc237857f1d1e08e40214201826e08042e98e068403242c100886303a62e72100c57d040204dc2378f4106d2444c3df4201826e4a2421e888d0afa17b40be846f1ffe174c47b8d4d04720afa0fdc34f251230d440880b883d712e45854137826e07ec0f58011111907ae0fd8aa711a23fe43b187450b9e17b429a928920fe0fa42898563157d04de0fd8aa708de44ec714811b026e40344908381044904de2378e2906d244ec08d85ff0b2607ac10a92ef040207ec21187a508de30d459888e908c604da10ac5d31b3108062ca81fb154e11bc100913b1c52046c1c082150086071c6c7421581622ffa100c1fb040200445d7420183f62a9c2ff804317ee26040e38d0083f7085c237913b1c52046c1b49211069e0e049778c0683db155c06d88370c49070e43d88ad034222d20e0c6ab061e483410482ba8357159c54c81ab036506e665f91bf022906ce2c185230a3a0dd454d856514f906be2c581de8357074c4de41a99fe20aba0cfd21907c104de26285cd0bd604da098c0b9026212fc2b088b905ba22cc28b81df0ac2067c0d2d0af09f9067e1cd85010bf6390a098c1310327131490b41318b920e3c08280b903a6145c1c28375025a04c46bf8d5f0bf63c046c68c3b0786362a098c56101720dd42aa81f2817323c405c88ed0e6e041205cc56702622084479855b017223ba098c1310962064c0089143042e100c17e88af11aa08d4082419391e623b497681048263220447988210ab623bc2e885f125e21d8a094c059031204a487e85252541041606e81050356228425a889f0ac2064c45140dd820a037425c889a81bb06ac45081050bfe229c06e834911450376098889b114e04142ff81ab114242440e380dc826312e4082c131020a226c0cf88a708ea2272082c1ab1142067c4538105114e06ac0d788a0826322740d588a10b0604c444d83f708a104c60d281b30b9204c408d81ab114206e445181a924f616f42e284030ad606d400481df22de22620dcc561036506960d281b3914e06ac45085831fa6071c02180090806226c1fb915e833f06ac4508561033e228a0d2c1ab114206942b088a2826306ac09888a0835700442b387a3114e06ac45385af080906ae2e9889c8353122c246841c8327145c25884b9097a226c43c842309160f3c714811b06d2450444980091cfa064a0d2c879097a067e1b5856b1131015e0c180568327161429f419186e60d320c3c58707e906160f48c0c812b02543f240cb830e032a0bfc2ff0abd05be428800a82db2bc45808973155e0684139415b8b2205420accb451539019610b80650025053e7808434828b1184001413f888e0e1209ccba918e504de17685c68263160c7b34125838e010a08acd830bf63652088c1d3051a09ec10a410f86ea1bf2077c6b70162471a070c48d01c215a448f8107021e123407080ef091226547e9410f81c212342c18569123d042e2bf892881df12340708569123e160c20180ee820f074c45340ef891212340708569094e190448b40e18ad203bc48380e1123a15fc3a340ef81c211bc07785f4820b100c09240ef94d61d8a076c03512250386244856901bf24442c18f63113d033e8d090fc80d74bcc237806b22760e041c185cd0252042c06785e10a4a30c2067c38100221c2a035c46f08ae113c06785c10b124732011c4b91a6e369437d4011954e172c2ad80110ace04442b484bf06c2285c087806b09fa136401184d504ee0d4c3988ad524c623cc06f84dc804712fc27e84d509b2) (ReplayFast.packedGroup 6 0x12d42c181071fa5022e0e788a68113229c0448583123e004448b8611065a332c4348273121902261858a19117a022c25c80890b9a2402045c30b0c0203a427d888e8113162c25a84bd122e1bbc5304087917a160c10c823b0f8d0006043800122521d8c2f885d3011602343f9808910a5021e00091290ec6021a044c1d31a75021e2ad8e170f89012609685cd21fd000600080870f4100060568567000207540e787fa800302b405a8561010e077c056808f011202343e280011a0a343c8c88d031e3a345429b8d0d0ad6451a000c08703be00040af808f011a18e407a80f31c564644712879f00923252079c087000218e407940f58ad602b2079c4f1228e08043d640b58ace02b2043c0010f3202d4056808701e603d4435912d229103d655387ba81e7021c045808901e62a9c0c3801281e702d40458089030e2132043c08701e902d6079800101ea058405a87d90db215da0b0c08b011a058433f8fe9226503d60af87a881e702b4000815f0116022407987d3104e447c36b86830cb2208c8a4811b097a058a079c08b011a44cc3698f5b01e600443dd40f38f8248bc3fb8229015a15ac09840b58002057c045808d22661f4a056c0010fc2057c418824510ce021e6e681608003000440986a8800300040568815010e057c4188089002221c40e88802815b000442b8001223e1b4c3888fe9015a212425c8b830ee620f42c1856910e102b6000808702aa1bbc5114087898600040aa8087102a1bbc433808b011a12d48888583228621c2043c0010116023469d81cf100500060af822d0001012607a8048800302b4000822701160234043913306161b4436f83310f3e0a343d04087811602340438816815b089c403808b011a34ec0e787ea810f1b3c4024001844e17242f08001243202b405a8cf71aa232f404381ad07c1021e18f808701b60ad4045808d0b46379407980f505920b1c34d40b5815a0004113808b011a02d42d18165094237947d88c5d1ec2168c2cd9025011a022c6f18ded0b9215848cc91151bbe37a4106856b077222620b2c0ad044e000405a862124321784261836709421724045808d0b8e05941608de482cb02340458def055607e46ef85730f8a445429b8de8816b178465e40ad8bc2089c65e8001015a129490c85e10b9202240468cf71aa206541908d1f05820d941f040ada43217240b4816b02ca183c05a81e5042d000611385c902aa02b4000808f011a096c135826f02d205ac0b281950c1e02d410b842d07ca079c6dc8d7704ce3812137c2270bc2022c047808d04dd09ae11385e10116023c046826b04df32f46f5426b9ec233dc113825b0b9205540568001011e02340b4816b02ca065c30780b51e3a085c6bb8e05085a0f946dc82679d3a13b4903425b8bc2023c044808d197a3482116c4c72282022404687a1223e1b54356856f00221f020afc15f04b608b40af825b0046122c3d8422d845a1e6417e84b9016a4a8a12dc15f048b0914439913922421d2a122c01110e108e61be8022845b022c04481879b9a19620afc08b01121eec0af911f0daa1b5c3808683045a1f8425b865902c602d4424811b087e061c2e684c11e7a20520c3c369011e061a116d11f0daa1d241168871227221ca116c2fd0b9608b20afc15f0112023488f86d50d5a15bc2b387c0845b482c901415fa41617240af8799045a13046e387a0845b12dc04580890d02047c3d8422789864502076c0ed118e160c2ea869901da160c7b189e881db160c3a3822701620d2407642278b06085c9268896844b0c5418b4223853e162c336421fa166078a100c32514f60efc63a41e18c12078c12d41b9899e02e20d4c9d1127e06844fa40b39d4e3afc1978e0c808302cc02041858406461461c40fb876e0e4a071c0fb124901ae5c8860e804715842b58f7300463ec403581e1065a4b6c0408f01072a0b4c05c801d040a31b407185390ace002472a83ed1a25038e4288fb100e206e469f8e5d1d6e386c0ae80e28047159c03582010ad6008c2fc8f730b9202e409a82a5075101ae113806b0846478a035c22700d614a4416406b9ee601ac11381a90aca06120d4cf7300d642640d4406b8ac2049c10f82271ee601ac17e84c90f5e041400682cf0669087e10f82270a5620b210fc3a3044d07ee09a80b8836717242f08362835f04b40bdcfb102f506a62b0820480d704142b0806a8277396472a83b11cb901ae2b5806a825314ac0d7406b9ee623a40fd88c70bbe07bc11181a9025201ac26f8f8f16fd01ae7b988c703f6177c0f78223035204a4474806b036646fc10f4129918e140c112406b82763dcc4638223055e1b0439f873303f6177c0f781a906d2147c483806b0a06243c3ad890a80d7008c96d8f73118e23a4094806b18660eec6b7406b825a113403582258626243a094c5c9025235d2111c1fb1ee6231c0f7813b110a046c08f88f7044608941d48f8f23c108967b988c711d216ec2818461121e0c4c2874223a5b6108c22941298bf204a210fcd731aea0ef46b64215a5b646fc22b413b827615842b581fb91d2159c0878b2a8317074c0fd418588c2272a09dc56b0276062c09d801f01023dcc2988031040a00ac47490af075645c47c78b33018e16b48448b7f0ace0b4c7f081df030a30a20c5c023003e02047b988e90b92062c70f8135070a))))) (q (q (q (ReplayFast.packedGroup 6 0x85c8244019803200a60468047004d0066099876300522a9c10b8093003204dc842401980322a9c048801311ae04dc02a406580ca263a049cddd133100a60468029008e024a047c481172d00a6074809305fe1c8c00c8aa70b160c74048809502fe031c014866d06060a2410b81330ec61db43718099026e023c3ca81d3138d02663a683310afe2b4204ac09305fe1c8c2c5831d1f72025405b9202812b162c17f928d0cd9024e553821702661d8c01388fe812317842f48089011b0064068408b8b061c0a043c5c522620aac94d407d9a5a02343f38d248033058400c831b2026086a00cc019043500a631384170c490066043801900fa031c111401985fa024c0148019012207840bb407d852e021c2f6807c810f021c045826d153e0732045c0990085021e2cb859880fb0bf43fe4047810e071c04792c1010e0044023855b0ace01f40088567132a011c04381c71fa60254045857f169102562bf8ad8811700442b38995010e071c7e9808b034215fc4cf408b8ace021c0e382ad0d861ca404a852d002226542b486bf060637fc26584f308de38a4575407d932a24940e38c5705d2000c03e808b0c362a9204ac011008e159c0868087038e156c04a80ab07ba026c4928995055a1b0436286bd0e92180436f80bf017a144c5a440bf8afe2d5a05ec513133e1a9c56c4095a532249443b8875012a20ca055c10d0ace011c043852d03b2076c0e385690ab600442c6842b01560d0424880bd0a7a41d409a40bd95d623a40b69029057102ae1d490af075600bc0f840a3822616a204dc1c7253102562eb815a811707bc3a189d080fb01f40d440878ace059203ec92502b207bc53a81a112b5014e1408d630b3d011e2b4922900fa014c1728047010d014e2b382ea808f011c2f6805300af057c021404783ba009a015c18304ca015c34580bc804f159c05f831d002217a403d85890ad22bac2ad80e90056011c01380f30116461488280a3018e02aa045c011063a01ec2b48aeb0ab600ac023802701d217a426d85cb0116026c18c8c61012a1494012810305c5026e074802b00220c7403d856915d6156c02380270b1203cc063809a812b061409a883b1131022e2c480f3018e093c04d40278052009c8cb820301461e2c04a40478ad216740458569239e03a42f48cbd0022156c03d8aeb0b1203cc07b85a90b1e03d42938acf008e2a1c07140f58b1215a40a5408b8ad200ac2f4807b0b96013c86e402b8ad216242e1814b0ad2156c015852d0bd2136c0fd402b8b1203a4008807b0ad22bac2e285c30b96156c2f4831d037a00ac07980c7008e026c04582a3107500ae03d80190056465c2bc40f3863a036c33688b1259903a618f84e11bfd02fe008807b092902ae2ad807b0b1200442b4856709b6124457580ab03da1384313831f033203441748dc5124a285407a40ab80f6159c04d81c7011e021a04dc0c3018a01ec2b480110ace2bac248855b0c2a011c10182212382022c04d8a0724c62b3c5258a3f1462107c1cc409b95d6124417792bc8117085c44c89e513de4b0c05f86f280f715a404584410b12156c0b1807b0ace0044023852f09321704709845305de134203dc1631ed2159c079808b02d601ec96291ae80f7156c2c4849b1912011c2928369002201ec1a5858f01c624940bc809b01562b3459381cf01d102ae0558a1f158502ae1cd84770465026e4f789f5017e4b0c23b8efa80f7011c8e0892506d2026c0f4919100f605e456780ab06f505e68e08a4b14aa12d423d8aaa81572b3c610877107760a346948e91045e38da03dc899155e28c4578828d042212d403d409b808e0da40bc8899155e28c464881cf05d202ac04d417982f2292c4f78ac3039e0a342d0417987360a6c4db89f5096a2aac37a873c82d7159c008849881e7159c04581630b1200442b485a51ed21e2c7d9862504f213042119243095a0c048e483211c260dfc93d408b8b12179c0b18569093617a406885e10b7a00448e08f69098212b42f991590996187c65782e9124a022c001815901e602fc1cd81ef150103ce6e0914b150203cc25a8fc682c7159c0b183810ab632240b2c0470111058e2c4882d0982108c21f8a011d6619420b0c04702bf071c047414b9e024b6c2974133826e17d201fc47d0eb90006000803e821700043a940158002005205ec0010179041e0008f9a81eb14c4230808a81e72a7454a8477150103a6146839b1c6d03360ca819719ed02ee2fd84ce816b008c8b5402d85ca0c6401640a78916008a04cc1dd03bd023e09b8da0805b1784313802d019a04ca046cd2d013208bc719408b952a01444f74089811a021c04488e325e601f44478929117a086404580ba810f02d448089290112238c17e808f117a130c70f891f094e0de441780870a4205240bc408fa582247c085808f042e240448b87590e22029c48640b5811e085c48089291e26223a056c2171fa5023e008808d923e160c06e81d3055a1b043998e15124a158c17b80b8811302244968aa7122e0234047811b096a042c7b3408d811224b4553891712020234805890c811f2a9c65c408d92021adc08e811f0242023448f8929011e4b0445e408f800202244968aa7042e15fc3ac87110c021b647e989010f920be485281cb0612052c486817d0cf23d2c1b78630811b02244968aa7122e) (ReplayFast.packedGroup 6 0x44c5fa403797f202e498183b117e5005e002860501a60f6400b8bf50a92069200bc00501a60f6405c8bf90b9617341d8824917e5001e1de80b8800b001430285b7095a01ac05180070c0616a40318097082e13842cd80db154e03442e485cd01f2090c24a83da800f025c03586030b52163c051800500c2158c03186050b96181c2e485cd00a6001c1818287033a09fc19586e1056a0cb4608801704aa2bd43ba83050b92173423f40178b96172410d8088800f001c031806b0c0601842d985b90c0e1724194834303360b8c17480be800f0184051806b0c0a16cc2dc860706860ccc16d8098800b018c252800500c2005c0824005800e018c0cb902700c601ac30185a901f20012003c0eb0b1e001c5b9803700b6038c5ba403780c6132c03586070c062d8c12a80a4800f00f430380a30ac6018c30180eb04ea163c265806b00b6095400380a51779001e0318197006e001c0604037807200dc01d8b7d23a62e22003c26300d6181c301825500c2005c05192e10292158c1d780630996172c2e485cd00f2190c7dd80a5016e001a060c061002e028c1d78bd3179a09945dc803b045641ea01ec06100c603ac2c7819700d600f497080c101da03a45ea40ed81460ebc03184cb0b96083413187cd0c6608a432581df0d720a5419680a5023103060358beb01822f9201ec039007a00dc5ca91d3170103ae03586030b51018606880a3075e018c265806b0b96181c2e686030b52158c83c858f252e32bc8c88255003a00c40528b63178e2ef45e2917917762efc03083fb05960b1c5cd8bc1031a1c7c323838d260102962e585c90b9a129c00c8765014903a65ec83e317b50346051806b07920f342b186030b52172c2e485cd01d21fbc88a82a1002e034423880d38c0a1402068cc0518260f8c60740a381a2028c5b880b926062dbc1d88b7481a30344051c06b0c06028a068c0b901a20efc1da8c0881a302e42e585cd070a034205ec5cd0259018e03180bd0c0a16dc0698ba70d5e12a2069c6050b92173427e849481a3300460183b916dd03061f18be880c702f403586030b52163c06981c700c603042e485cb165a18142db8b37185a15d2060c5cb0b9a006406092af165d03062e680d10b9e1edc0608b0681a3160c2e68019161607ac095406380d6180c2d485cb01a60a8407481df045241e40318b7917de2f74106810480c7018c0c7846501a103a620a825081a301ac6048be716e22f5c06883fd04c6083408340d3817a01ac30185a90b1e172c30385c90b9a034c08280170a9646443f7825501d2129c00c80a50f7211945f3820f16e103a65e584651789034e03586030b52172c2e485cd01a6165c2b1854b0172005c4f589ef13be27b44f883771ba5034e2e480bd0b96173406989eb13de277c00c85470181034e03585c90b9615b403180bd0c0616a4303801723221fbc12a80d307a603a45b18bc717962ef45dd8bc517864b840c783fd0e3e3f6c32b40e98b96062a069c06b0875034603592e101e22da205ec60508de13e42e485cd02f902de00c912f03ea443c7bf92de813711d406940178136005c5b1820d1771005e1078016813701ac5b48bbd04162f3a02dc05b0b9617343e8406b8b4a01ac2e585c90ada02f404d806b0b9616d42d985c90b9a02dc0ef80d10ab203a45b184a7144e125c5bb40e98b96077c03585c901ee3d748e7807f003e0e9440592cd0436129a068c06b0aa221442e580bd00d602e42e68b7516e20ec495f40bd80d6034479885cb0b92173405b81df017a0e1440584a700be03aa068c06b0172172c2e680d1070a45ea068c06b0172172c2e683b90c89026e2e5822903be01ac42882290136034403585cb0b9216942b685b50b662d645b184a701d2156413b821b204903a65ba806b1e62410c5b980e387c62dba068c06b0172172c2e680bd170a0efc98240bd80d6172c2e4856d0b9a02f45e380d10aa2410c5ed8c03041607da068c06b0172172c2e68780817b01ac05c85c90b9a0ee41df83c3017a125c60540bd80d617242e693068137026c114806b0c0a172c2e485cd0a02085c5758bc9046e3234253409b80d64b9203bca6f162d01ae30286070b9a01ac0bd806b00ee05541d782890b6616e42e4809b05de0bac196833b017a2eb45b18bc10306034474a81e900720b8c0748b88817b01ac2e485cb01c601dc2e4809b00be0bba04dc5cb177e02dc00440778c0a181c2e692d70d7501ae03b80ef0b9a04b42e585b30b72172404d806b05de0cec17186af01e61adc0768b6116da2d7c0ab82f116ce02f45b180b70f8503ce30285c90b9a2d6c07b91f118222e62077c5c9011207a414481330ed21a84109810480d7173409686050c0e1724301806b16d61adc076cf450085026e2e482eb013501de2e6812d075e181430385c90c06022407684e5085e03bc5c3806b172a039c01e807705de1924196833b0d16069c0c18b9281df173400c85cb238e1dec94180b70d6903b62e685c9025a172c24a817d01de2e62074c6050c0e173435782b281c702dc25340bf8b96172405f8bf081a3022408290170265026e30285cb0c0e17242e68603025a026a05fc6b101da19ca05ec5cb047d02ae2538b88813703bc0354099801e2fc204ac5ff0e05024e2fd8e40811b008c2fd860b24d90156185829080332a9c00c81330ec6)) (q (ReplayFast.packedGroup 6 0x159c013802d2282100c25888fb04fa0412016c0190ace002432040158032009c1138aa7085a085c00c856b0172159c02a805f007e11f401682b50e9a3d9c3ac8719024204743888035136229644068a450392005201ac11d0242072c0e789f90ff227ac00ac5dd083e0e6c7bc846d1e9a092c1b68f39002900b6553842d0159009e002804700aa009c034802d108e15b2016c02d006a02ac0238300806b011c01385e900aa2a9c3118a5b006a01b448e84331fa501b6023802718c201e455380550bd2011c013862323b6318401a8a5b060601f46ed4035842e00d4036407da1d604bc61287c2805b01a43048047004e0c742f480550172136c043856d005a31842608385223616a407b80ba805b011c2f4808700aa009c2b685fb197a077c26d80b9154e1694249802d088e02ec31c807d03862bda043c5e900aa136c02380270172077c04381270c72020c04091bf0196030c00d87c302a6033a043c1df001216aa023c091000a00640448aa703ba15ac05c804700aa136c08287370132244448d8087120d02666238737253902260ee8055154e00642b580b909b6117c00c89151246242c043c39b08ee01ee70685fb1c3101e608288b7046a2372036c4c108460874337405fa1d63f4a025c1df0172049c0048138800b00642b580190bc202d400c85e107e601ec0438f61019200141279166800b01b402a80190bf6017c0438f61019201ec2f08005138202e41f98567084613042568079004214640f6804b099e182c05b90e50e41021e03d8019000a17841f9856700aa166c036842309821e9425680db00f21694055823102d2049c07c407b8032001402f8567018620d406684e1070a12ac26185fb01520faa002c5e1000a067a036caa70925014e029821e80d315ac00c405f80f600642f0805500da15ac034805e80f700642f0856700aa100c21184c1106a01e41b384a9010e2712034c0bd23bd017e00c8567070a02e40348f0100bd01b62c58019211216a414c82f280d300642b38385017201a403691cf00bd01b60b9801904a60a642d282f280d300642f0856700aa0264120806d0852108c0d9801d071a15ac05c808100bf02ec09a405786ea02e202ac5610031010e20c80b8806b109c052402b8b161032014c22505d5005e00b86b68033022400bc161003200a400b813700562cbc2e985ef0ec6266c9788b50802f005c014c02b0086006402b808500520bf402a81330ec61af401a805e80ab2d4452e823515a500a602b808502661d8c36886bd098e0064021802b0436017c014805500bf00ac5d5405781be057c02b801900be04cc25a8763005601a46ee8ad080d304cc3b1874d037e04cc3b186d10d7a0bfc261805480af04cc3b186bd00f60cfa014cb51046a297200cc01902661d8c35e80690052015c2018aa7067d01a600c80690806015a034c06902661d8c03dca5b1d3101a603d8018808717b406e4035806a15ec075402b80d200ac021808f85fe023a01ac1330eda1b8c80a8f1b252100ae12b80b101da1af4099876101d200d45d980ef01e215f453382ad245e00aa078c03501da03a45d9874d042e04cc3b080ef0d7a1cbc07582af14ce290421c8e2e81df0cdc5128a2111ae1d342e78430806b00d407686bd0e5e145c52d8bb301de0da46db843e81df38bc8b940e981da1af428b85ed14d603a415740eb861603aa076c763026503ae688922109623e4a074caa70236022400c8133087e1d8c1b4872f0d7a1b4415680eb149e2cf417c814901d103ae0ea8e2f14a503a611e843e81c7123c011409b898e026a047c58b011d034e2a2854f0075034608780b8819f120c07d8c22819704ec0658e530766395a065c3b7077a3942060c13507b602e205fc609199d016e02d90fc800b00140d640bd800a0a9205bc005019d02ae0028f56814b001415440a3800a06f204dc0051dbd026600281c4812f00140da408f800a480a012c00500490216002838e80f300143514077800a0b5a035c0050e350196002919880c700147f14061800a4a8202dc00506b5014e00281ba807b0014307403b800a171a01bc3a9001a3112015c76d0dc61d8c3688eb9202a053492e4017824a40aa002c0eb000a172c3038603002e01340ef90fb036e096200bc03b000a0f6401b803d023600ac00b85c90b9a1adc0be80050b923ec43de82ee807b00ac002806b0b96181c2e486031792129c7d8825c806f001430286070b9a06bc301806b0c0e00dc12e802b0b961724055403b8056001403586050b96181c2e485cd0c063c048e7808504ba1adc05e80aa8057173400c858f0056132c01e876500761dea01ec03d000a181430385cd1e020214021403d807a00ec05e8b990056132c2e680190b1e18143b28501120500f61ec8004805700ac01dc5cd000a1814303817a806f3ec4002402b806e17242e68495017a00ec01b85cd0032163c035803d00a6016c5f68bb51832304c07883fd176e004c08f87db132e00ac7c8405b8b9a10dc274801280a702f42e680190b9617245cc87a700ee4bd4481403d8b9a00f4274801300a6026c5ca405387ae001201ec00507ae301201dc0370b9a001430285cb0172023c27a803b180a013c286838b0062032a01dc5cd011e172c6098bb700260ddc03240378c0a13f200bc017006e00142e485cd07b205f45fd4037806e) (ReplayFast.packedGroup 6 0x11c0888a130b1616a408984ff01fa02ca027c06900d900060008017009e026400380d501e2041c76280b512c201e2027c12700870154036400180aa041c055806901aa03c403d8eab0086044c12380171da60fec0138067014a3b2c793804f00b63e5c0f18e111d861b94000407b80d2005c01380f71eba01fc765801f014a134a036c027002d010e03480ab002e16a42c581291c8e010c875405f840a081c01883ac804f017c036800d004e3b4a02fc07b000e017c64e407b9d9601f4651407981323b1420a84131d9a348c273803680db02640448ca280d701ac64f80791d8901ae036808719390176035805d00be0264654406b99563b940438eea80bb32b40448ee680b700740408055018e00c41d3805b01562114060405b806202ac01440198122017c044801880b302b4024c04919760264661404980be022477f403b8586034a015c05500d20174099802b237e01ec060402b80ba005c03480f5015600ac2e1805a805701a400b80f5026204cc02e80cb005602ac00284c10ae201ac010805900760124153876f058a0f7c08a812f020625ac2f9412f80d201748df812f020904ce06d80168263005c06d806900ba015400b8c49026104be31483350536062c097413181ea46fc06580c1025a36ec26392b709f1032e7a38525019501ae296806a825f021c63d407b805636ec1d4401980f60062048c0910031005600a80188017002c0d8412b80160ce2092c00b0935048e23c80188243002c339411f8a06006208ec13d00310466005887e822f36fc00c4115a2820062087c00b14e1003e005800e821b002c94e410b801604ba083cf2b0031040e00592cc81ff002c7d940fd8016423207dc00b1eed03e6247801881eb17e400c40f38bee0062078c5e5003103be2f1801881db002c46b40eb80160c9a074c00b11b9039e00588da81c7002c47240df8016237a06ec00b1181036e2fd801881ab17f400c40a7801629da04ec48b0031017600c856b0032045402e809d1b22021c0938c40813b017402a8f8e80bb006400b81150bf6362c03c806d1882364402e8d73013a35e42b38561005607dc1048d65009a0a8400c81151b1601e4620807f018e01b41d28d90813b00646c5811500f221446204075802624d2030c00b11b1015e0058322805313042118029227500e625f84f8802f00642b580171dba015c01c8ed080af015402b84df1941015e02a80171dba01e47c78ec88073021c0368ca125b63b2200bc0190ace015c7648039002d015e00c816f0073015c21f8019001601540538ed10916383c01c81550a22011c4254039824e328470780571b0600e421680611be203fc09186630cea184a030c019091601540538ed11c1e018402b842d088e049c650809d01ce360c01c86af02d2370c01e80ab01fa060441284f102463aa476c86670cd207fc344864903460a2c03a409d9c1e039c6c180391a6a057403081710d5e370c07e92070246199c33484b50ca6192404e9231246a1b6a030c00b0a22011c44540578032015c76480610ace005a030c019020a01848df85f70886029c2ae855100d61a72053cf31215e17ca030c057237e06e202bc81d059a00642fb852500c100fe85580a6806f00642b38b4100ae27dc00c8567168215542b08b468057130401b4023a5b646fc21f402180160b9a009c0190042004c149856b0032159c47d8d4f0261008600588f711ae13940d08069007e04b42498d57000a09cc3bd400b8032008c2fd80190056008c010800b234900860158021025a01540348093186e360c01680cf801a35fc03e8d8281274b6c04180811afe360c063801f014a0e9c6c0408d9c8231cc03e8e44808b0e9c0dc4021803201a417e802b0046124c2638045004100b661b80891b0100ae00c80230bf6024c046802b235e006401580230126111c17d9095049a0d1a015c0cf0032024c17d85670b160a7c016802a819f00642b08093001a008c24685670095024e00c8023091a024c21f8019004612342b0808d03120ea42fd81b8811b006426482fd212a023400c40cd875206e2065c061254903267c78ebd00fa3b0205dc845037102e664d8e3f041e3a9205bc16f003102d600c8561075502c60048f32815b3bf47818087198102ae2b380188153064c00c409f8b06027a053cf310be5027e02b92d4813703547ba4093804617ec8df812708ce351c89a4091882231ac04c8c68806b00d464e80891d8900d6052807d193d00460088d7e805343f4227402780be327a00bc0270505004661b80911b01002e00580a7005200d400580a70022005c01181d703be471c00b838500ae024a014c0e3002d002e17e811b0f7a46dc054834700161ecc04d809f04fe3d7c26a802881370bf408d87bd013646dc054834700163f840028f9705ca0062054c4c705fa05d40cb87b309aa093a053c0a7003102961d880b881330edc05c4091876a02e2044c3b90171021e1dd80b880fb0efc05c4079878202e2036c3b30171017e1e180b8808f0e6c05c403f88ee02e201ac239003100b600e8116804f145c13840158ffe390c6ae8dab1bee392420380fd08ca042a002c01509ee001200ac0190ad6009c2018567070a0bfc02a8aa7029e270424980c0800b001400c8567004e01545538015005a004c20190eb067e1b04399891122a2244a016c0150032))) (q (q (ReplayFast.packedGroup 5 0x384462401f805a2424463800b8016007c018402d800e00b40e08030805b000420f846f015632644654007800e002c016803301ce0414464801f122500ce0828033119100b6005802d0062041201cc0e301be047c0284031801600c4019c005124e01442308c5f18ae003c05c4031800a234a016c4cd00c2242408288c7003f07bc187802d00050056082800b01560054150801e804f06e48ef85a8803f000405582610199005600580150156007c64885a7004e314c08a81250095009e005800101e606e405e83a8803f081c10280d900624264022400b802a009c05580050002005c7d88fa11e86007400f820500d247c406280c3018e3e5c0bf83a7001602bc72180a51c81009e0558fb1009a077c7a282ff04d10056000802701c2008c02a8001004e038400a81890896033200ac00500aa041400a800310fa00cc0e3800f00ae3fac6be81571c1100ce0008027002a0414002805501c232442d2843f007e015c03340158002001c08280ab000a0154237805f08c2317c1038c570172097c04d812103a60052005c0030002002c15b842507da045a013c069000e009a016c46118be315c05c402789260002003c055004e000407c8aa7000e137c1d589610192326a003c001013a001c01692e703e6009c07c81011d7e05140f790cc805b000404e8007025a03e40498001013a001c09680271afa2a9c07c8961075600b2013c001013a001c09680f9154e009c0498c37019e2a9c000809d000e009c09680f9012600b60168016804f1dec973830f0231002e75e80a51d7d001e00080f9000e473c7d091bf236e05c425283ea800f005c0038055154e015c00080f91f1e009c64f800b1935009e5538057000203e4044800f1d7d001e00080f9002e00d407980bd215246da000c0550156005c03480270002010c0198007007201b40278107015e042c1878c4903ee0e1475e8ecb12c202641d58ec4807301a4000801700d2010c0138033000e01b402780ab015e042c01c81c0806741d48cb8f8d220a013402d8032800f391c04c80071c863e3c7204039899600e2021c0690085019e00186170082043a021c0550086005c035807b01ee3d7404c800700cd01ae055807100d60002038d075009a016c0f1406ba39e02fc280404f80d201ac02780d501de01ea035c01700aa013c0038099004e03dc7ae806780fe318c762404f809e03bc06a404f8156041c0278105169e1cdc5a9404f820a013c03380d9018a04140558069016a0354078820518ae426400e807f00d62ac2033c067040e01b607880d480cf0414027c00303de013c0388107020a02ac03480d5000203c454b8aa1014e) (ReplayFast.packedGroup 4 0x2c00080f900aa0eac1d4849d003601dc00e4003820a001c005800101f2015400a80f1003e003400182d1012e06e2001c003001a002c00080f900aa00540558c9102520a84013400d8016001c00080f9024602da001c01f0016001c00080f900aa005405581230b4e000c07f8125001e0502001c0070016007c00080f900aa0054055812301e2021414c81f300060b4410180970175000e00580170b4a000407c8055002a000c01a83ab093a0072001c0070006002c00080f900aa00540558123001a44fc020401f8036001c005812300aa000407c8015016e06e200dc00b000203e402a801b0755007600380f101ae04ac00e400b80aa002a00ec02505b1006e00380d902560472005c069001603440824015800e020c04080c50186007400d8203028203ac16c400b815601a448d89071242244402384cd020a002c76a8f31001a3b6c76683e3002d002e0008493000e03c404d90af0846130401180a300a6327c8fb8002800f01a400380550016001c0008143002e45648ea926100aa02ac01a80a101e6018c0018019002a12bc2788ad7027e13f443e810c802b005c01a8c530951003e28681b880170ea41d5802f01ae051a003c055000e002c06e810501be00e40f78611001e0aea005c105002a0004070801f005a002c47e402d8002)) (q (ReplayFast.packedGroup 3 0x279a000c00500d2000405480370046108c2608009089e00fc00180fb00ba0c2c07340038982108c0048939089e44ec5ae85f31b7a059c1ac80070051000600480030002130410a84232276113c08d803f0056006427584ed00b2103c256800f093e001c01e84030af602c2000c4c1042a03c42728423142e44ec2278939023600fc015801909d60124039809b12d640cc1ac84b305c60004005400f8212059c0fe400d80d2164408280ab123a025404f400180760002005c0650001002606d8000800f14a401e40038042000600280070002002c07c81230156015400a800f00060034008812d03220214004808c801f) (q (ReplayFast.packedGroup 2 0x2222000c001000a02ac0018920800300040aa801310aa00342eb8785255900260018009000a02ac4904009820a02ac003800306160034072828d116d001e05580e90007000403780ed0006175c006800703a60542003c00100de000c03a8007011e403a003c00101da00342eb8150800701bc0458001000a) (ReplayFast.packedGroup 0 0x69015601540d58007015600040048003011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29717 : (runProg 6 (evenMask 217) (s29717,get4 s29717 0) p29717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h109 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4182 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5186 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),Z6602,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7417 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4739 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z6810,Z2256,Z2256⟩,⟨Z3454,Z7605,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4866 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5707,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6942 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3675,Z7839,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z710 7),Z5020,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z6070,Z1752,Z1752⟩,⟨(R u62 Z2781 62),(R Z7130 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R Z5243 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2099 57),Z6717,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3257,(R Z7491 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z287,(R (R (R Z4762 u12 12) u76 76) u84 84),Z287,Z287⟩,⟨(R u120 Z1224 120),Z5498,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u109 Z2332 109),(R (R Z6843 u28 28) u104 104),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3512,Z7682,Z3512,Z3512⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4893 u12 12) u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1600 u93 93),Z5788,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2585 u58 58),Z6976,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3756⟩,⟨⟨Z774,(R Z5053 u117 117),Z774,Z774⟩,⟨Z1790,Z6202,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7183 u104 104),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4556 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,Z5276,Z1104,Z1104⟩,⟨Z2164,(R Z6743 u104 104),Z2164,Z2164⟩,⟨Z3341,(R Z7523 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4800 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1368,(R (R Z5621 u107 107) u117 117),Z1368,Z1368⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6875 u104 104),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3568,(R (R Z7736 u28 28) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4920 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5842,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2640 116),Z7033,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3791⟩,⟨⟨(R u65 Z853 65),(R Z5097 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z6366,Z1833,Z1833⟩,⟨(R u121 Z2961 121),(R Z7250 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4654,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6772,Z2204,Z2204⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,(R Z5668 u117 117),Z1392,Z1392⟩,⟨(R u109 Z2443 109),Z6897,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3616,(R Z7765 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z676 u30 30),(R Z4982 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1700 65),(R Z5970 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7088,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3858⟩,⟨⟨(R Z913 u84 84),(R Z5150 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6454 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z3045 121),(R Z7322 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4226,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z5210,Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z6634 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R (R Z7444 u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4745 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5467,Z1182,Z1182⟩,⟨Z2279,Z6814,Z2279,Z2279⟩,⟨Z3471,Z7614,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1556 29),(R Z5759 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u57 Z2518 57),(R Z6949 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3692⟩,⟨⟨(R u7 Z719 7),(R (R Z5025 u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u102 102),Z6114,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7145,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5249 u107 107),Z1076,Z1076⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6727,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7502 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4767 u12 12) u76 76) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5589 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6849,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3527,(R (R Z7692 u28 28) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1604,(R Z5801 u107 107),Z1604,Z1604⟩,⟨(R u116 Z2598 116),Z6985,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3762⟩,⟨⟨(R Z784 u12 12),(R Z5061 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1815 u107 107),Z6230,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7204,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4583,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5281 u107 107) u117 117),Z1114,Z1114⟩,⟨Z2175,Z6748,Z2175,Z2175⟩,⟨Z3355,(R Z7528 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4806 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,Z5633,Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z6885,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,(R (R Z7743 u28 28) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z599,(R Z4928 u107 107),Z599,Z599⟩,⟨Z1659,(R Z5848 u117 117),Z1659,Z1659⟩,⟨(R u116 Z2645 116),Z7061,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3806⟩,⟨⟨(R u26 Z866 26),(R (R Z5118 u84 84) u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u116 Z1847 116),Z6386,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7267 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4668,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5312,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R Z6786 u80 80),Z2210,Z2210⟩,⟨Z3417,Z7582,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5676 u107 107) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2461,Z6910,Z2461,Z2461⟩,⟨Z3644,Z7783,Z3644,Z3644⟩⟩,⟨⟨Z686,Z4990,Z686,Z686⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7096,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3862⟩,⟨⟨Z917,(R (R Z5158 u84 84) u107 107),Z917,Z917⟩,⟨(R u38 Z1929 38),Z6510,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z3057 121),Z7336,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5218 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z6670,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,(R (R Z7449 u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4750 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R Z5475 u107 107),Z1203,Z1203⟩,⟨(R Z2289 u107 107),(R Z6829 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3498,Z7636,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4883 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1564 29),(R Z5770 u117 117),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u121 Z2547 121),(R Z6954 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u7 Z725 7),Z5037,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z6130 u28 28),Z1765,Z1765⟩,⟨Z2836,(R Z7153 u104 104),Z2836,Z2836⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4463,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,Z5256,Z1083,Z1083⟩,⟨Z2141,Z6734,Z2141,Z2141⟩,⟨Z3321,Z7509,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4774 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5597,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2348,(R Z6858 u104 104),Z2348,Z2348⟩,⟨Z3534,Z7705,Z3534,Z3534⟩⟩,⟨⟨(R Z491 u90 90),(R Z4906 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5807 u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6994 u28 28),Z2613,Z2613⟩,Z3778⟩,⟨⟨(R u1 Z823 1),(R Z5067 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z6322 u80 80),Z1819,Z1819⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7217 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4596 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨Z2185,Z6753,Z2185,Z2185⟩,⟨Z3373,Z7539,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4811 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1381,(R Z5639 u117 117),Z1381,Z1381⟩,⟨Z2418,Z6889,Z2418,Z2418⟩,⟨Z3591,(R (R Z7749 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u109 Z632 109),Z4954,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1672 1),(R Z5859 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),(R Z7073 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3823⟩,⟨⟨Z877,(R Z5125 u84 84),Z877,Z877⟩,⟨(R u116 Z1854 116),(R Z6410 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3020 57),(R Z7295 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨Z141,Z4687,Z141,Z141⟩,⟨(R u7 Z1148 7),Z5438,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z6795,Z2243,Z2243⟩,⟨Z3428,(R Z7590 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1461 29),Z5691,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2475 u64 64),Z6923,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3651,Z7797,Z3651,Z3651⟩⟩,⟨⟨(R Z699 u80 80),(R Z4998 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u38 Z1718 38),Z6002,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2735,Z7101,Z2735,Z2735⟩,Z3868⟩,⟨⟨Z928,(R (R Z5164 u84 84) u107 107),Z928,Z928⟩,⟨(R u38 Z1940 38),(R Z6534 u28 28),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7357 u28 28) u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4318,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1032 29),(R Z5238 u107 107),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u38 Z2041 38),Z6690,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7470 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z247,(R (R (R Z4756 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨(R u120 Z1212 120),Z5488,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6835,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3505,Z7656,Z3505,Z3505⟩⟩,⟨⟨Z436,(R (R Z4888 u12 12) u76 76),Z436,Z436⟩,⟨Z1586,Z5778,Z1586,Z1586⟩,⟨Z2579,Z6964,Z2579,Z2579⟩,Z3718⟩,⟨⟨(R u71 Z748 71),(R Z5043 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,Z6154,Z1771,Z1771⟩,⟨(R u120 Z2859 120),(R Z7166 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4486,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),Z5271,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2154,Z6739,Z2154,Z2154⟩,⟨Z3328,Z7516,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4779 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,Z5616,Z1361,Z1361⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6865,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3550,Z7727,Z3550,Z3550⟩⟩,⟨⟨(R Z515 u12 12),(R Z4914 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1634,(R Z5816 u107 107),Z1634,Z1634⟩,⟨Z2633,Z7009,Z2633,Z2633⟩,Z3784⟩,⟨⟨(R u65 Z845 65),(R Z5072 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z6350,Z1825,Z1825⟩,⟨(R u121 Z2953 121),Z7232,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4616 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,Z5298,Z1126,Z1126⟩,⟨Z2194,(R Z6759 u104 104),Z2194,Z2194⟩,⟨Z3384,Z7548,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,(R Z5648 u117 117),Z1388,Z1388⟩,⟨(R u109 Z2431 109),Z6893,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3596,(R (R Z7754 u28 28) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z654,Z4961,Z654,Z654⟩,⟨(R u65 Z1692 65),Z5954,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7082,Z2665,Z2665⟩,Z3833⟩,⟨⟨Z897,(R (R Z5134 u84 84) u117 117),Z897,Z897⟩,⟨(R u116 Z1864 116),Z6426,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3030 57),(R (R Z7302 u80 80) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4733 u12 12) u76 76) u84 84),Z164,Z164⟩,⟨(R u71 Z1163 71),Z5444,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,Z6800,Z2248,Z2248⟩,⟨Z3445,(R Z7594 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4861 u12 12) u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5700,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6936 u28 28) u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3658,(R Z7808 u104 104),Z3658,Z3658⟩⟩,⟨⟨Z703,Z5015,Z703,Z703⟩,⟨(R u38 Z1729 38),Z6018,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2744 u61 61),(R Z7123 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3876⟩,⟨⟨Z941,(R Z5178 u84 84),Z941,Z941⟩,⟨(R u7 Z1981 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3106 116),(R Z7404 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4165 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4183 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z5188 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6610 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),(R (R Z7418 u80 80) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4741 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5453,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z6811,Z2259,Z2259⟩,⟨Z3456,(R Z7607 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4867 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5754 u107 107),Z1553,Z1553⟩,⟨Z2507,Z6946,Z2507,Z2507⟩,⟨Z3677,(R Z7843 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z713 7),(R Z5022 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z6074,Z1758,Z1758⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z7132 u28 28) u104 104),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4431,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5245,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6719,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7494,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z294,(R (R (R Z4763 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R u120 Z1228 120),Z5502,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u109 Z2334 109),(R Z6844 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3519,Z7684,Z3519,Z3519⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1601 u93 93),(R Z5796 u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6978,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3757⟩,⟨⟨(R Z779 u12 12),Z5056,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1791,Z6206,Z1791,Z1791⟩,⟨(R u120 Z2908 120),(R Z7195 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z5278 u107 107),Z1105,Z1105⟩,⟨Z2166,Z6744,Z2166,Z2166⟩,⟨Z3351,(R Z7524 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4801 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R Z5623 u107 107),Z1369,Z1369⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6878,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3569,(R Z7737 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4922,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5843 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2642 116),(R Z7048 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3801⟩,⟨⟨(R u65 Z854 65),(R Z5101 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,Z6370,Z1836,Z1836⟩,⟨(R u121 Z2962 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4658 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5306,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2206,(R Z6774 u104 104),Z2206,Z2206⟩,⟨Z3412,Z7574,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4836 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z5670,Z1393,Z1393⟩,⟨(R Z2452 u107 107),Z6898,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3619,Z7769,Z3619,Z3619⟩⟩,⟨⟨(R Z677 u30 30),Z4984,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1701 65),Z5974,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7089,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3859⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5151 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1925 38),Z6490,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z3046 121),Z7332,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4227,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5213 u107 107),Z973,Z973⟩,⟨(R u7 Z1997 7),Z6638,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4746 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1187,Z5468,Z1187,Z1187⟩,⟨Z2280,Z6818,Z2280,Z2280⟩,⟨Z3472,(R Z7623 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1557 29),(R Z5760 u107 107),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u121 Z2535 121),Z6950,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3694⟩,⟨⟨(R u7 Z720 7),(R Z5027 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z6118,Z1762,Z1762⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7147 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4450,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5251,Z1077,Z1077⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6731,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3317,Z7506,Z3317,Z3317⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4769 u12 12) u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5591,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6851 u104 104),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3530,(R Z7693 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4900 u12 12) u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1605 u93 93),(R Z5802 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2599 116),Z6986,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3763⟩,⟨⟨Z811,(R Z5063 u84 84),Z811,Z811⟩,⟨(R Z1816 u107 107),(R Z6254 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2939 57),(R Z7205 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4584,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R Z5283 u107 107),Z1116,Z1116⟩,⟨Z2177,(R Z6749 u80 80),Z2177,Z2177⟩,⟨Z3357,(R Z7530 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4807 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R Z5634 u117 117),Z1375,Z1375⟩,⟨Z2401,(R Z6886 u80 80),Z2401,Z2401⟩,⟨Z3575,(R Z7744 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z621 u45 45),Z4930,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1663 1),(R Z5849 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2646 116),(R Z7063 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3809⟩,⟨⟨(R u26 Z869 26),(R Z5120 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1848,Z6390,Z1848,Z1848⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7273 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4671,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z5431,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,(R (R Z6788 u80 80) u104 104),Z2212,Z2212⟩,⟨Z3422,Z7584,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4842 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5678 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2463,(R Z6912 u104 104),Z2463,Z2463⟩,⟨Z3645,(R Z7787 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z687,Z4992,Z687,Z687⟩,⟨(R u38 Z1713 38),(R Z5990 u28 28),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7097 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3863⟩,⟨⟨Z922,(R (R Z5159 u84 84) u107 107),Z922,Z922⟩,⟨(R u38 Z1931 38),(R Z6514 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z3059 121),Z7337,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4239 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5221,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),(R Z6674 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3231,(R Z7457 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5476 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6832,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3500,Z7637,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4884 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1566 29),Z5772,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 Z2548 121),Z6955,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R Z5038 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1767,Z6134,Z1767,Z1767⟩,⟨(R Z2848 u56 56),Z7154,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5257,Z1088,Z1088⟩,⟨Z2143,Z6735,Z2143,Z2143⟩,⟨Z3322,(R Z7512 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5610,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2360 62),Z6859,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3545,(R Z7713 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4909 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5809 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R Z6995 u28 28),Z2625,Z2625⟩,Z3780⟩,⟨⟨(R u1 Z827 1),(R Z5068 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,(R (R Z6330 u80 80) u104 104),Z1820,Z1820⟩,⟨(R u121 Z2949 121),Z7220,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4599 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,(R Z5294 u117 117),Z1123,Z1123⟩,⟨Z2186,(R Z6754 u28 28),Z2186,Z2186⟩,⟨Z3375,(R Z7541 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4812 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,Z5642,Z1384,Z1384⟩,⟨(R Z2427 u45 45),Z6890,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3593,(R Z7750 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z646 u93 93),Z4956,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1674 1),(R Z5865 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2651,(R Z7075 u80 80),Z2651,Z2651⟩,Z3824⟩,⟨⟨(R u26 Z879 26),(R Z5128 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u116 Z1858 116),Z6414,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3021 57),(R (R Z7297 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4071⟩⟩,⟨⟨⟨Z160,(R Z4715 u117 117),Z160,Z160⟩,⟨(R u7 Z1149 7),(R Z5439 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,(R Z6796 u28 28),Z2244,Z2244⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4847 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5692,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2477 u64 64),Z6925,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3653,(R Z7798 u104 104),Z3653,Z3653⟩⟩,⟨⟨(R Z700 u80 80),Z5000,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u38 Z1723 38),Z6006,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2738,(R Z7102 u104 104),Z2738,Z2738⟩,Z3873⟩,⟨⟨Z935,(R Z5172 u84 84),Z935,Z935⟩,⟨(R u38 Z1948 38),(R Z6538 u28 28),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7378 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1038 29),Z5240,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z2055 u56 56),Z6706,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7479 u80 80) u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1217 120),Z5489,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2294 u76 76),(R Z6839 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3506,(R Z7668 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z440,(R (R Z4889 u12 12) u76 76),Z440,Z440⟩,⟨Z1589,Z5781,Z1589,Z1589⟩,⟨(R (R Z2581 u52 52) u58 58),Z6965,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),Z5046,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z6178,Z1773,Z1773⟩,⟨(R u120 Z2860 120),Z7169,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4500 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z5272,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2157 u58 58),Z6740,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3333,(R Z7517 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5618 u107 107),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u62 Z2367 62),Z6866,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3563,Z7729,Z3563,Z3563⟩⟩,⟨⟨(R Z518 u12 12),(R Z4915 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1637,Z5838,Z1637,Z1637⟩,⟨(R Z2634 u52 52),(R Z7017 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3786⟩,⟨⟨(R u65 Z847 65),(R Z5090 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z6354,Z1827,Z1827⟩,⟨(R u121 Z2955 121),Z7241,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4618 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R Z5299 u117 117),Z1127,Z1127⟩,⟨Z2196,Z6760,Z2196,Z2196⟩,⟨Z3385,Z7553,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4831 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1389,(R Z5649 u117 117),Z1389,Z1389⟩,⟨Z2435,Z6894,Z2435,Z2435⟩,⟨Z3613,(R Z7756 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z657,Z4964,Z657,Z657⟩,⟨(R u65 Z1694 65),Z5958,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7084,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3835⟩,⟨⟨Z909,(R Z5136 u84 84),Z909,Z909⟩,⟨(R Z1866 u104 104),(R Z6430 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3031 57),(R Z7303 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4093⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4734 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5445 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,(R Z6801 u104 104),Z2250,Z2250⟩,⟨Z3446,(R Z7596 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z387,(R (R Z4862 u12 12) u76 76),Z387,Z387⟩,⟨(R u126 Z1541 126),Z5701,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6937 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3663,(R Z7823 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z704 u80 80),Z5016,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1740,Z6030,Z1740,Z1740⟩,⟨Z2772,Z7124,Z2772,Z2772⟩,Z3877⟩,⟨⟨Z942,(R (R Z5179 u84 84) u117 117),Z942,Z942⟩,⟨(R u7 Z1984 7),(R Z6554 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3117 116),(R Z7405 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4187 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z5189 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z6614,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),(R Z7428 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4742 u12 12) u76 76) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5464 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u12 12),Z6812,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3469,Z7608,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u29 Z1554 29),(R Z5756 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u57 Z2509 57),Z6947,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R Z7845 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z714 7),(R Z5023 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u102 102),(R Z6082 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2790 62),(R Z7133 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4434 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5246,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z6720,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7495,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1229 u84 84),(R Z5504 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u109 Z2336 109),(R Z6845 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3524,(R Z7688 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z473,(R (R Z4896 u12 12) u76 76),Z473,Z473⟩,⟨(R Z1602 u93 93),(R (R Z5798 u107 107) u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2589 116),(R Z6982 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3759⟩,⟨⟨(R Z780 u12 12),(R Z5058 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1813 u107 107),(R Z6214 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7197 u80 80) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R Z5279 u107 107),Z1108,Z1108⟩,⟨Z2171,Z6745,Z2171,Z2171⟩,⟨Z3352,(R (R Z7526 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4803 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1370,(R Z5624 u107 107),Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z6880,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,(R Z7741 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4925,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5845,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2643 116),(R Z7058 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3803⟩,⟨⟨(R u65 Z856 65),(R Z5115 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u52 52),Z6374,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2963 121),(R Z7253 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4666,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5308 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z6775,Z2207,Z2207⟩,⟨Z3413,(R Z7578 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4837 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z5671,Z1427,Z1427⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,⟨Z3620,(R Z7777 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z683,Z4986,Z683,Z683⟩,⟨(R u65 Z1703 65),Z5978,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2700 116),(R Z7090 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3860⟩,⟨⟨(R Z915 u90 90),(R Z5155 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1927 38),Z6502,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z3048 121),(R Z7333 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4229,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,Z5215,Z976,Z976⟩,⟨(R u71 Z2016 71),Z6650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3209 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,Z5472,Z1193,Z1193⟩,⟨Z2282,Z6823,Z2282,Z2282⟩,⟨Z3475,Z7629,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1558,Z5768,Z1558,Z1558⟩,⟨(R u121 Z2541 121),Z6952,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R u7 Z722 7),(R Z5028 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u102 102),Z6122,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 Z2816 126),Z7148,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4454 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5253,Z1079,Z1079⟩,⟨Z2136,Z6732,Z2136,Z2136⟩,⟨Z3318,(R Z7507 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4771 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5594 u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6852,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3531,Z7698,Z3531,Z3531⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4903 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,(R Z5805 u107 107),Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z6988,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3775⟩,⟨⟨(R u1 Z814 1),(R (R Z5064 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R Z6294 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2940 57),(R Z7210 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4003 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4587,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5284 u107 107),Z1118,Z1118⟩,⟨Z2180,Z6750,Z2180,Z2180⟩,⟨Z3359,Z7532,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4808 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,Z5636,Z1376,Z1376⟩,⟨Z2407,Z6887,Z2407,Z2407⟩,⟨Z3579,(R Z7745 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z626,Z4931,Z626,Z626⟩,⟨(R u1 Z1666 1),Z5852,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2647 116),Z7064,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3818⟩,⟨⟨(R u26 Z873 26),(R Z5121 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 Z1852 116),Z6402,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7274,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5434 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,(R Z6789 u80 80),Z2213,Z2213⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4843 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5679 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2469,Z6920,Z2469,Z2469⟩,⟨Z3647,Z7791,Z3647,Z3647⟩⟩,⟨⟨Z695,(R Z4993 u107 107),Z695,Z695⟩,⟨Z1714,Z5994,Z1714,Z1714⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7099,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3864⟩,⟨⟨Z924,(R (R (R Z5161 u84 84) u107 107) u117 117),Z924,Z924⟩,⟨(R u38 Z1937 38),Z6518,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3071,(R Z7338 u104 104),Z3071,Z3071⟩,(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4247,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5235,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R Z6678 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7461 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5479 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6833,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3501,Z7639,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1584,Z5774,Z1584,Z1584⟩,⟨(R Z2556 u117 117),Z6958,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3715⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,Z6138,Z1768,Z1768⟩,⟨(R Z2850 u56 56),(R Z7163 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3947⟩⟩,⟨⟨⟨Z35,Z4466,Z35,Z35⟩,⟨Z1089,(R Z5268 u107 107),Z1089,Z1089⟩,⟨Z2149,Z6737,Z2149,Z2149⟩,⟨Z3323,Z7513,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4777 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1341,(R Z5613 u117 117),Z1341,Z1341⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6863,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3546,Z7714,Z3546,Z3546⟩⟩,⟨⟨Z506,(R Z4911 u84 84),Z506,Z506⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5810 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R (R Z6996 u28 28) u104 104),Z2629,Z2629⟩,Z3782⟩,⟨⟨(R u65 Z840 65),(R (R Z5069 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z6334 u80 80),Z1822,Z1822⟩,⟨(R u121 Z2951 121),(R Z7222 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4614 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,Z5296,Z1124,Z1124⟩,⟨Z2187,Z6756,Z2187,Z2187⟩,⟨Z3376,Z7542,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4826 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,Z5645,Z1386,Z1386⟩,⟨(R u109 Z2429 109),(R Z6891 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3594,(R Z7751 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z652,Z4959,Z652,Z652⟩,⟨(R u1 Z1675 1),Z5868,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2656,(R (R Z7077 u80 80) u104 104),Z2656,Z2656⟩,Z3825⟩,⟨⟨(R u26 Z882 26),(R Z5131 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1859,Z6418,Z1859,Z1859⟩,⟨(R u57 Z3022 57),(R Z7298 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4081⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4716 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1158 71),Z5441,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z6798,Z2245,Z2245⟩,⟨Z3441,(R (R Z7592 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4848 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5694 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2479 u64 64),(R Z6927 u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3654,Z7799,Z3654,Z3654⟩⟩,⟨⟨(R Z701 u80 80),(R Z5012 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u38 Z1724 38),(R Z6010 u104 104),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2740 u61 61),Z7103,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3874⟩,⟨⟨Z938,(R Z5176 u84 84),Z938,Z938⟩,⟨(R u38 Z1949 38),(R Z6542 u28 28),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7399 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z5241,Z1046,Z1046⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨Z3254,(R Z7483 u80 80),Z3254,Z3254⟩⟩,⟨⟨Z268,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z268,Z268⟩,⟨Z1222,Z5492,Z1222,Z1222⟩,⟨(R u109 Z2323 109),(R Z6840 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3509,(R Z7673 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1597,(R Z5784 u117 117),Z1597,Z1597⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6966 u104 104),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3729⟩,⟨⟨(R u71 Z751 71),(R Z5047 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,Z6182,Z1787,Z1787⟩,⟨Z2868,Z7176,Z2868,Z2868⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4507,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),(R Z5273 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2159 u58 58),Z6741,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3337,Z7518,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4782 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5619 u107 107),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6869 u104 104),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3564,(R Z7733 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z519,(R (R Z4917 u84 84) u117 117),Z519,Z519⟩,⟨Z1643,(R Z5839 u117 117),Z1643,Z1643⟩,⟨(R Z2635 u52 52),Z7018,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3787⟩,⟨⟨(R u65 Z849 65),(R Z5095 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,Z6358,Z1829,Z1829⟩,⟨(R u121 Z2956 121),(R Z7243 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z4650,Z87,Z87⟩,⟨Z1128,Z5302,Z1128,Z1128⟩,⟨Z2198,Z6767,Z2198,Z2198⟩,⟨Z3386,(R Z7557 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z334,(R (R Z4832 u12 12) u76 76),Z334,Z334⟩,⟨Z1390,Z5652,Z1390,Z1390⟩,⟨Z2437,Z6895,Z2437,Z2437⟩,⟨Z3614,(R (R Z7759 u28 28) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨(R u65 Z1695 65),Z5962,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2694 116),(R Z7085 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3840⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5137 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z6438,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z7308,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4094⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4736 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z5447,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,Z6802,Z2253,Z2253⟩,⟨Z3449,Z7599,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4863 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R Z5703 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6939 u80 80),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3670,(R Z7824 u104 104),Z3670,Z3670⟩⟩,⟨⟨Z705,(R Z5017 u117 117),Z705,Z705⟩,⟨Z1741,Z6046,Z1741,Z1741⟩,⟨(R u62 Z2777 62),(R Z7128 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3878⟩,⟨⟨Z943,(R Z5182 u84 84),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z6566 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3120 u128 128),(R (R Z7413 u28 28) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4203,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5192 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z6626,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),(R Z7437 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z194,(R (R Z4744 u12 12) u76 76),Z194,Z194⟩,⟨(R u71 Z1175 71),Z5466,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2267 u12 12),(R Z6813 u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3470,(R Z7613 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1555 29),(R (R Z5757 u107 107) u117 117),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u57 Z2512 57),Z6948,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨(R u7 Z716 7),(R Z5024 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u102 102),(R Z6110 u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7140 u104 104),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5248,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6721 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7497,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1276 121),Z5508,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6847 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3525,(R Z7690 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z484,(R (R Z4897 u12 12) u76 76),Z484,Z484⟩,⟨(R Z1603 u93 93),(R Z5800 u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2590 116),Z6983,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3760⟩,⟨⟨(R Z783 u12 12),(R Z5060 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1814,Z6218,Z1814,Z1814⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7202,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4575 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R Z5280 u107 107),Z1113,Z1113⟩,⟨Z2173,Z6747,Z2173,Z2173⟩,⟨Z3353,(R Z7527 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,Z5632,Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,(R Z7742 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z545 u107 107),Z4927,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5846,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2644 116),Z7059,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3805⟩,⟨⟨Z864,(R Z5117 u84 84),Z864,Z864⟩,⟨Z1846,(R Z6382 u104 104),Z1846,Z1846⟩,⟨(R (R u121 Z2964 121) u125 125),Z7265,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4667,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5309 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2209,(R (R Z6783 u28 28) u80 80),Z2209,Z2209⟩,⟨Z3415,Z7581,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4839 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5673 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2459,(R Z6907 u28 28),Z2459,Z2459⟩,⟨Z3642,Z7778,Z3642,Z3642⟩⟩,⟨⟨Z684,(R Z4987 u117 117),Z684,Z684⟩,⟨(R u65 Z1704 65),Z5982,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7091,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3861⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5156 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1928 38),Z6506,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z3055 121),Z7335,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4230,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z5216,Z982,Z982⟩,⟨(R u71 Z2018 71),Z6658,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4749 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1194,(R Z5474 u107 107),Z1194,Z1194⟩,⟨Z2285,Z6825,Z2285,Z2285⟩,⟨Z3489,(R Z7633 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,Z5769,Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z6953,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u102 102),Z6126,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2825,Z7149,Z2825,Z2825⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5254 u117 117),Z1082,Z1082⟩,⟨Z2140,(R Z6733 u80 80),Z2140,Z2140⟩,⟨Z3319,Z7508,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4772 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5596,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6856,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3533,Z7701,Z3533,Z3533⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4904 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1614,(R Z5806 u107 107),Z1614,Z1614⟩,⟨Z2611,(R Z6993 u28 28),Z2611,Z2611⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R Z5066 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R (R Z6310 u28 28) u80 80),Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z7216,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4594 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,Z5292,Z1119,Z1119⟩,⟨Z2183,Z6751,Z2183,Z2183⟩,⟨Z3372,Z7533,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1379,Z5637,Z1379,Z1379⟩,⟨Z2408,Z6888,Z2408,Z2408⟩,⟨Z3589,(R Z7747 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u109 Z629 109),(R Z4933 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1668 1),Z5856,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2648 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3821⟩,⟨⟨(R u26 Z875 26),(R Z5122 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1853,Z6406,Z1853,Z1853⟩,⟨(R u57 Z3019 57),(R Z7283 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4048 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4686,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z5437,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z6794,Z2242,Z2242⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4844 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5689 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2472,(R Z6922 u28 28),Z2472,Z2472⟩,⟨Z3649,Z7793,Z3649,Z3649⟩⟩,⟨⟨Z696,Z4995,Z696,Z696⟩,⟨(R u38 Z1717 38),Z5998,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2729,Z7100,Z2729,Z2729⟩,Z3866⟩,⟨⟨Z926,(R (R Z5163 u84 84) u107 107),Z926,Z926⟩,⟨(R u38 Z1939 38),Z6522,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7342,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4251,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z6686 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7469 u80 80) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R Z5480 u107 107),Z1210,Z1210⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6834 u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3503,(R Z7648 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4887 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1585,Z5777,Z1585,Z1585⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩,Z3716⟩,⟨⟨(R u71 Z746 71),Z5041,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,(R Z6150 u104 104),Z1770,Z1770⟩,⟨(R u120 Z2856 120),(R Z7164 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4478 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5270,Z1095,Z1095⟩,⟨Z2151,(R Z6738 u28 28),Z2151,Z2151⟩,⟨Z3326,Z7515,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4778 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,Z5615,Z1358,Z1358⟩,⟨(R u62 Z2364 62),(R Z6864 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3547,(R Z7723 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4912 u84 84) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1633,(R (R Z5812 u107 107) u117 117),Z1633,Z1633⟩,⟨Z2632,Z7002,Z2632,Z2632⟩,Z3783⟩,⟨⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z6338 u80 80),Z1823,Z1823⟩,⟨(R u121 Z2952 121),Z7231,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4615 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,Z5297,Z1125,Z1125⟩,⟨Z2188,Z6757,Z2188,Z2188⟩,⟨Z3382,(R Z7547 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4828 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1387,Z5646,Z1387,Z1387⟩,⟨(R u109 Z2430 109),Z6892,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3595,(R Z7753 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z653,Z4960,Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5871 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z7078 u80 80),Z2658,Z2658⟩,Z3830⟩,⟨⟨Z887,(R Z5132 u84 84),Z887,Z887⟩,⟨(R u116 Z1860 116),Z6422,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3029 57),(R Z7300 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4083⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4732,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),Z5442,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,Z6799,Z2247,Z2247⟩,⟨Z3443,(R Z7593 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5696,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2480 u64 64),Z6928,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3656,Z7802,Z3656,Z3656⟩⟩,⟨⟨(R Z702 u80 80),Z5014,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1726,Z6014,Z1726,Z1726⟩,⟨(R Z2741 u61 61),Z7112,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3875⟩,⟨⟨Z940,(R Z5177 u84 84),Z940,Z940⟩,⟨Z1977,(R Z6546 u28 28),Z1977,Z1977⟩,⟨(R u116 Z3105 116),(R (R Z7401 u28 28) u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4423,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),Z5242,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2086 57),Z6714,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3256,(R Z7485 u80 80),Z3256,Z3256⟩⟩,⟨⟨Z284,(R (R (R Z4761 u12 12) u76 76) u84 84),Z284,Z284⟩,⟨(R u120 Z1223 120),Z5494,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u109 Z2325 109),(R Z6841 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3510,Z7675,Z3510,Z3510⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4892 u12 12) u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1598,(R Z5785 u117 117),Z1598,Z1598⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6972 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3754⟩,⟨⟨Z768,(R Z5052 u117 117),Z768,Z768⟩,⟨Z1788,(R Z6194 u28 28),Z1788,Z1788⟩,⟨(R Z2877 u117 117),Z7181,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4554 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨(R Z2162 u58 58),Z6742,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3339,(R Z7522 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4783 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5620 u107 107),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6874 u104 104),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3566,(R Z7734 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z540 u76 76),(R Z4919 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1654 u128 128),Z5841,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2637 u52 52),(R Z7027 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3789⟩,⟨⟨(R u65 Z851 65),(R Z5096 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z6362 u28 28),Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R Z7249 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4651,Z88,Z88⟩,⟨Z1129,(R Z5303 u117 117),Z1129,Z1129⟩,⟨Z2200,(R Z6769 u28 28),Z2200,Z2200⟩,⟨Z3388,Z7563,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4833 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z5665,Z1391,Z1391⟩,⟨(R u109 Z2441 109),(R Z6896 u104 104),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3615,(R Z7763 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z667,Z4981,Z667,Z667⟩,⟨(R u65 Z1698 65),Z5966,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2695 116),Z7087,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3854⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5148 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1897 u45 45),Z6446,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3033 57),Z7320,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4738 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),Z5449,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R Z6808 u28 28),Z2254,Z2254⟩,⟨Z3451,Z7601,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z5704 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z6941 u80 80) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3671,Z7827,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z707 7),Z5019,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R Z6062 u28 28),Z1746,Z1746⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7129 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3879⟩,⟨⟨Z958,(R (R Z5183 u84 84) u117 117),Z958,Z958⟩,⟨(R u7 Z1987 7),Z6598,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3191 62),(R Z7416 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29717 ok29717)
