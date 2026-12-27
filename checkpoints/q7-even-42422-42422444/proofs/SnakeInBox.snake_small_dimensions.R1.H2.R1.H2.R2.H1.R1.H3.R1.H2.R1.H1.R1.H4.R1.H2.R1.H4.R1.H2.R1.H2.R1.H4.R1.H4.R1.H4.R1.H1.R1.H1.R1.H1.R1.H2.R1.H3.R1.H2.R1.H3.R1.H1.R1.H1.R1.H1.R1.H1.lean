import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 327691) (lf 891800692518862880) (lf 57349)) (node (lf 103915460059277) (lf 868416) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726246480931749908) (lf 9371927884122838220872) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 25233924212) (lf 1130525564072607792) (lf 25233924212) (lf 25233924212))) (node (node (lf 1155211) (lf 9328656442) (lf 999907981276201030) (lf 1155211)) (node (lf 1107989974287311014) (lf 1026920777309929512) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 69825498701915) (lf 16441851912) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 792714901499052040) (lf 3260681) (lf 3260681))) (node (node (lf 954846693886673028) (lf 123155503644696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926090784102505085681668) (lf 100059450884148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780391) (lf 1103490770289606676) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424567) (lf 130854232637448) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 14227767336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140421) (lf 9371864823832450269238) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 134700912476192) (lf 16040911023) (lf 16040911023)) (node (lf 3408231) (lf 891794095449096212) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597573) (lf 14227767307) (lf 101166076264484) (lf 1597573)) (node (lf 16040468655) (lf 126457528238156) (lf 16040468655) (lf 16040468655)) (node (lf 2040021) (lf 1026932872340865100) (lf 2040021) (lf 2040021)) (node (lf 2056413) (lf 1103490773108179006) (lf 2056413) (lf 2056413))) (node (node (lf 647175) (lf 136348502523968) (lf 999910174259544138) (lf 647175)) (node (lf 1548460) (lf 1008922871206674472) (lf 1548460) (lf 1548460)) (node (lf 140202699612367) (lf 134702925594632) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 107756703105032) (lf 3195157) (lf 3195157))) (node (node (lf 101715631349909) (lf 900803493190074392) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630279) (lf 123151745286196) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 137999849668630) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506497) (lf 1071978764487606280) (lf 3506497) (lf 3506497))) (node (node (lf 125355399856260) (lf 123156845821996) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 136347495432250) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 1103490771363348516) (lf 1007699) (lf 1007699)) (node (lf 3424627) (lf 891802890870751254) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409392645) (lf 1138794) (lf 909828290939273254) (lf 1409392645)) (node (lf 3691421747) (lf 139652607492186) (lf 3691421747) (lf 3691421747)) (node (lf 51133398278171) (lf 1026940568922259546) (lf 51133398278171) (lf 51133398278171)) (node (lf 69826438225983) (lf 1103512763743715396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 1035944471856726100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1144019320927797406) (lf 94562295382060) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1153045214564941984) (lf 137998104707084) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244321) (lf 747685501624123400) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 954846689523925016) (lf 10805829787) (lf 10805829787)) (node (lf 1477224663142154308) (lf 1008922871206674484) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 59930564976683) (lf 138004682096662) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359055) (lf 7305793435686459179020) (lf 3359055) (lf 3359055))) (node (node (lf 1035927981531652230) (lf 868404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 1144034160575987770) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 1130507971215212582) (lf 2056371) (lf 2056371)) (node (lf 3506557) (lf 108857020432406) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 954857688331354156) (lf 999900284157935664) (lf 319495)) (node (lf 30239992635415) (lf 819749693805658152) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321755) (lf 1144050653250650218) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 666609712007053320) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 7822338316140471222316) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 134699570298892) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391789) (lf 909818389160312840) (lf 3391789) (lf 3391789))) (node (node (lf 123156108083344) (lf 8486511163792654336024) (lf 123156108083344) (lf 123156108083344)) (node (lf 120410416455883) (lf 918834384642457654) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941733) (lf 738678307671015456) (lf 1941733) (lf 1941733)) (node (lf 3162463) (lf 6493992585651732906004) (lf 3162463) (lf 3162463))) (node (node (lf 783720904639398026) (lf 13422362682) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586579) (lf 1144034160575987776) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 1130511270018580522) (lf 8523800679) (lf 8523800679)) (node (lf 10200743943) (lf 7305658338692754096160) (lf 10200743943) (lf 10200743943))))) (node (node (node (node (lf 548869) (lf 425995) (lf 7231871364596804927524) (lf 548869)) (node (lf 130304007577741) (lf 116561655005256) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804037) (lf 9150620998433449492552) (lf 14832804037) (lf 14832804037)) (node (lf 1040507) (lf 134703329247300) (lf 1040507) (lf 1040507))) (node (node (lf 1206988890263601156) (lf 126453166161978) (lf 130854232637520) (lf 1206988890263601156)) (node (lf 16644513974) (lf 119852807700520) (lf 16644513974) (lf 16644513974)) (node (lf 12913288357932669026382) (lf 134700912082952) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3195149) (lf 891794094777597960) (lf 3195149) (lf 3195149))) (node (node (lf 10256632912558071889926) (lf 136349643374616) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125908377182403) (lf 109955995090996) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 81371712847892) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359035) (lf 999903577189629960) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 15435874344) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849541) (lf 1008906379203444790) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958125) (lf 1130534359092019232) (lf 1958125) (lf 1958125)) (node (lf 3391851) (lf 999880487445594132) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 14630871130) (lf 7453376408669798318116) (lf 1204363)) (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (node (lf 1843353) (lf 1117004865827848268) (lf 1843353) (lf 1843353)) (node (lf 2105565) (lf 138001460625470) (lf 2105565) (lf 2105565))) (node (node (lf 1302673) (lf 918844284475113544) (lf 1302673) (lf 1302673)) (node (lf 69823350956087) (lf 119853881704488) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161129118) (lf 134703462531080) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227927) (lf 122052099096584) (lf 3227927) (lf 3227927))) (node (node (lf 101165808427156) (lf 1035911484024455192) (lf 101165808427156) (lf 101165808427156)) (node (lf 12027628456416746422278) (lf 139646432968756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16711999717) (lf 16443179030) (lf 16711999717) (lf 16711999717)) (node (lf 3195205) (lf 7305631306099873546252) (lf 3195205) (lf 3195205))) (node (node (lf 30239321546787) (lf 136350985551916) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449747535) (lf 1117002666804314170) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 134701180911652) (lf 679987) (lf 679987)) (node (lf 3424633) (lf 891803990382395414) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 16644137080) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 3959840787) (lf 136354475212896) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 9371981937213971415130) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544365527102) (lf 134703462613062) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 96767761850508) (lf 1035947770123173978) (lf 96767761850508) (lf 96767761850508)) (node (lf 175926222913568) (lf 94565113954348) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 1103472078054785036) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 891800691847462920) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 7527172385566955733016) (lf 14966579355) (lf 14966579355)) (node (lf 1646789) (lf 1026940568519524404) (lf 1646789) (lf 1646789)) (node (lf 109412288176133265261609034) (lf 1130494776270176282) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3260753) (lf 101165002047508) (lf 3260753) (lf 3260753))) (node (node (lf 26940786647049) (lf 12214337590) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 125351439925306) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 1130512369261789222) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3408255) (lf 828750302701420570) (lf 3408255) (lf 3408255)))) (node (node (node (lf 22541666164741) (lf 9328656436) (lf 891809488611885104) (lf 22541666164741)) (node (lf 65424633159703) (lf 94565113888808) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 138000521404464) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 747674506507681800) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 139646433312779) (lf 1220629) (lf 1220629)) (node (lf 15235342531) (lf 954857686116761644) (lf 15235342531) (lf 15235342531)) (node (lf 13134568224772871192612) (lf 1103512759985618956) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211569) (lf 93463857414152) (lf 3211569) (lf 3211569))) (node (node (lf 6644080675) (lf 9150611964845915668504) (lf 6644080675) (lf 6644080675)) (node (lf 927853687049044106) (lf 1026920777309962294) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 1130494776672829472) (lf 15906676909) (lf 15906676909)) (node (lf 3408225) (lf 828753600833699860) (lf 3408225) (lf 3408225))) (node (node (lf 1417261) (lf 15033172026) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1144039658134208576) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 134701583564842) (lf 2040055) (lf 2040055)) (node (lf 83571943735320) (lf 828759099197227040) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 286739) (lf 1138746) (lf 828759099465662500) (lf 286739)) (node (lf 8707709976289488486564) (lf 126457259802696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827027) (lf 9372062992111659581512) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 134703731900490) (lf 2089211) (lf 2089211))) (node (node (lf 112709673787525) (lf 9329000506) (lf 8191246189211708604484) (lf 112709673787525)) (node (lf 16644513944) (lf 116553870213160) (lf 16644513944) (lf 16644513944)) (node (lf 15101321423) (lf 134701314785288) (lf 15101321423) (lf 15101321423)) (node (lf 3326221) (lf 1071938082556772360) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 900803493189976088) (lf 1253401) (lf 1253401)) (node (lf 125907840311429) (lf 126450682773556) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007367) (lf 1103512760522489876) (lf 15504007367) (lf 15504007367)) (node (lf 3506491) (lf 1071964470836232200) (lf 3506491) (lf 3506491))) (node (node (lf 55528894341157) (lf 11543150636) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 9371972910223507357750) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105521) (lf 1130496975964553252) (lf 2105521) (lf 2105521)) (node (lf 3342701) (lf 792721498568917014) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1597587) (lf 15033524320) (lf 1071946878650286116) (lf 1597587)) (node (lf 35737416605737) (lf 14227947604) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295834777) (lf 8412724220483030745172) (lf 14295834777) (lf 14295834777)) (node (lf 2007229) (lf 1130512371275055172) (lf 2007229) (lf 2007229))) (node (node (lf 1433739) (lf 1144024265575612488) (lf 1433739) (lf 1433739)) (node (lf 1432213954964701238) (lf 123152416636968) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332555735073) (lf 16442327048) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490073) (lf 747682203089190920) (lf 3490073) (lf 3490073))) (node (node (lf 1270064574753816586) (lf 819738699360550936) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 15503777987) (lf 954875276826345524) (lf 15503777987) (lf 15503777987)) (node (lf 2040037) (lf 138001863180310) (lf 2040037) (lf 2040037)) (node (lf 3227975) (lf 828753600296828940) (lf 3227975) (lf 3227975))) (node (node (lf 10847144904496058220550) (lf 524340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6375989319) (lf 1117004865827602490) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1103512761596231716) (lf 2007267) (lf 2007267)) (node (lf 3539321) (lf 107764488110102) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 116557292929064) (lf 909818389563260966) (lf 13221601413)) (node (lf 29140480991253) (lf 136354743648356) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584816600607743361050) (lf 9371972933313251541088) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445881521099733975230) (lf 134703731048522) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5570207763) (lf 1144034161448697946) (lf 5570207763) (lf 5570207763)) (node (lf 5570601027) (lf 918828887084318764) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 1130496974353940492) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 101166075904008) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293657) (lf 8412634115505134338072) (lf 53330676293657) (lf 53330676293657)) (node (lf 50033081278531) (lf 123152416636980) (lf 50033081278531) (lf 50033081278531)) (node (lf 1941613) (lf 138001058578458) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 999880487445118996) (lf 3424597) (lf 3424597))) (node (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076940) (lf 136347495776314) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 958517) (lf 1130525563401519142) (lf 958517) (lf 958517)) (node (lf 83571943604235) (lf 891797393983979546) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 9740061028098481635332) (lf 126453166161972) (lf 891817192172601406) (lf 9740061028098481635332)) (node (lf 105015777091763) (lf 4295393320) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 138002266234954) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 882782497342062600) (lf 3350935) (lf 3350935))) (node (node (lf 10182836929063844724740) (lf 10200973336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1613893) (lf 1026915280154820652) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 1130491477332590612) (lf 15369789637) (lf 15369789637)) (node (lf 3375413) (lf 96762392346632) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 1143997876692402200) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1144014369366425654) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 134702523744288) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539297) (lf 855785094202769428) (lf 3539297) (lf 3539297))) (node (node (lf 26941055082509) (lf 16643981370) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 7822338331533634011208) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 134702523875376) (lf 17114783927) (lf 17114783927)) (node (lf 981868290710913048) (lf 882806692772347936) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1106053) (lf 13690830859) (lf 855785095276511268) (lf 1106053)) (node (lf 8707709976289488437388) (lf 116561923440716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2023623) (lf 981896876067078220) (lf 2023623) (lf 2023623)) (node (lf 893021) (lf 138003608961118) (lf 893021) (lf 893021))) (node (node (lf 918813498284261508) (lf 112159246352448) (lf 1071964470836330564) (lf 918813498284261508)) (node (lf 11585104751532957909034) (lf 981894675969933352) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862815) (lf 134701985955848) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 91262015422472) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 774702702281457688) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412634141899923931268) (lf 109955995140148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 137999446966294) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 111056043720712) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 9372062982216054931510) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 138001058660388) (lf 974947) (lf 974947)) (node (lf 3342703) (lf 87966299193366) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 15436144742) (lf 792724799251415078) (lf 872488965)) (node (lf 11879702701) (lf 125358956118106) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 8412724223781565628506) (lf 1794139) (lf 1794139)) (node (lf 9445858999802391134396) (lf 107760394567748) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1695879) (lf 112159515033676) (lf 1695879) (lf 1695879)) (node (lf 139650796011694) (lf 1144039658134208552) (lf 139650796011694) (lf 139650796011694)) (node (lf 1585320401323032608) (lf 134706147213320) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244315) (lf 909811792090447880) (lf 3244315) (lf 3244315))) (node (node (lf 86871821664394) (lf 1026904284635545624) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120453701) (lf 112157300195380) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084387) (lf 16442327062) (lf 61030211084387) (lf 61030211084387)) (node (lf 3457353) (lf 882806691430170636) (lf 3457353) (lf 3457353))) (node (node (lf 127005875364007) (lf 14630469684) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1026940568519524410) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 1103478676869480486) (lf 2023651) (lf 2023651)) (node (lf 3391869) (lf 130854232637462) (lf 3391869) (lf 3391869)))) (node (node (node (lf 882795696851353733) (lf 126450682626059) (lf 855785096081817648) (lf 882795696851353733)) (node (lf 1387172460461588500) (lf 139653412798566) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029609626) (lf 9372063005305799114848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249067233) (lf 138003608223824) (lf 17249067233) (lf 17249067233))) (node (node (lf 3422773267) (lf 1144037459715145824) (lf 3422773267) (lf 3422773267)) (node (lf 5570650179) (lf 94565114052652) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 1103489670241091596) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 1071946878649925640) (lf 3244331) (lf 3244331))) (node (node (lf 1008894837821472912) (lf 9371864807339775852568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99740291179273090748661770) (lf 126450951569460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 1130514567479771162) (lf 7315693645) (lf 7315693645)) (node (lf 3359067) (lf 7305631310497920057364) (lf 3359067) (lf 3359067))) (node (node (lf 10994736873683535806474) (lf 12214681654) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107603027) (lf 1117004865827602496) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 134702523826218) (lf 2023543) (lf 2023543)) (node (lf 116557292929035) (lf 7305649331493499338784) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 106507) (lf 100062672109579) (lf 909834889216999492) (lf 106507)) (node (lf 855785096552530086) (lf 123151745187880) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832804045) (lf 81371712356360) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 693635708220506120) (lf 3383707) (lf 3383707))) (node (node (lf 117108257235077) (lf 109961363914776) (lf 117108257235077) (lf 117108257235077)) (node (lf 46734412161093) (lf 9371981911925203976236) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 1130496974890811412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 108863999754248) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 475176) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 100062672191542) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648386740300103758) (lf 1103489671583268896) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3457381) (lf 855765298430066708) (lf 3457381) (lf 3457381))) (node (node (lf 97318390292645) (lf 14630469696) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 9371864833728054919240) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 1130512369932877872) (lf 2039929) (lf 2039929)) (node (lf 83571944275992) (lf 999900283084193824) (lf 83571944275992) (lf 83571944275992)))))) (node (node (node (node (node (lf 90117) (lf 11543085067) (lf 909815091028377632) (lf 90117)) (node (lf 103915728511141) (lf 16643981376) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308438262509764628) (lf 8486511190180933402696) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018041) (lf 1130534360165761072) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269899) (lf 112159246352442) (lf 1071965575314260038) (lf 1269899)) (node (lf 1107989974220161190) (lf 1144014369366392872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701903) (lf 16844505096) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 101165002031112) (lf 3293449) (lf 3293449))) (node (node (lf 116558232961156) (lf 125354526933016) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681079912863791333380) (lf 1008906378532012084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1130512368053829652) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473719) (lf 882809985133166600) (lf 3473719) (lf 3473719))) (node (node (lf 1351717) (lf 14630469672) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 8265123229802647207990) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718415) (lf 137999447359520) (lf 17114718415) (lf 17114718415)) (node (lf 3424615) (lf 8191246162823429537812) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 14228217940) (lf 1071957877390688292) (lf 1204359)) (node (lf 11745452199) (lf 13691076684) (lf 11745452199) (lf 11745452199)) (node (lf 1745049) (lf 9150611993433217990732) (lf 1745049) (lf 1745049)) (node (lf 2056381) (lf 1130512370872401982) (lf 2056381) (lf 2056381))) (node (node (lf 148439304323078) (lf 136348770959424) (lf 148439304323078) (lf 148439304323078)) (node (lf 1564735) (lf 1117009263874179112) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 138001460477960) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227925) (lf 108856348950536) (lf 3227925) (lf 3227925))) (node (node (lf 10805780629) (lf 954846689523826712) (lf 10805780629) (lf 10805780629)) (node (lf 43435608825923) (lf 125351036977204) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805189808295) (lf 134701583253526) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522881) (lf 7305577262904345001996) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 981894675969933370) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 1130512369127571492) (lf 1007667) (lf 1007667)) (node (lf 3252619) (lf 90165322481686) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 16643981319) (lf 101166210482214) (lf 2483134469)) (node (lf 3959857203) (lf 125359358771296) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 9371972930014716657754) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902529118) (lf 1130534361507938372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805715085) (lf 1117009265149542484) (lf 10805715085) (lf 10805715085)) (node (lf 35738356162593) (lf 918828887084269612) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1103466580496564236) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 792721498568917000) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 1026904284635594776) (lf 12819112095) (lf 12819112095)) (node (lf 13490512069) (lf 1117009263874179124) (lf 13490512069) (lf 13490512069)) (node (lf 61030076801067) (lf 1130491477735243802) (lf 61030076801067) (lf 61030076801067)) (node (lf 3178833) (lf 882782498147827724) (lf 3178833) (lf 3178833))) (node (node (lf 26940786663461) (lf 16643981364) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 1026943867054456890) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1103489671985922086) (lf 1859795) (lf 1859795)) (node (lf 3539325) (lf 111056043720726) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581639) (lf 1035922481355735084) (lf 7305793455477668479024) (lf 581639)) (node (lf 34638307581975) (lf 94562295316520) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 16845283350) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 76967290437640) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 1144040757645852683) (lf 12013756563) (lf 12013756563)) (node (lf 15235326147) (lf 8412634126500250615852) (lf 15235326147) (lf 15235326147)) (node (lf 59930162274341) (lf 137998105182220) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440941) (lf 91264834125832) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 1008889886529028120) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 954863182198292534) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 1103472079396962336) (lf 1941709) (lf 1941709)) (node (lf 3277151) (lf 7305649324896429572116) (lf 3277151) (lf 3277151))) (node (node (lf 95669055742090) (lf 13690830906) (lf 95669055742090) (lf 95669055742090)) (node (lf 12470404363979179180050) (lf 1026943867054456896) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523800631) (lf 1103490771766001706) (lf 8523800631) (lf 8523800631)) (node (lf 10201653272) (lf 7453232291282698944544) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 155659) (lf 1138740) (lf 7305658340891777351716) (lf 155659)) (node (lf 103915460010125) (lf 119860189937736) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832803989) (lf 9371981927318366765128) (lf 14832803989) (lf 14832803989)) (node (lf 1007723) (lf 138001864130628) (lf 1007723) (lf 1007723))) (node (node (lf 1207006482449645572) (lf 7114014727) (lf 7305793463174249873470) (lf 1207006482449645572)) (node (lf 136351858475160) (lf 7114014760) (lf 136351858475160) (lf 136351858475160)) (node (lf 1576329145188302926) (lf 137999446966280) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3244301) (lf 909808493555515400) (lf 3244301) (lf 3244301))) (node (node (lf 1252013892092182534) (lf 139648178307096) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 125907840344261) (lf 112155286782004) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238163494748198) (lf 134700107169812) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391803) (lf 909834881834975240) (lf 3391803) (lf 3391803))) (node (node (lf 55528357437477) (lf 868392) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886871749) (lf 9150593966940080570422) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105583) (lf 1103473179177041956) (lf 2105583) (lf 2105583)) (node (lf 3441003) (lf 1071938082557263892) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 15033171975) (lf 891802891542118436) (lf 1335435)) (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (node (lf 1646745) (lf 1144026463994724428) (lf 1646745) (lf 1646745)) (node (lf 2105533) (lf 1130525565012131902) (lf 2105533) (lf 2105533))) (node (node (lf 1433745) (lf 954873081225707592) (lf 1433745) (lf 1433745)) (node (lf 69823216705591) (lf 1117012562409111592) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 138001997414408) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 130849265860616) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 83569997676568) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 1026930672914726964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023753) (lf 16845832214) (lf 15504023753) (lf 15504023753)) (node (lf 3342661) (lf 720652911562194956) (lf 3342661) (lf 3342661))) (node (node (lf 56628540153895) (lf 139649520484396) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 1144024264971190330) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 137999715794980) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3449251) (lf 91264834125846) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 17046683655) (lf 7453367402570055188518) (lf 4630814725)) (node (lf 12282388643) (lf 139653010145376) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1117012562409242714) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 138001997496390) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1204243) (lf 1035947770391609434) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 1116987273641361452) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130493675819008012) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 909815090625380360) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 8043681219631762702360) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 119853881704500) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 1130496975293464602) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342673) (lf 891794094777614356) (lf 3342673) (lf 3342673))) (node (node (lf 1333091880732508196) (lf 109963377180726) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 53331750395977) (lf 1144039658134208570) (lf 53331750395977) (lf 53331750395977)) (node (lf 991349) (lf 1130514568285077542) (lf 991349) (lf 991349)) (node (lf 3441023) (lf 828753601236353050) (lf 3441023) (lf 3441023)))) (node (node (node (lf 40133852209157) (lf 109960223064116) (lf 909823887121399856) (lf 40133852209157)) (node (lf 11437512784544503578662) (lf 1116987273641295912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 138001460928574) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 765688905285599240) (lf 3293443) (lf 3293443))) (node (node (lf 46732801122323) (lf 1144050654123114616) (lf 46732801122323) (lf 46732801122323)) (node (lf 14161633475) (lf 8265123224305089069100) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 1130534357749841932) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244337) (lf 101166881308680) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 9371972893730832941080) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 1035927976698921014) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906480301) (lf 1103475377931894816) (lf 15906480301) (lf 15906480301)) (node (lf 3440993) (lf 7305658332095684329492) (lf 3440993) (lf 3440993))) (node (node (lf 26941055131685) (lf 15301640250) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 136347495776320) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 138000118448170) (lf 16712130743) (lf 16712130743)) (node (lf 83565568262155) (lf 7305703374689027883040) (lf 83565568262155) (lf 83565568262155))))) (node (node (node (node (lf 548883) (lf 524299) (lf 7231916400593078714404) (lf 548883)) (node (lf 8707655931444491223180) (lf 13422641224) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728711) (lf 8412670172889455689804) (lf 1728711) (lf 1728711)) (node (lf 2056411) (lf 16443179088) (lf 2056411) (lf 2056411))) (node (node (lf 112711552868493) (lf 136348770959418) (lf 909834882237677636) (lf 112711552868493)) (node (lf 34638576115755) (lf 119852807749672) (lf 34638576115755) (lf 34638576115755)) (node (lf 17114603743) (lf 137999849668616) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 84664140349448) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 954846689523728408) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377182341) (lf 7114014772) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 1130534358286712852) (lf 15504007335) (lf 15504007335)) (node (lf 3522875) (lf 909835981346619400) (lf 3522875) (lf 3522875))) (node (node (lf 55528894275589) (lf 100067101294636) (lf 55528894275589) (lf 55528894275589)) (node (lf 130305886822541) (lf 9371981917422762115126) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753462198448) (lf 1103478676735262756) (lf 140753462198448) (lf 140753462198448)) (node (lf 3260783) (lf 101165807435798) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597603) (lf 15301640199) (lf 828755801064947750) (lf 1597603)) (node (lf 1369129474381414440) (lf 136353669906516) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711852185) (lf 9150593983432754987092) (lf 16711852185) (lf 16711852185)) (node (lf 1941725) (lf 1103492972534120516) (lf 1941725) (lf 1941725))) (node (node (lf 1695883) (lf 981896878281670732) (lf 1695883) (lf 1695883)) (node (lf 140200551833775) (lf 1117015860944044072) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457348688) (lf 16844980232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522841) (lf 101165404733448) (lf 3522841) (lf 3522841))) (node (node (lf 1270064576834265098) (lf 819738702179123224) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 15503843527) (lf 981896874993221684) (lf 15503843527) (lf 15503843527)) (node (lf 1876169) (lf 134703462531094) (lf 1876169) (lf 1876169)) (node (lf 3260743) (lf 7305658327697637818380) (lf 3260743) (lf 3260743))) (node (node (lf 10847144912192706764806) (lf 13422362676) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7449731143) (lf 116555346772026) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1130534359360454692) (lf 2007251) (lf 2007251)) (node (lf 3187075) (lf 108863999754262) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 116557561364520) (lf 999890383050244134) (lf 11074183301)) (node (lf 1387172460461703204) (lf 139653278580836) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 1035951066711900256) (lf 122610245001371) (lf 122610245001371)) (node (lf 9408965512754617893054) (lf 138002265931850) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 981879282807029804) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1130500272888872972) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 882795691481792520) (lf 3457321) (lf 3457321))) (node (node (lf 158333969637400) (lf 8486421091800106762264) (lf 158333969637400) (lf 158333969637400)) (node (lf 58829979639883) (lf 1144037459110920244) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 1130507970409906202) (lf 7315742821) (lf 7315742821)) (node (lf 3473749) (lf 693635711844433940) (lf 3473749) (lf 3473749))) (node (node (lf 58827831877675) (lf 123157516910646) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513262256791076936) (lf 139646433312826) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2040053) (lf 1103512761730449446) (lf 2040053) (lf 2040053)) (node (lf 9060024331) (lf 909811792493494298) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 9740205143286557491204) (lf 136348770959412) (lf 909831590682116158) (lf 9740205143286557491204)) (node (lf 101717107957927) (lf 109955995041832) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 138003608412254) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 76971182751752) (lf 3449251) (lf 3449251))) (node (node (lf 10182981044251920580612) (lf 100065759117336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 42336097181763) (lf 9150611975841031946284) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789605) (lf 1103472078591655956) (lf 15369789605) (lf 15369789605)) (node (lf 3391797) (lf 999895880608120840) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 11543085096) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 981884780365217846) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 101165808181280) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375461) (lf 882806691967041556) (lf 3375461) (lf 3375461))) (node (node (lf 59926672416805) (lf 17046683706) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 8486421118188385828936) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 138001058758704) (lf 2023655) (lf 2023655)) (node (lf 1008889888475185176) (lf 891813892027105312) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1138821) (lf 13691347020) (lf 882806693040783396) (lf 1138821)) (node (lf 11879702699) (lf 119860458373196) (lf 11879702699) (lf 11879702699)) (node (lf 135254830104774) (lf 9150566957436944203852) (lf 135254830104774) (lf 135254830104774)) (node (lf 1711434936395595868) (lf 134706147819630) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7527046280383705464964) (lf 116557561364544) (lf 909835981749305414) (lf 7527046280383705464964)) (node (lf 11585104751532957909018) (lf 1117002666804314152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070927) (lf 138000520839176) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 93461307113480) (lf 3293455) (lf 3293455))) (node (node (lf 1261025489527685140) (lf 8264916047727113371672) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8412670170696942895236) (lf 112155286831156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 134701180551190) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 999910174259494920) (lf 3375425) (lf 3375425))) (node (node (lf 94569074278532) (lf 112161729380396) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472097464460) (lf 119852807749690) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974931) (lf 1103486373316771876) (lf 974931) (lf 974931)) (node (lf 3482023) (lf 765702099425329174) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 855785095410728998) (lf 1409359877)) (node (lf 11879686289) (lf 126458467762266) (lf 11879686289) (lf 11879686289)) (node (lf 52233044189259) (lf 8486511200076538052698) (lf 52233044189259) (lf 52233044189259)) (node (lf 2089087) (lf 138001863278660) (lf 2089087) (lf 2089087))) (node (node (lf 1433759) (lf 1117004867103031372) (lf 1433759) (lf 1433759)) (node (lf 139650796011678) (lf 136347495776296) (lf 139650796011678) (lf 139650796011678)) (node (lf 15101321437) (lf 138004682096648) (lf 15101321437) (lf 15101321437)) (node (lf 3277083) (lf 999883785980035080) (lf 3277083) (lf 3277083))) (node (node (lf 119857371897994) (lf 83569997725720) (lf 119857371897994) (lf 119857371897994)) (node (lf 40136939708425) (lf 1117004865827602484) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084363) (lf 16844980246) (lf 61030211084363) (lf 61030211084363)) (node (lf 3195211) (lf 891813890684928012) (lf 3195211) (lf 3195211))) (node (node (lf 819750800901554310) (lf 15033172020) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 1035947767908483130) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 1130500274633703462) (lf 2023603) (lf 2023603)) (node (lf 3416479) (lf 891820483057057814) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 136348502523944) (lf 882806693846089776) (lf 1105927)) (node (lf 1499191) (lf 16643981418) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 1117018059967381604) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105593) (lf 134706147213392) (lf 2105593) (lf 2105593))) (node (node (lf 5570256915) (lf 1144039658134208523) (lf 5570256915) (lf 5570256915)) (node (lf 6644392003) (lf 7527172396562072010796) (lf 6644392003) (lf 6644392003)) (node (lf 1035953273856082082) (lf 1103490769752735756) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260715) (lf 101166210138120) (lf 3260715) (lf 3260715))) (node (node (lf 123156108132504) (lf 9371900836136794882072) (lf 123156108132504) (lf 123156108132504)) (node (lf 99740291233317385855918090) (lf 136347495776308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 137999044706330) (lf 7315693613) (lf 7315693613)) (node (lf 3391835) (lf 7453205263087864905748) (lf 3391835) (lf 3391835))) (node (node (lf 10994736881380184383498) (lf 136351656640566) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5704933443) (lf 1035944469373550656) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 138001058709546) (lf 8523817079) (lf 8523817079)) (node (lf 119855827861515) (lf 738678305187987488) (lf 119855827861515) (lf 119855827861515)))) (node (node (node (lf 221195) (lf 1116992772475125814) (lf 107764488208452) (lf 221195)) (node (lf 9076653869361651925158) (lf 136347495333928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197329612) (lf 134700106678280) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178761) (lf 720657306387382280) (lf 3178761) (lf 3178761))) (node (node (lf 83572884127876) (lf 112160387203096) (lf 83572884127876) (lf 83572884127876)) (node (lf 55530505183301) (lf 1116987273641803820) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 134702523645972) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 111063023042568) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 524328) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1116992771199598646) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740300070990) (lf 1103490771094913056) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3506533) (lf 7305793440084505690132) (lf 3506533) (lf 3506533))) (node (node (lf 103915728511147) (lf 15033172032) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544308438262509879364) (lf 8412670170690432434248) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 1130514568956166192) (lf 206716307161204) (lf 206716307161204)) (node (lf 1116976279532273688) (lf 1071957877122252832) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 155653) (lf 425991) (lf 999887084515360800) (lf 155653)) (node (lf 97318390243469) (lf 17046683712) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916741) (lf 9150593976835685220424) (lf 14295916741) (lf 14295916741)) (node (lf 2039993) (lf 134702926594110) (lf 2039993) (lf 2039993))) (node (node (lf 1400971) (lf 119856096297018) (lf 111063023091786) (lf 1400971)) (node (lf 136901614297241) (lf 4295442472) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451407) (lf 134700509380616) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 855765297221763080) (lf 3326217) (lf 3326217))) (node (node (lf 116558434312324) (lf 126454038577176) (lf 116558434312324) (lf 116558434312324)) (node (lf 117111747289283) (lf 1026920777309929524) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427854647335) (lf 1103492969312894996) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506487) (lf 891817184522125320) (lf 3506487) (lf 3506487))) (node (node (lf 29139809902627) (lf 15033172008) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388872717) (lf 981884781439172662) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 1130525562998865952) (lf 17114718383) (lf 17114718383)) (node (lf 3457383) (lf 909808493958610964) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 14630469639) (lf 7305766427282834440228) (lf 1335431)) (node (lf 12819226795) (lf 136353133035596) (lf 12819226795) (lf 12819226795)) (node (lf 1843401) (lf 9371972922318135263308) (lf 1843401) (lf 1843401)) (node (lf 2105589) (lf 1130514569895690302) (lf 2105589) (lf 2105589))) (node (node (lf 1187979) (lf 139647037456448) (lf 1187979) (lf 1187979)) (node (lf 35738356244535) (lf 1144030862041055272) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587343) (lf 134703328296968) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 111055640641544) (lf 3162391) (lf 3162391))) (node (node (lf 12416393365) (lf 1008889885857579032) (lf 12416393365) (lf 12416393365)) (node (lf 56629748359235) (lf 126450682822708) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 138000118136854) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 666609716033650700) (lf 3547567) (lf 3547567))) (node (node (lf 125355869642884) (lf 126455380754476) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 1008916274136809530) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 1103492970386636836) (lf 811091) (lf 811091)) (node (lf 3375481) (lf 1071946878649925654) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 16644104312) (lf 999900283486847014) (lf 4630618117)) (node (lf 3557187619) (lf 126458870415456) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905995) (lf 1035947768177016922) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544902529086) (lf 1103492972668338246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456909) (lf 1008926172358901850) (lf 11879456909) (lf 11879456909)) (node (lf 175926223028272) (lf 1008900880973856812) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1130488178260787212) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 101165807435784) (lf 3326241) (lf 3326241))) (node (node (lf 14966595743) (lf 83569997774872) (lf 14966595743) (lf 14966595743)) (node (lf 13490512069) (lf 1144030862041055284) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 1103472078994309146) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211601) (lf 891789697402585100) (lf 3211601) (lf 3211601))) (node (node (lf 22542605918217) (lf 17046683700) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 123152416636986) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859763) (lf 1130511269750145062) (lf 1859763) (lf 1859763)) (node (lf 3359103) (lf 999910174259494934) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1368199) (lf 94567328989228) (lf 7453367408067613327408) (lf 1368199)) (node (lf 65425170161703) (lf 954857684640038952) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241869901) (lf 137999045009434) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 720652908340805640) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 136348770959466) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 918828889097732140) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 1103503963892465676) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457325) (lf 999890383049900040) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 9371954879332323426328) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 981884780365168694) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1941677) (lf 1130493677161185312) (lf 1941677) (lf 1941677)) (node (lf 3318163) (lf 738671708118220820) (lf 3318163) (lf 3318163))) (node (node (lf 94569476931722) (lf 14227767354) (lf 94569476931722) (lf 94569476931722)) (node (lf 1745107) (lf 1117015860944044096) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 1130512369530224682) (lf 7986798647) (lf 7986798647)) (node (lf 10200743947) (lf 747685504442744864) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 286731) (lf 475143) (lf 747687703466000420) (lf 286731)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295802005) (lf 1117002666804592712) (lf 14295802005) (lf 14295802005)) (node (lf 1007707) (lf 134703463465030) (lf 1007707) (lf 1007707))) (node (node (lf 9887797121270128132100) (lf 9060565050) (lf 882809985938522174) (lf 9887797121270128132100)) (node (lf 136351858475160) (lf 136347495383080) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321435) (lf 134701180551176) (lf 15101321435) (lf 15101321435)) (node (lf 3260685) (lf 81369229328392) (lf 3260685) (lf 3260685))) (node (node (lf 1252030384833748998) (lf 774702701744554008) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 125908377247941) (lf 119852807700532) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012120989734) (lf 81372115501076) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440955) (lf 107757508788232) (lf 3440955) (lf 3440955))) (node (node (lf 29139809902597) (lf 16643981352) (lf 29139809902597) (lf 29139809902597)) (node (lf 112713566560397) (lf 9371954895824997842998) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958065) (lf 1130494776941264932) (lf 1958065) (lf 1958065)) (node (lf 3457387) (lf 101165404733462) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 15033491552) (lf 8191246171619522560036) (lf 1597579)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (node (lf 2039961) (lf 9372062994310682837068) (lf 2039961) (lf 2039961)) (node (lf 2007277) (lf 1130534361105285182) (lf 2007277) (lf 2007277))) (node (node (lf 1695889) (lf 1117002667811340360) (lf 1695889) (lf 1695889)) (node (lf 1432179870104240182) (lf 1144034160575987752) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 53332690051105) (lf 134703730999304) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293463) (lf 720660604922314760) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 1143997876691959832) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736546106405347334) (lf 1117002666804314164) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040039) (lf 138001460477974) (lf 2040039) (lf 2040039)) (node (lf 3162439) (lf 7305649320498383061004) (lf 3162439) (lf 3162439))) (node (node (lf 56628540137507) (lf 12214255668) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 981896874993221690) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 1103503965503078436) (lf 2023669) (lf 2023669)) (node (lf 3473785) (lf 891809487940616214) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 17046683659) (lf 882796791798988838) (lf 10000375941)) (node (lf 12282388627) (lf 126459138850916) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1144034160576118874) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099734106334) (lf 1130525565549002822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1543675923) (lf 1117012563684425818) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 1144008871808237612) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 1103473177566429196) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 87966299193352) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619609754) (lf 900803495471939608) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 58829040083011) (lf 1144034160575987764) (lf 58829040083011) (lf 58829040083011)) (node (lf 109412288167125515646877738) (lf 1130500273828397082) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3277139) (lf 909808493555531796) (lf 3277139) (lf 3277139))) (node (node (lf 1333091880732508168) (lf 112162400469046) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12396644407632502292552) (lf 126450951569466) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958565) (lf 134701315129382) (lf 958565) (lf 958565)) (node (lf 3506559) (lf 882790194729222170) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40134925950981) (lf 123154362794036) (lf 999895880608383024) (lf 40134925950981)) (node (lf 11437512784544503578646) (lf 1144008871808172072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12839366271999406669900) (lf 138001863581764) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3318163) (lf 792710503452475400) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 10200875032) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 137998641578004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 882802288551657480) (lf 3260721) (lf 3260721))) (node (node (lf 3422904355) (lf 1035911484293300248) (lf 3422904355) (lf 3422904355)) (node (lf 981896882577490058) (lf 100062672142390) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 1130496975696117792) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 747678907372978196) (lf 3490145) (lf 3490145))) (node (node (lf 26941055131661) (lf 15435874362) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 139646433312832) (lf 1794259) (lf 1794259)) (node (lf 17114783975) (lf 1130525563669954602) (lf 17114783975) (lf 17114783975)) (node (lf 918817895927611416) (lf 792721500716531744) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 548899) (lf 1138752) (lf 7305703376888051138596) (lf 548899)) (node (lf 8707709976289488486540) (lf 136352864600136) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827015) (lf 954875278302806092) (lf 1827015) (lf 1827015)) (node (lf 1007725) (lf 16845832272) (lf 1007725) (lf 1007725))) (node (node (lf 112711552835717) (lf 139647305891898) (lf 8191264203610218119236) (lf 112711552835717)) (node (lf 34638576050203) (lf 125351036977192) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 134701583253512) (lf 15101321375) (lf 15101321375)) (node (lf 3211535) (lf 87963077885960) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1026904284635398168) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172896167502018) (lf 136347495383092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 137999044263958) (lf 16040911047) (lf 16040911047)) (node (lf 3244351) (lf 108857020432392) (lf 3244351) (lf 3244351))) (node (node (lf 88255274378863047984037892) (lf 11543199788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970472097464516) (lf 1116992771199942710) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958515) (lf 1130500274499485732) (lf 958515) (lf 958515)) (node (lf 3285391) (lf 891800691847462934) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 15301640203) (lf 828759099599880230) (lf 7158066364012550996100)) (node (lf 167129056116776) (lf 139652204838996) (lf 167129056116776) (lf 167129056116776)) (node (lf 16711950489) (lf 1026937270387376212) (lf 16711950489) (lf 16711950489)) (node (lf 1941693) (lf 107759991914564) (lf 1941693) (lf 1941693))) (node (node (lf 1302663) (lf 1008918476045942860) (lf 1302663) (lf 1302663)) (node (lf 140200551833759) (lf 1144037459110920232) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348640) (lf 134705073340424) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162395) (lf 882790193923571720) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426299748362) (lf 9371765728147973521432) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8486430125394151096454) (lf 1008918473160097844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040009) (lf 138001997414422) (lf 2040009) (lf 2040009)) (node (lf 3293511) (lf 747674509326467084) (lf 3293511) (lf 3293511))) (node (node (lf 10847144912192639614982) (lf 13690830900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 1144030862041055290) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1103475378334548006) (lf 2007219) (lf 2007219)) (node (lf 3219847) (lf 12348686358) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 123154362794024) (lf 101166478917674) (lf 13221666949)) (node (lf 1387172460461703188) (lf 15435907174) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675210) (lf 9150621011627589025888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249067257) (lf 1130525565817438282) (lf 17249067257) (lf 17249067257))) (node (node (lf 3422740499) (lf 1117015861950873696) (lf 3422740499) (lf 3422740499)) (node (lf 5570617411) (lf 94565114003500) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 134702523580428) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 90165322481672) (lf 3162411) (lf 3162411))) (node (node (lf 158336117121048) (lf 918817893981454360) (lf 158336117121048) (lf 158336117121048)) (node (lf 58829979607107) (lf 1117018059967332404) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742797) (lf 1130511268944838682) (lf 7315742797) (lf 7315742797)) (node (lf 3490133) (lf 6493974571253223391252) (lf 3490133) (lf 3490133))) (node (node (lf 58827831861283) (lf 125356540198966) (lf 58827831861283) (lf 58827831861283)) (node (lf 1513262256791060552) (lf 1144050653250650170) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007269) (lf 1130534359494672422) (lf 2007269) (lf 2007269)) (node (lf 100064618266635) (lf 828752502127362080) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 9740205152082650513412) (lf 100059853537291) (lf 104465953325118) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 112155286732840) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 134699569741832) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 1071933684510195720) (lf 3514795) (lf 3514795))) (node (node (lf 10182981059645284720658) (lf 10201022488) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 46734143692867) (lf 9371972904725949218860) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906676933) (lf 1103473178103300116) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 104465953177608) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 426024) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140427) (lf 1008906378532094006) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826438291535) (lf 138001058627616) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391845) (lf 891813891221798932) (lf 3391845) (lf 3391845))) (node (node (lf 11068262641749675245580) (lf 13690830912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 918844282260521032) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1130507971886301232) (lf 16577781943) (lf 16577781943)) (node (lf 1026904286984699928) (lf 909828290536620064) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1204357) (lf 14227767303) (lf 891813892295540772) (lf 1204357)) (node (lf 11879702695) (lf 123158993305676) (lf 11879702695) (lf 11879702695)) (node (lf 1843413) (lf 9371927886321861476428) (lf 1843413) (lf 1843413)) (node (lf 2105595) (lf 138004682702958) (lf 2105595) (lf 2105595))) (node (node (lf 918828891648401546) (lf 126453166161984) (lf 8191264204709729747014) (lf 918828891648401546)) (node (lf 11585104751532957843482) (lf 112157300195368) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587355) (lf 16443179016) (lf 17114587355) (lf 17114587355)) (node (lf 3326223) (lf 96760244649992) (lf 3326223) (lf 3326223))) (node (node (lf 1261025489527685128) (lf 8412490000317058220056) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8412670172895966150788) (lf 116553870213172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 137999715434518) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408193) (lf 1071967769371164680) (lf 3408193) (lf 3408193))) (node (node (lf 125355869642914) (lf 116559775957036) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854107422429315212) (lf 125351036977210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 1130507971080994852) (lf 974899) (lf 974899)) (node (lf 3359091) (lf 101166075904022) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 15436177510) (lf 882806693175001126) (lf 2483101701)) (node (lf 97318457409680) (lf 14630600794) (lf 97318457409680) (lf 97318457409680)) (node (lf 52233044189211) (lf 9150593986731289870426) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826975227999) (lf 1103503967650562116) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 139650795946142) (lf 139646433312808) (lf 139650795946142) (lf 139650795946142)) (node (lf 15101321377) (lf 1103463281961631756) (lf 15101321377) (lf 15101321377)) (node (lf 3178785) (lf 1071941381091704840) (lf 3178785) (lf 3178785))) (node (node (lf 119857170497674) (lf 1143997876692008984) (lf 119857170497674) (lf 119857170497674)) (node (lf 44535120453641) (lf 1144026463994478644) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084331) (lf 138003608223766) (lf 61030211084331) (lf 61030211084331)) (node (lf 3293515) (lf 909828289194442764) (lf 3293515) (lf 3293515))) (node (node (lf 1035923583015338118) (lf 15301640244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 119853881704506) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 134702523793446) (lf 2056419) (lf 2056419)) (node (lf 3441021) (lf 909834881834975254) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 136348770959400) (lf 891813893100847152) (lf 73735)) (node (lf 34638307680295) (lf 17046683754) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956382669815962) (lf 1144039658134257764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105569) (lf 138004682096720) (lf 2105569) (lf 2105569))) (node (node (lf 10403094675) (lf 126452897759334) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 9150485875051465343020) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1130512367516958732) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 882796790993436680) (lf 3309867) (lf 3309867))) (node (node (lf 123156108132496) (lf 981868288764755992) (lf 123156108132496) (lf 123156108132496)) (node (lf 99740291233317385788735498) (lf 139646433312820) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 1130525562596212762) (lf 7315497005) (lf 7315497005)) (node (lf 3440987) (lf 720657309608706068) (lf 3440987) (lf 3440987))) (node (node (lf 10994736881380117200906) (lf 139650191573046) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5704933395) (lf 1035947767908483136) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 1130507971483648042) (lf 8121147495) (lf 8121147495)) (node (lf 123154362793995) (lf 8781388857392947822624) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 352267) (lf 1144014369366392843) (lf 909835988728627270) (lf 352267)) (node (lf 1107989974287311026) (lf 139646432870440) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1826911) (lf 81372115009544) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 738671705165299720) (lf 3211529) (lf 3211529))) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 55531042054213) (lf 1144008871808679980) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365607) (lf 1130507970007253012) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359031) (lf 12348686344) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 13422362664) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688525) (lf 9150485880549023481910) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718439) (lf 1130512368859136032) (lf 17114718439) (lf 17114718439)) (node (lf 3539301) (lf 882786896194338836) (lf 3539301) (lf 3539301))) (node (node (lf 97318390292621) (lf 15301640256) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308438262509879316) (lf 9150539933640156676168) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 134701986218032) (lf 206716307161204) (lf 206716307161204)) (node (lf 1116976279800709144) (lf 7305793446681575456800) (lf 1116976279800709144) (lf 1116976279800709144)))))) (node (node (node (node (node (lf 286725) (lf 1105972) (lf 828753601907441700) (lf 286725)) (node (lf 103915728511117) (lf 112163608428616) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916693) (lf 9150611991234194735176) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 138001461477438) (lf 2056315) (lf 2056315))) (node (node (lf 1663115) (lf 125351036928011) (lf 122058139484240) (lf 1663115)) (node (lf 12416630936) (lf 116553870164008) (lf 12416630936) (lf 12416630936)) (node (lf 1576312652513886286) (lf 137999044263944) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3178765) (lf 882786895388639240) (lf 3178765) (lf 3178765))) (node (node (lf 30238247673875) (lf 10201415704) (lf 30238247673875) (lf 30238247673875)) (node (lf 125907840311491) (lf 100062672109620) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 1130514567077117972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522871) (lf 104458973855752) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275619) (lf 15301640232) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939109294114947140) (lf 9371927874227233570870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712428351662) (lf 1103512761327796256) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3359083) (lf 8191264177221939052564) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 14630469643) (lf 7305793448880598712356) (lf 1597575)) (node (lf 16040452267) (lf 139651667968076) (lf 16040452267) (lf 16040452267)) (node (lf 2040033) (lf 9371981929517390020684) (lf 2040033) (lf 2040033)) (node (lf 2105581) (lf 134702925742142) (lf 2105581) (lf 2105581))) (node (node (lf 1187975) (lf 139646432968715) (lf 1187975) (lf 1187975)) (node (lf 69823350956091) (lf 1008926169741606952) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587295) (lf 138001863180296) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 5368889352) (lf 3211543) (lf 3211543))) (node (node (lf 12416458905) (lf 1026904284635496472) (lf 12416458905) (lf 12416458905)) (node (lf 56630151028807) (lf 7114063924) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 138000520839190) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 828750301761896460) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 11543593004) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 109958276907066) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 1130514568150859812) (lf 811059) (lf 811059)) (node (lf 3408249) (lf 101166210138134) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483200005) (lf 16643981323) (lf 1071957877524906022) (lf 2483200005)) (node (lf 3959873587) (lf 15033253984) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 9150621008329054142554) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902398014) (lf 1130514570432561222) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879587985) (lf 1008926172627337306) (lf 11879587985) (lf 11879587985)) (node (lf 175926223028256) (lf 1035922479140732972) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 1103469879031496716) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 882793492458504200) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 1143997876692058136) (lf 12819095707) (lf 12819095707)) (node (lf 1646791) (lf 1008926169741606964) (lf 1646791) (lf 1646791)) (node (lf 58830516477995) (lf 1130493676758532122) (lf 58830516477995) (lf 58830516477995)) (node (lf 3244369) (lf 792714901499068436) (lf 3244369) (lf 3244369))) (node (node (lf 26940786663433) (lf 12214288438) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523156041) (lf 1144037459110920250) (lf 44535523156041) (lf 44535523156041)) (node (lf 1728691) (lf 1103490771497566246) (lf 1728691) (lf 1728691)) (node (lf 3383707) (lf 122052099571734) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 1116987274916986924) (lf 882802289357127728) (lf 1630343)) (node (lf 65425170161687) (lf 1008900880973791272) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321749) (lf 137999716098084) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 738667307118723080) (lf 3252619) (lf 3252619))) (node (node (lf 945853788618653843) (lf 139647037456490) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 14161600707) (lf 9150503889449974857772) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426148) (lf 1130525561656688652) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178801) (lf 101166478606344) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 1026904285038542872) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 1008906378532044854) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 1103473178908606496) (lf 15906676941) (lf 15906676941)) (node (lf 3342687) (lf 6494001592850987663380) (lf 3342687) (lf 3342687))) (node (node (lf 95668988559498) (lf 14630469690) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698586323) (lf 1144037459110920256) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 1130514568553513002) (lf 17114800375) (lf 17114800375)) (node (lf 10201686040) (lf 828755800662294560) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 548875) (lf 475147) (lf 828755800930730020) (lf 548875)) (node (lf 6936768500368374268044) (lf 125357748158536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002017000365523092) (lf 1144024264971468872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007675) (lf 138001998348358) (lf 1007675) (lf 1007675))) (node (node (lf 95117487743109) (lf 7114014731) (lf 891817185193279550) (lf 95117487743109)) (node (lf 136351858475160) (lf 139646432919592) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862875) (lf 137999715434504) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293453) (lf 999880487445102600) (lf 3293453) (lf 3293453))) (node (node (lf 1252030384766599174) (lf 83566373699608) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 117111747289221) (lf 123151745237044) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 137998642053140) (lf 16040911075) (lf 16040911075)) (node (lf 3473723) (lf 999906875724562440) (lf 3473723) (lf 3473723))) (node (node (lf 55528894308389) (lf 17046683688) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793849485) (lf 1026920777712959542) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941681) (lf 1103475378200330276) (lf 1941681) (lf 1941681)) (node (lf 3244397) (lf 84667764260886) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1335443) (lf 15033171979) (lf 8781541981979301953572) (lf 1335443)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (node (lf 15101239449) (lf 9371927890719907987540) (lf 15101239449) (lf 15101239449)) (node (lf 2007261) (lf 1103490773510832196) (lf 2007261) (lf 2007261))) (node (node (lf 1302667) (lf 1117002668079775816) (lf 1302667) (lf 1302667)) (node (lf 1432213955031851066) (lf 1026943867054456872) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 53332689952801) (lf 138002265882632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 738675003700232200) (lf 3326231) (lf 3326231))) (node (node (lf 1270046982567772170) (lf 819738698957897752) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12027736546106338197510) (lf 1144024264971190324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892553) (lf 134703328296982) (lf 1892553) (lf 1892553)) (node (lf 3211591) (lf 738667310071709708) (lf 3211591) (lf 3211591))) (node (node (lf 10846928731713944436742) (lf 475188) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449731147) (lf 112157300195386) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 1130525563267301412) (lf 2056437) (lf 2056437)) (node (lf 3506553) (lf 104465953177622) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 112159246352424) (lf 891803991053746214) (lf 11074117765)) (node (lf 100067571941522) (lf 15301689444) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357961242) (lf 1026943867457142880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106302) (lf 1130534361642156102) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1812111379) (lf 1144034161180262490) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 8412535047308448284716) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 1130494775330652172) (lf 6913024035) (lf 6913024035)) (node (lf 3260711) (lf 1071944679626637320) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 9150485864056349065240) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 1026943867054456884) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176132714901618730) (lf 134702523695130) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391829) (lf 81369229344788) (lf 3391829) (lf 3391829))) (node (node (lf 1333091880732491784) (lf 116560447045686) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1513254010252525640) (lf 1144040757645852730) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958549) (lf 137999850012710) (lf 958549) (lf 958549)) (node (lf 3539327) (lf 7453376403172240179226) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40134926082057) (lf 125351036878859) (lf 882809992917844030) (lf 40134926082057)) (node (lf 11437512780695877238806) (lf 100059182432296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 138001997799494) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 101164465094664) (lf 3326211) (lf 3326211))) (node (node (lf 46732801122309) (lf 94568200896536) (lf 46732801122309) (lf 46732801122309)) (node (lf 8338874188302428700867) (lf 1008900881645305900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382180388) (lf 1103469879568367636) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309873) (lf 891809487940616200) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1116976278525526040) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 1116992771199549494) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324327) (lf 1130500274231050272) (lf 69826438324327) (lf 69826438324327)) (node (lf 3514795) (lf 792714903646765076) (lf 3514795) (lf 3514795))) (node (node (lf 59926672416811) (lf 868410) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728707) (lf 1144050653250650176) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 1130534359763107882) (lf 2089207) (lf 2089207)) (node (lf 954846692946640920) (lf 855785095008075808) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422878792) (lf 792723699739787300) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 139651399532616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2023647) (lf 9150539935839179931724) (lf 2023647) (lf 2023647)) (node (lf 958573) (lf 134705074077790) (lf 958573) (lf 958573))) (node (node (lf 774698310208405636) (lf 109960223064128) (lf 999906875724660804) (lf 774698310208405636)) (node (lf 32439015923739) (lf 7114063912) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862863) (lf 138000118136840) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 90162369576968) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 83569997578264) (lf 18143619768329) (lf 18143619768329)) (node (lf 7822338331541218279556) (lf 139646432919604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 134700912082966) (lf 16040911015) (lf 16040911015)) (node (lf 3277119) (lf 999907975236206600) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 11543248940) (lf 125905692565667) (lf 125905692565667)) (node (lf 990904631520952460) (lf 1144014369366818870) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007735) (lf 134702523777060) (lf 1007735) (lf 1007735)) (node (lf 3309935) (lf 909815090625380374) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 15435874311) (lf 7305703377987562766374) (lf 1089541)) (node (lf 167130062790696) (lf 123159932829786) (lf 167130062790696) (lf 167130062790696)) (node (lf 1117015867118911640) (lf 9150611997831264501844) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1810621) (lf 134703328395332) (lf 1810621) (lf 1810621))) (node (node (lf 1433735) (lf 1035940073810214988) (lf 1433735) (lf 1433735)) (node (lf 105015575691422) (lf 1117018059967332392) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457250336) (lf 138003608223752) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 891797393312530440) (lf 3195163) (lf 3195163))) (node (node (lf 120407194820755) (lf 83567179153432) (lf 120407194820755) (lf 120407194820755)) (node (lf 1646665) (lf 1026932871938015284) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 138002265882646) (lf 136354878750920) (lf 136354878750920)) (node (lf 3342663) (lf 855785093665898508) (lf 3342663) (lf 3342663))) (node (node (lf 127005875298467) (lf 14227767348) (lf 127005875298467) (lf 127005875298467)) (node (lf 100949364644900102929465414) (lf 1008926169741606970) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056439) (lf 1130496976098770982) (lf 2056439) (lf 2056439)) (node (lf 3375485) (lf 122058139484182) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 126452897726504) (lf 891806190077001770) (lf 13221798021)) (node (lf 11363716796102272647188) (lf 136354877866086) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675162) (lf 1117015860944126048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105599) (lf 1130534361910591562) (lf 2105599) (lf 2105599))) (node (node (lf 5570224147) (lf 1117015862219309152) (lf 5570224147) (lf 5570224147)) (node (lf 6644359235) (lf 1026915279751872556) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 1130507969470382092) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 999889283538255880) (lf 3195179) (lf 3195179))) (node (node (lf 88521290481808) (lf 9150503878454858579992) (lf 88521290481808) (lf 88521290481808)) (node (lf 99739700883462732043010058) (lf 1144039658134208564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 1130512368456482842) (lf 7315742765) (lf 7315742765)) (node (lf 3539285) (lf 828750302298767380) (lf 3539285) (lf 3539285))) (node (node (lf 10994520700901422022666) (lf 126456051843126) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1728595) (lf 1117002666804314176) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 1130500274902138922) (lf 2007253) (lf 2007253)) (node (lf 112159246352395) (lf 7231862355198526914592) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 9740205152083657170950) (lf 1035927978913873974) (lf 891820490707484740) (lf 9740205152083657170950)) (node (lf 105015642841255) (lf 116553870114856) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 137998104625160) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 81365337014280) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235091) (lf 10201071640) (lf 117108257235091) (lf 117108257235091)) (node (lf 55530236715075) (lf 9150620983040286703660) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369543845) (lf 1103475377126588436) (lf 15369543845) (lf 15369543845)) (node (lf 3473717) (lf 107764488110088) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 12214255656) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162635) (lf 1026920777310011446) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648378493627318350) (lf 1130507970812559392) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3424613) (lf 101165002522644) (lf 3424613) (lf 3424613))) (node (node (lf 11068532859376786292772) (lf 14227767360) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 9150503904843137646664) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 1103490772168654896) (lf 2023607) (lf 2023607)) (node (lf 1035911486239457304) (lf 101165807829024) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 909828290805055524) (lf 1335429)) (node (lf 12819243183) (lf 125358016593996) (lf 12819243183) (lf 12819243183)) (node (lf 1745097) (lf 9150593979034708475980) (lf 1745097) (lf 1745097)) (node (lf 2056429) (lf 1130511271360757822) (lf 2056429) (lf 2056429))) (node (node (lf 918828891447050372) (lf 7114063883) (lf 999907975236288582) (lf 918828891447050372)) (node (lf 11585104749883086422042) (lf 1117004865827602472) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070879) (lf 16845832200) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 12348211208) (lf 3178773) (lf 3178773))) (node (node (lf 1261025489527668744) (lf 774702705905336344) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8412670172896167501956) (lf 119852807749684) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 127008828350631) (lf 134701314785302) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440961) (lf 122052099571720) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 119858310889516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097415308) (lf 7114063930) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007715) (lf 1103489671851704356) (lf 1007715) (lf 1007715)) (node (lf 3391859) (lf 882795691481792534) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 868363) (lf 891813892429758502) (lf 4630585349)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 9371954915616207143002) (lf 51133398278219) (lf 51133398278219)) (node (lf 69826975096895) (lf 1130525565414785092) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1695919) (lf 1035944471588290644) (lf 1695919) (lf 1695919)) (node (lf 1144019320927797406) (lf 819749693805723692) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101304993) (lf 134699569823756) (lf 15101304993) (lf 15101304993)) (node (lf 3211553) (lf 738678302235164680) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 900803493190172696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120437257) (lf 981901273039798324) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930565173291) (lf 134706147213334) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457357) (lf 101164465651724) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981061849222) (lf 15435874356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 1117012562409111610) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 138001058676774) (lf 2056403) (lf 2056403)) (node (lf 3473789) (lf 107757508788246) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 918828891312324652) (lf 101166881570864) (lf 188423)) (node (lf 34638307680279) (lf 139654620758136) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810525) (lf 1144040757645885542) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1130534363252768862) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 1117019160485757030) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 9371846803936382615596) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520101) (lf 1103492968776024076) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326251) (lf 891803990382395400) (lf 3326251) (lf 3326251))) (node (node (lf 1008894837821472912) (lf 9150566928849641881624) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 113813212455107) (lf 900819985864540214) (lf 113813212455107) (lf 113813212455107)) (node (lf 13429720636300764741676) (lf 1130534358689366042) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342685) (lf 6125057704176870785044) (lf 3342685) (lf 3342685))) (node (node (lf 96218878664867) (lf 524346) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107586627) (lf 119853881704512) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 1103489672254357546) (lf 8121147447) (lf 8121147447)) (node (lf 126452897726475) (lf 828753601639006240) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 614411) (lf 4295442443) (lf 108863999836230) (lf 614411)) (node (lf 1107986675685277862) (lf 100059450884136) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690034767) (lf 137998641561608) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 747678904554258440) (lf 3227913) (lf 3227913))) (node (node (lf 116558434312338) (lf 119856968712216) (lf 116558434312338) (lf 116558434312338)) (node (lf 55531042086981) (lf 9372062976718496792620) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 1103489670777962516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408183) (lf 122058139484168) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 13690830888) (lf 15235113123) (lf 15235113123)) (node (lf 59928551710733) (lf 9150503894947532996662) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 1130514567882424352) (lf 16040911055) (lf 16040911055)) (node (lf 3359079) (lf 7453376399873705295892) (lf 3359079) (lf 3359079))) (node (node (lf 95119232770189) (lf 15435874368) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 9150566955237920948296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307161204) (lf 138000521101360) (lf 206716307161204) (lf 206716307161204)) (node (lf 1143997877296545816) (lf 882793493264105504) (lf 1143997877296545816) (lf 1143997877296545816)))))))
set_option maxRecDepth 524288 in
private def p33595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54330872d065546561d783b31c8d19c639b80a30ce21a72336c6c90da21984336867b0e6a46528e3c6970145471605186930d2e1984333867b0e6246568ca8074a387028c195869723831e8c39851bf8dde08d28dec06100c637228ddc16303cd46e60b581b0a36f0b4c19751b5805e079a8d9c613075e0ecc8d8cdfb21da37e28d7d0ed1c9946b63548108a357355c8768d58a35301c40028108a34f187c30e8592a34b022411991a38d121ed437451a1a33a028a8cdd19b0145467e3d186a8a33b1aa43d18696a3371a648ccd0e50211465e05186970cce1aa408746ef8cda1bba8cac0090655464e2a28d36a32301ec03e8d4aa31f1ecc352516780be459a8bfc05f007a045c038917d81462be657c867aa26f08a40328275037538763ca86ba8243048470e86738c2209d415c4121824236cc6ea8673038a32ea339cdd50c2244dc701821f057a19cc8bf81fd1bde01f403086110296397c57b80a30d2e199c366918aa26f04846d98dd502ca45fc04086730c46187c1178211044a079c01791611abe01ec15d822522fe02040f3802522fa0e8457b80c10296397a15dc0610c22028c34b866705721b3412d81ae824345fc339861103fe08146f78e0300fa04840a58e5f1a822bdc02f80a30d2e199c36682bb1baa44dc8c5d14322b7096c15c5137838e32ea4cfc99f0d910aee032822902de0aec0dd4121a2fe19cc1028e031976462409081c705763752090d18b0222462412d8cbb00ba048433086a51a8244dc0844121a31604448c48cbb00ba456c6c486110b8216dc33d80710076344c15e8121231b08a413f518ba2b636248be8156a313184415c515ba2b632ea8c3c6610d4a042a8add1830452375430882b922fe19cc1028e03038e07fc6f7816b04b6456c6a051858f661b228bfcceb0ce645fc8b58d8900f246140a581471cbe35046af9187022e32ea8c3c05f15ee459a8c2c67322d245fa8c1c611057946063da86b6a2ff188c30f8215043202141129178a2fb18448bdc0a901560af28bcc17103cd45de3d9872ca2eb0e9403180a30d2e199c3988328a2e704c48b8c0a322df1adc8b6c7b50d2945ae0a191698c22457e10f82bc8ce719cc70e51598d7a0552339c61122be1e0c3398e03057a02a411e47838c22050c15e4673834a37bc33981eb1b6607b4675804f0102184c6c48cbb012e02a43c1813b04b609d46af8d411baa034c0b59158a2cf034c8b2c0a30d2e458e33386a9021545860a39130a2bf19cc0d28def015602c410f8e0303d607b46d98ceb22bb013c04b515b80c206bc36486610cf6456408b800500e145660308117038e04240d791578d561e543675151821201c4352899f8f6619ea350c7b50d4119ce4cf8611057a25cc3398229043e375470181c3033a36ca4cfc6130b7e16dc0a581471cbe267c8a851558f8e1e720d2c085034944de06580d3226d435604390d4a2a719b436851519cae453e876841aa29b1f248a5c7bb0f11452636880a30cda1a6a0d2c22503c506760ce801f0349451e3099145810604ea8a1c16b035d45061198aff81461b9c57cc7b30d25267e6af86130892267a57bc61307620eb456fce4f21da395a56ec0b5016e0b023c1c611015202ac1604679881a0402339c6730c0a3872339c5330cf2184457f8afb0c0e0a8c56e8cbb0a4e2bdc26585e115be1e0c33987cb0c892b7e89f85068cf3184430382a3227a19e42ee852715f119e61518607227a18442998adf15fa17ec3d286790efe149c57c84cb0a0e32ec89fc33d1cb944f62ed8645227742bc2fd5139804200cc0cd5137a262357a89ac64522671f1433c87b78f6e186a898c613225f020c09f42bb84ea387215cc2bb01760ae2896c0bd05791c1e32b857d0c9d19de33b8706a2570a6c894c7090cf21e942fe510da21a1c22893c17902f61722892c3fd0eaa17fc33ac6750f5d448e2ee85faa243176c8885105a20a1c2288fc7a7223b1eec379511b8f5219cc38f82c4a23308bc162511782ea00d238dc6790e3544562f18646a227054416346fd8f8e1bf2888c6090c8d1bd637a82c70ce61c7a887c7c5221b1f1c378510b84aa436630d90d90de944262b186388f431e842d547518f561d42883c6110bce193a358c6750d611d663e38758a20b1f1c3d25103818e08f2880c6730e0209b287fc5ab0eba1eac3d050fba1f6172287ec7ab0de916262c48638a1f700bc01884daa1f3088c0f050f788f2159c1868394a1eb12cc879c7a90f561daa878c5e3055209aa877c01d00620c5a860c2e5218143b604383b905ca0dba875c0fb005e0682874c23521cf1b243d986e6a1cb1e5435550e380ce0ee4870c3350a2214642e450df816602e401a50dd8b9a13bc86dc61b0eee43663d587bc82eb05cc0ba85c8a1af021c65b90d587760dba869c605024e10da868c3c30181433e23b839aa19b0e8c1e850cb824610da3b0c7b30ec1058623b839e82b70584054815aa19302ec0ae50c78c222f4a862c72d21871ecc3a150c1810e0ee41b350bf995e112465b50bd8c360b143dc87bb0e3942ee3e387b6a173089c0f150b78b9617f427390b58f4e1dd63dd8774a16707dc30d86e50f361efa858c4770c71113e230844ea15f1e94856c7c70f8942ae2e58600a153172c853c5df0bfd42961f483eb0069428e3078247054a0a622fdc5cb0bf5) (ReplayFast.packedGroup 6 0x2ef44478bc909f20bc41a48ba70da61c2405186970f461aa45cb8d25019a47fa384c4850c860ea41d983408da7223c3098bbd0c0e076436b87b50d2a149c0518bcd090a15d432146bf8c0e227c5cf829f03b21b5c3da86bf02a518060b6825b0c0e346416480cd113e2e7c894829e864f05b41248c41249a0a144c5861117a62fb45ae8c610ba2090c19386d304a6072416486010e451b4e0b68c41049249343088b5d050a31842e886fb0c031c943d88600864f181c4c5816d18820924926861117a62fb45ae871b0b8216dc9278283034e090c2e882c3064e094c37b81cb8f361b4c0e543278c0e262c0b68c41049249343088bd317da2d741428c610e3617042db924f0506069c12188e711d2044402e80830c46184c30f8183031a06140c4818f15b231748f587c70e121dfc14f81d103b2084436c86d7043a1e8c3da867f0d2a149c2998073014606f462f83a100660c9c2ee833506de465428651eb8ba21e94300471b848647ac14d81c90e35493e30382a304ea051c8f591830392071410f8dbaa49b17042db8129243209f2912d22519d933c69128cf0a497032c09e5249a28e3102923c7c9189f1eec3854c4580ba054c084892ba33e1b02323c7950db5165608c8d18849331044c59247188a251412482c50392313c4954249927618444b886070e3a1c7c39187bb0f561c9438587a90f9e0a6c2ca859d0c8e09242ff896ea48f491c08c8117245633b2923cd19022a49169158cf0a4871cc4195523b8e961c6434852398cf61ecc352810c988b1844622512b9a8e44960628205047931066208d51024e449430386111382280452e89ef04860a9c91d51259a8605b46a8898b0c0e270450089ef058647ac6a981c304ea3522879c081018a08148ae50a7a4821c7a627c6070c2225c449d8945054e47aa622c97112760a9c4a24c41a1d235425cbc1770446079a5cac9c1171f241c0768a30971308740dd45fd8bfa2e1630d87a70f761ee25bcc79b0da52d6628d841a82db27640b689ef0556184452e4b518b6e16fc20d4af981462be40394b4b803a04f2583c5cb07b2118c89246758cea1d5243cd0f3096905b64f7816d10f22de24aec5db0bf924ce28d81c08eb71eec3ad487990f2178c123898b0c0e2c1c4ae85d105361c2438687130f8e1eac39286f10e021f3c129826b031e07140d58b4b0c8e24cc1468c9e9697181c88a8b4b0a52184c6228481084e314a5a5c613188212042138c4e92bb21e45838b5b0c0e2d2c88a895d0f912d2e3098b4b0902109c5a84b078bc6181c2e585fd0f4e25763dd870b244521e612386070c2221e463085cb0bbe44aa43cc2470c222d742e886111316181c14d87090f8e1bc43028e071aa2051c1608229043e2d746df8df30386094a0b6c98b0c0e184415c8c6b02da091c14d87090e261f1c39286f10f4a1f3c43c90a712ba2c1c5ae8253031e14c462e4b078c0e091c14d870d0f561c0438487c70de231ac4c5923921e2070c0d582530a5a2d624aec6070c22318488a89338c2231843098c4b090210a462b48798c220ae41438e068493184c308897112ba1204213896282db184415c8e071aa6020c696861302da24cc14782491c56052409f80dd19fa045465142498c262e143088b970902109c5c4416d8c222e5c43c898b057234b4635860702222c1c5ca85db171e0a6c14e816d0492490c38f87ab0f5217fa921c05f058a08c4894c1d90212467c36c4b8f8c222e5c2ed82b918d644a2583c6110572262c6358607160e090c14d87090f8e1bc4129818f0a622e3a920c7ab0f5148f634d80a28e9f1eec3a752378ba2090c12a50c783ce377257ed23d246e431a56cc61115aa2bf41538ad8a47f2e7c91ec611247a0a941558beca47b18445cb82a716f148ee38d829aa473488c38dc2c50e361c2291bc2a916d948d68a182a9046d48ce1218252a46338941d78e2ca45f020c0f281e3005e02ec898522d8282451a915c0832453184c91252278106184c01d8cfd244b037409e5223848e0aac14d52218f8e1f14890521f8b96090c895521d9a9615146ac50bfa17e321a90dc2d3002d47b61d883ad23d9486606e9160a3d717448f55217a41a08b430882bd045a16dc30885bf017a052c90ac5870a2a106a874c60505210aee11680610c2205ac15d83a10b0e13ec8745213845a460a908c61f0b2547ae12191eaa3334664907c0610d321b3c05185750369483611791a6a4170764904c0a322da1b5a36ac7b30da9462e3098de721da3792333c06101461a5c33386cd2315481e042822503ce058c15d518b8c22462a902c16b0a0606d2901c7a30d9948060699196a3ff349467c8c9723fb045408451fb8386071c64751f98d8247de3d1867ea3eb184c65790ed1955477603081c723b947ce02f810aa3e315146e551ef8c260ebc1d991ed9b9643b46e4519780be465a8f2c0cb01a647928f5c253221a0a6a8f4c7c70e11479e16f839ea3cb45846a451e38c2647868768e4aa3bf1744129911f0bf9477601d8070a3b71bcc12951d99b96140c72346898f6a1a228ebcaff0469475612d9142a3a7184c6a48d590a0643b46ab50bb8b56186c85d879ca26744cc323515589ce16ac8aa8772a3a31ed436b50e9a1d246e28e7c0a30116473634987b30d0d472e028809aa39307c411a4661807219b403a81b10cf6)) (q (ReplayFast.packedGroup 6 0xeac1d78e4d1cbe46de290858696b32d640a4825b035237444738ded025604ec05e80bb016a02bc30981bb00660d341b78e5f0a8a39525acc1a9017602bc3098b59049346dc1248db6a36f06a48dd812b027602f405d805d0c2201f405186970f461cc48ed8dcb0a8a37542c384fb236e14546e451db835246ec05e80af00ba184c876836f1b920b2c16f8329067637128ddc61323d946a6161823696b3096c0a480bb016a16dc2df8b59038145be27d81bc9c1712bc1e94ced835234844738d25025604ec05e80af0c260d346a085451a6e21d61b7803102790d3605e80bb0c2206ce28b8586835304ac09d8149017602bc02e8613035206cc69e8df310ea382c67680a319821a4c34a869700721ecc3da87a30d0e198c3668cf1038a34743d48d2502d60d32678c0bb015e450c0d791bb1a4921d60a381b31a5a050468c81a90b8216dc0d3828300ba349c0e382c310ea45ba0d9c1b3035204ac09d8141029202f405d805d19e2071c0e28d6f1b2a317c3ca922499e306a40a080af0c2635942ca811719e1454605d80af228606bc8dd8d6c9acb01748d487650da206bc008800722a106ce0d48141029202ec057805d1aca06cc6c2811723521d943689143035e46ec6f651a980ba1a0c35691a8836735940d480bd0176017430891db0f2a1a6436781af0366003427d80a30b0e47ae1da8af6a3b735948ed81a9028e17042db81a7050618449128a83028247aa8edc1a9028e050402e92271aee045c91c80709acb04ac09d8147038a476c05d8141038a06a40a385c10b6e069c141812b0276052405e805d1aca01f40b58c5f0f2a49342a2924b249244946d7524d828248948f34b878c2618445c382a716c9492e02e8141038a04ac09d80bb017a05240d481470b8216dc0d382831aca317c3ca816b00fa02bc31086130c3e1514924887f1ca949260d4814100ba184c1da80a30d2e1e8c36681b50a064894914cd7f21da35f2912c6ab23df017408b810c9acb1884308861d1aca489431086110c3a36bc2c68db323de36aa912c7a91bda16346f78deb23df130432084af171935966b687a91ac947ae32091e78b1a36226ccc0af00ba184c08b924b021106a6095813b028e06a41318d99038e07146fa91db9b3a45e63d48ddd017a02ec05786210c26187c892858d1c5a1514712887f86d6479c1b741a98282051c02e86111a3234b40d48cf9038e0b0c8b7887f0556229a8b7c1411a32051c69682c3029234f46f9913781461a4c3d986e7046d06a60a080af0c2606a42ca9224835333b46608039029234f46f9805d0176382c05186950f6a198c34987b30cf61a1c095813b015e184c03881a9069b04f405e80af0c2600c4065836f002e34dc1a6808a99db052469e8df30282346402e80bb1c16028c34987b30cf648ac676803b023201c40e290f31a39382e03e80791a4a430c6604df38c260eb41d88d3721da34d26ccc141028e017413192271aee045c038867b0f661a946cc42498492079a6ccc147028235dc08b805d1b3233f4066810a9b3302bc9144cf99bea098c6934c5f82d601f430886990d9e028c0da84fb0ae2161c57b8e5e96bf034c03e829504c604bc193827ba33e1ae2034c06f00d233e40e381c518be36646f987a91bb605ac02e85c10b6e44dc6ba916b1c0e09ec695826316be48b46a84b5f80fa034c14a8b5f06920d1c7058e151c1e0b341d2916d802e028c8b68662a2c31d9436e5137822e34aa6cacd951bae02148bc5129a252357a3d4c1710f5144a614a8dee8e6f1c6439b50c3810207f40f14cf99b7e317e08885f9052131768f7858d1ba931168e680a2974f013c0ff817103352d2e34a80a295b3028c8b7812e92bb028c1e990c30d2523a66eb82951be9239e0428b96913f429c16447c5818a08f23d4c08503f207922cac1150b291c6e8fc81528e1305bc89b46d3822e311235fc295025d17fe02e808900e616be8fb868a864f034c0844293852a075a142c611028e457a124c02f027905b603e81d68277310409d870902da1c6c0d085c10b6e492405a80bb028e0a0c29381bc8397172c4ae413b988248b42d78c67188204ec193808302da262c31185c10b6e187c14285db04920a0c0d38b97042208bc2ff81cb0f590926311861f028e460c112821f042104ee19385af188205b44c587a90d7e1b4c124924d027609d40a391831b1a087c0e38d94827748bc6c88c670b8216dc1418d9d15b204ec6ca823112ba2e7c59387a705261eec8ed413b8106184c10e823d015204ea3d4cc4102da1c240cd871b8b8216dc017816f22c20a0a385c23105911c26041861316950c9e1938c408b5f31042d78327a45a0c9a2d7c6bf0b96262c0e4895d0f521eac38f86d30b5e2c4c59386f3854e0b12369d22d18811afe620922d0509180610d81e6850b31040b682490c0249341428b5a8c030c9c0b6824918824934142898b0c0e2fac5e882a70e3516be4c5818f031206140e4816d18821744193805d010617042db85db12ba16bc3d287a9048609443e387ab173e2f243e2871f058a0a8c1418b970da648ac67c45af931617440b68c4104920c9c4ae87a90f561c7c3d287c70f8a1eb43cd87390f4e1eec38586f30bb6063c0c481850392060c088805d0106096c2d786130b8216f42db86070c3e095407486010d7e0b1415182a70506) (ReplayFast.packedGroup 6 0xa0c15682c315fa1b4c69386ab055e06a468a807b00ba15c436887650d36028c1a983a90766478c69b45718c2206bc15282a9151d0ab61198d21055e06a468a807b029634b42e085b7050602f405d805d0c26184415681b109f615c42c38d271a82140c69a90ed1a6e0ebc05186930d2a1ecc3da86870dae165469282950a8a07722b8c2af0352345403d8d2d00ba48fc53f8d410ae235ba157c0bb015e058c0b581e71a490ab602e8233029634b40d48d151a420ab436487b30dce0abc11b8cf8855f08cc0d48d1500f634840a58d2d00ba1b443b2869b01461b343d187150db21a3c2ca8d2502d60a5415781dd0ae61aae2c68d408b2b06a468a807b017602bc0f190c303d21b6c66042ad80f602f405d80af0c2633c436886cd0eca1e8c34d871501460ab414a8d2503ce00cc1b78d37074634ea124c613075e0ecc91442338b2a092411985c10b6e0a8c1418263139108ce2ca8233035202ec86386ab0f06354c03d8a83038e07146fa4a8383521e0c6a982330b2a33b405d90c70d56092402e8a83152638b42c68a7f19f12a4e0d48d5300f633b402e83b5152636568a481b09527184c2818e2321da38942248a929adf017489b4d4383d6335c8ae8d9c94ff02f405d86110b0e13ec0d890e7046d1e0e05d8233218e1aac2ca81a90f06350c53f81a91a86034c03d81c71ade381c8c44249846606a405d8249218e36546a987831a85431e0a2814b1aed3656069807b0492165411980bb0c221aac6ca81c7038a37d43c182b91ade381e12d91e7076a465a6fac0a9017601746768df51b3a08f43d4858d22f207a46ee8e2d076a482a6cac233049217042db8a7f050636526d9c335066e01d26cacd771c0e049c6c6c6050515333e3dd8be18f3e16aa541cced01a6017443e81ae94ff165411980bb0c221e0c15c825b00ba034c8a8887d8da21d94356810e8d5738ac3c18d848493165411981a90b8216dc151826305060924355887d17c2184454182a714fd2f8603d80a9017601740e381c51c0236bc11e87a90b1a07a46f68e5f1cb205ac14a83a92412075a43ec26310f92e1e0b5829503d2075a43ec14501a601ec20a8d7d1b060e948cb46ab9aba05146a1424995fa098c5c381a9017a02ec2db86110b7e11f435582490c8248546af42498c2221f423e81a900ba188430985b70c3e16fc20d90ed1ab20eb41a78b810146465c34b80110f461b340d7824907351aae5c386110d562dce15389dc8d57034c03d861116e212148cb4595846606a405d86130b8216dc2df8d491ad21e0c0a282831b82374435585950da7184c3088b87054a0aa45e046ab846635a40a28dd101761e0c6e085c10b6e0a0c0d48d49017a02bc30986ab1b6e079c019836f1b961124309861116e62f841558b9a8d5708cc6b481451ba202ec3c18dc10352352430985b70b7e0a545cd85958892453c6e542338466333c35582330b2a47943694cd3824a03ea2cac595199f096c8c446cf80ba071401e8070846708cc36785948ddb0a5415646cf8d561b3c119c2331b811a368fb86ea84671a3466781a91a921aac08b80bb015e01740a98c5d0d860a543ca8db70dda079c0f190c302e207a46dd8d8d039208ca346c1a91a9201ec3558117017602bc02e815318ba1b0c14a87951b6e1a3443f81e298bb034c03d8c5c8d9f06a41318d5300f602a4057805d19a638a46ca8037007200f401f8cd71b3a387c04b809921e607a41c68cf91c4a071c1d191408d57045c0d480a9015e017430886ab04b60ae436782631aa601ec6698e291b2a00dc01c803d007e335c6ce8e1f013243cc1c68cf91c4a071c1d1917d00ed36560d48d5301a6045c6c8c05d00e6461c33d4ced817602bc0b1816b218d334e0a781a9029a38a419e8cd1882a388a367c6110d56096c15c8dc1054a0aa43674c5d825e1ae68b186b88d9f18444f946ab822e06a402e85951a9201ec19386ab0f2a1a6436780a295ef0224667487f83d21b6e01c80888d9f46ec6e8814b1b820b0c62e8dba8b2b06a405e80af0c42184c30f859516b21b3c6a6813b0db6351c3d4858d1abe21fc90e46db822e07146b246cf96b2165408b805d00f60c9c35286ab0f661e5433d86990d9e1b6c6698af7007207140384b59822e071c6b246db80ba045c19386ab0f2a1a943d986870b2a1b6c5ac8d6498bf13ec2c34b59815202ec02e81c5047a07a45ac807b017602bc0b1800703ce02246684b598d3201ec05186cf017a02ec30881b509f6161c43a8571241e297243acdef0f5236ca36dc05d022e0c9c35587950db61b3c34c807b017a02a405d861102d6028c0da84fb047a161c0f481d903ae317c2b88295029638b22cac117015202ec02e859500f60c9c35587950d321b3c36d8875038e071457b90c3047a44940f48d9102d616340ec80a3036a15c46d94af7817a02ec3088d9502d6028c0da91b309f6161c7014875822e35922cac1171aca09260d480bb038e07148958d4c835302ec0578613029206a42ca82491ba116560a488e710ea2d642ca83b5069a2bda5acc6130b6e16fc03e807f229e379a2cacced02822d642ca811724892d665ac8ced015e0174309813d0196466a6ccc699014521d64738b5919da05040a4805d1b0a37b403e887501461a5c3d186a91b3121d60a480bd015e184c8ed88751ca9476e05e80bb0c22))) (q (q (ReplayFast.packedGroup 6 0x37d405186950f6a1adc0988d1d23590d366a08e2d01a6092614a813482a705340d4823311ce464402e86130c2209240a5834d0d7243b40a98d1d0d6e1ed434a80a31b6648c414a8bc1177a1afc2b98d889a3b04c409980d3052a34b20a9c23319da06a4473919100ba36140a980a2869b02ec05e8233049237cc35c4249869a08cc6768df5029a06a4473919100ba028c1248673024206a411988e72322017405186950f6a1cec0a686131a3a376c8768e0f0026034c62e8d369c1f35d40d4823311ce464402e80a30d2e1e8c35491889bb733b47074d1d8466239c6ed42498d2a1ed439d86b72322184c09981310026092414a8e231c5a43b462e8e2484931a643ca87631bba35b46f68def0c8212242578dea829b33b40d4823311ce464405e80bb016a02bc02e8613029a050c0a28d311a4e37d414a80a30d2a1a643da87950d6e1c5c1a6824921da34746b7cd3d089234da124c8e71a4e0a543098e4f1c9a11243208e4705620dbc12d8d6e829b33b411980bd0176184c0a6814b1c32431c35c90ed1be648c414a8db30d7e09226d9cd41075e34da35fc05d1b651ae60a58ced035208cc473919100ba35f469a86bf01a6045c35c50c791ce37946f98d849c3305340a58ced035208cc4739191017a02ec02e861301461a543da86b70dae1afc8768df302a63864097801101a607748c98d409c3305340a986970f461aa40a5812d052a456c6bb41538d2e1e8c35486930f661af40a5823311ce054c6ee46bf9a6a379471180d30d7d09261248d889b0b462c1d78dee829b33b40d4823311ce464402e86111bea053405186970f461aa470c8d3d21ce361270cc23311ce33b40d48df52322184c22490c721da35fc70c8d36a18f33b40d4823311ce46446be8d351c33045c8b34df5817a02ec3098df523d639348ed8cf89beb37cc72683a71c952b7e3098ade9a63184c7118e2b21da11247124d27a31611246f64ced835208cc473919100ba38646769187014533b6676834d0466239c3098d271bea34c45de912b0296377471691ab0a8a3892698cd271bea33b402e8d310296431c6d98d2c9a6338640d4823311ce464402e8d31014546b60698d249a63349c6984df59c3206a411988e7232201748d680a319da06a411988e723221a543da86b70262034c6fa8d2ca35b38640d4823311ce464402e812d014633b434b87a30d5234c40a590c722b745e46964d318d2e1e8c354823303520174308814d0ce635d469890e7822e456c1934d319c3208cc05e80bb016a02bc3098d3d089234dc1b790e705be34c28d5c1a90466239c8c88e1900ba33b405180bd017602d40578613232b0dbc87382df1c3d46268bc8d2a891719042454ced846606a447391911c32017405191871a4e33b28c3ce19069a08cc0d480bd017602d4057861322c60dbc87382df1aa933b60d4823311ce464470c805d01461a5c3d186a90d261ecc35e8153035208cc47391911c32017405186950f6a1b5c35b8295025e00440eb81e919d9054e0a98d6ca2f3017408b810a99db33b48b7c0a9017608f28b1c23311ce06a48aec13b22a348746af4c5d8a8a0d720a9c1a90466239c6a5805d1a4a045c1938c5d054a054a89bc47d22570c845a850e78d2e1e8c39882cb0066017419d916f065538661a6823311ce06a402e83b30762357c6f781211cbe38b40a282951b1236cc6a0469d8d3a028a4aec4af12b9381e3398e189beb19cc6954df38c2246da1aac2950026005409a835503b936ce08b8c5c9adf00cc0dd4d27864216dc2df81450835346602e91c484930ebc3098249076a346268ec0d3025d34661d981450e2933e68768e5499e31e8c8d64ced8c3a187c1a68592979f045c1934bcda32a393c1d58e568dd7017401e81c900e219fc3d186eb046a46a40f58ddc976f1a4c051434d869a08ca57ec0a323ae1a4c3d986e7235237740f58d9c952746446a5816b1b292a0e30983ad076246aa53fc5151bf11e0e14a8bb68e2b46bc72a46c98cf636ca355c6130c0e1844320829517820ac45e98449088e10f42a1853d1b9631c42b8c26504ba42ea156c545177908ce1568233035202ec057805d1a2a348469e807b055e37cc2b88d2503ce00cc0b88d1d038a1aac6a08d95017a02d427d85031a6a0d1c19a46ab846606a468a82ad1a7a02bc05e80bb0ae234940f38d2102e234740e28df3055e01ec02e86110d1f161c27d8d948ae308cc1568d3d1be6348415781a91a2a01ec05e80bb00ba18442b88d410b0e13ec6ca81c70b1a349a2b8c2331a420ab469e8df30352345403d805d0ae234dc224854501461a543da86b70e760d742cac013026115c60d48d1500f602f4057805d0c2643b41b78d3505960b7c2818d310676470a156c233035217042db861102960a0c6968d151a420ab40e381c51a4e34743d48d25052a16346a0857103562dc42b78b6c8ae308cc69082ad038e349c2c681a91a2a052c69681c51a3a1ea46928295055e01ec02e86110d1e15c42ca8bce8d1f350430985bd0b6e07745e686d70a4a1ed487686951a6e0ebc05145958466348415681c71a4e16346a081a91a2a071468e87a91a4a01ec05e80af00ba184c2a285731a6e028c876836f0d2e34ec69a82cb0f460cf492145718c2616f42db8d410a4a15148768d36855b08cc690814b1a5a051468c85c10b6e) (ReplayFast.packedGroup 6 0x1d0c10e8e590d362e9427d81bd0382058c12d81dd0ade0ac234dc0870c260b2c34d4d279cbe39341d9805d1ba2140c19646b983b6150c72f861303e643b472683b3010e01ec6f68b971ba2140c0438b971ba221fc30990ed1c9a1ae468c8c73838e380243fc61321da21fc72646b98c2643b4726808704361ae443fc33d1cb1112e10d90c283e7076c2a18e5f1caa0ebc0f98e2b0896199e7038dd08897150c2258ded00f614043338e008a0305348b4444b80f6053402e8611010a2e5c1128dd103ce0b040b1817104b636bc0e29149035d07ce0ed85431cbe0ebc03d805d01461a543da86b70dae07cc4738ded0a8a0a54221c1dd002204ba0f9c1db0a86397c1d7807b00ba028c34a87b50dae37440f98ded0a8a0a540b581dc83e7150c6e881db1cbe0ebc03d805d0146110c225887f1c02071c0f944fd8a060cba0f9c08501461a5c3d186cd18e6181c8eb81e903ca058c0b88d95035e36bc28084fd04ba07cc85d487f810a1a4c3d986870a8601ec10d90c303c621fc6734d1d9c5219cc70a4ced81461a4c3d987430d2e1e8c39880870c260cf41e7837106520b2c1b64c71857a388a5e7c2df018a0e7a499cd2706dd150e309854321da2d4244ac1211c591b2628185708d5701746ea8e4f1c06390c0e3803f067601d234dc36d06e20f3a347c039011915c6051869b0eca1e5c2bd454383b611248f5807b00ba150c05186990f2a1c5c2b88de70d1e3894114821f1b9637ec333c1c70ccd1a3e30e861f0d1e08742c9468f88921aac72b45718c3a187c10d85928a8711240ed8e57087a111c8f5807b029a0174308868f0d92379c05186950d2e1a643da87a30f2a1b5c35487170a8601942b88e250582469c12d916b1ade2f3c6bf45719cae184430e861f052a190444a80c10ae2031c2c945719ca61884308861d098235fc2578bc68a87053430886eb1b9605ac638807b0c0e0a5432081d703ba0ac42ab85430ae11b2602e8085172e079c6e580250066058c0b88da70146071401e86931b2a1ecc27d86c923b11a3e22481db23d601ec0a6805d0c2202e41e283210d1e379c05186990f2a1c5c49982bd1a6124ce2248e57052a1904158825b12661aaa347c0b303b611248f5807b029a01743088b9703ce372c0b181711b4e028c0e286970f461b340d7825b058235bc1318e2483b7184c34781db010e43b41de836b06de39341b882cb05be38fc01f833b1cb201ec02e83a515b208841158e011ba2071c1194ad9874a18442c384fb079e43145d241db8d1e3954221844b18e633b403d805d0c0e39641d181db044208ac11682271c0237447158ded038e05ac05186950d2e1ed43d186d70d9a475c0ee914303de151c2b841db8d1e39640ed86110b0e13ec3478e5515b2347457ec3a300ba0b4c57e4d1d8a2a39325d2c05d15fb0cf419541db8d1e39540ed8e5895b339541d1807b00ba19c20edc68f0782393419e80ad01660e8c676807b00ba1ae46f680a30d261a543d987b50e861b5c1e78371069e0dcc1bc81db1c7e339c0f491ca8d7301745cb81e71ba205c435c8dae8d1f1a3c11680bf016211243098afd1a6238947148ad906dd2bf6347822b044202fc058843d088e1124676807b00ba184c57e8ba521da0dac1b7837105960b7c68e8dcf1bfe392c71d81c7076200fc19d82338466028a68ec07b00ba0e9c68e80a31c621a4c19f8d7d8f661d0c1e74ba580ba181c6388e531bf6372c1d3816b038e028c6ca86930d2a1a5c3d987b50f461b9c36b86cd046a07740d78557099615c257ec68f044e11246c2468f8d1e33b40a686210c26184430e861f15fa161c6be808721da0dac1b7802705be03041cf80c3018a130429790c7174a0cf45d5c33b1c752e963088bab09022e926bec6110d1e11240a686ea95fb16dc2df83c108352b661658d1c8dd70af4712468f8546053431086130c22187c34781d115b2021c87683bd06d60dbc2c38033004e008416582df01820e7c0618093018a145c293819f15fa368c69a8d7d1bf2045c3754ad9889233b403d805d1ade394c06983a715b12bf603d805d076234746d58dcf1b0637fc0e28afc9c33017419e832c9bb7004c194468f889201ec3478df51b0b36148c5468f9ca6379c1d38085172e079c35f816302e21a3a676c12d19da38641168ddb1c5538660a686111bb60af47154d27804e0302676cd2700f6184c70c8087077a0dbc16590e7045a38a46768d30a1cf187c70c80870c260ef41b5862106de0b7c1cf82cb004e43b4693814d018203148638d1d1c52485c6ff50c79a62485c6fc4e199a4e11240a686111c4a383e11682bc9bb701ec14a8ded010a2e5c1138df503ce374472a816302e236bc0e2803d1cb2017430883a31b2a028c27d86950b0e1ed41e0866324363932693c44900f60a546ed8d27010a2e5c11381e702c605c43478df5810a089c0f380330c260ef41b7468f80ba18447238e531b96369c1e083a7038a1a3a6edc2951b0936ce1138dea9b0b0ec4224807b0c261afc04383bd06de00cc1658d1d1bd6089c0f34d1d80f633b619e91748d7f01746f38e53010a2e5c11381e7067a372c0b88da70d73028c0e2803d04671a5c8fb80748353239c6f541539be6392a0a6c233035202f405d861319da05346ab90ed1be6458a0a6cced035208cc473919100ba05340a98143028a)) (q (ReplayFast.packedGroup 6 0xb2c1698e2d23b2395a375c3a506cb01ec02e80a30d2e1e8c39886950f6a1adc19e83a503b601ec02e85950651076e0a6861d0c3e0d940ed91690b250d960ed81dd829a484a0edc36503b60774668436586ca469c3758611029a07747078e288dd70d9430981db0c22053437584a9095607748d3833d074a0174701822d18e20ca416582d31c5a38921b2c1dd06ca34741b2821d029a184c0ed86110dd612a45d581dd00f60e947008e250582096c9008d369c03017437581db0c2618440a684a909560cf41d28e009c070e94308858709f6381a1b2c6eb03ba01ec02e858d112a0ecc1b2867118e70ecc190805d1c060b2c1698e2d23b231cc1964e2d8c263856043836e9c070ecc02e832f0a06373a1b2c1dd0dd6163444a83b30c26076c308814d095212ac03d805d067a380c1b280a29c0f31c4196436587660c8430986930d2e1ecc3d187430e620f34194832d06e20b2c1b291d89c070cf40ee86eb0b1a22541d9861303b618440a684a909560174700c2d3065231c639687b30e860f4a375c14d0c2202fc0ee81db077e31c40a68611017e077437582bd1c51371619e805d1b891bae0ed83bb017e07740a686110dd60e8403d805d01461a5c3d18731067a371616983288d57098c2a28b6c8cff0efc72544fd80ca087406044438d6e1b5c22141dd83b607741a583bb0d5613f433f91e3036718441d481b315bd19fe043861303b60eec1b782df21da38c4308814d095212ac1b583711b9237142c68df923c6071c01f805d067e01d433f87a30e8e0f526e2c61321da0d2c56f83a91c9513f635581db0c2207741dd84fd07660e9472e81b3010e184c1dd836f05be0b2c2c6807b00ba373c6ff8e3b02d6071c01f833b00ea19ec3d9865f002e034c69d46ab8c26076c308814d03ba0eec25484ab010e0dbc16f82cb06d60dc4876807b00ba028c34986970f661e8c3a187310d5638c48f1833f07992eae043861306de0b7c013836b0c3e087406080c502c11afe0f98d348d5701743558bab065107760ed81dd0d7e37146d74df3845637ca6e2c1db03ba1afc1d18db3882a392a3c4c2c3173d077627e81db00f6017405186950f6a1adc36b878903ba110c6d7c4151c8d07763c481db151e360c6c28d2703ba07cc69b4d858c2206ca6c1c4151c9d077630981db0c22053454784a9095613f403d805d01461a543da86d70d261ecc3a182951a4e05ac0ee834f03e6433469d4a7f80ba13ec6ca81c714fd07ce03d81f2951f0efc1e18e4e8f1313f403d805d01461a5c3d187310d2a1ed436b86b7052a1e242218c73151e0ca2639c33d1ca52a3e35b807b151d110e14a807b0a8a110a547c013025d1e260ed86110f122a3c72b83c303652a3e27e807b00ba028c34b87a30e621a543da86d70d6e0d54639822b227e0ca23c4cd8509fa01ec02e80a30d2e1e8c36686950f6a1b5c14a81db08fa181c3088d831b9637ec0b581c703ba075c8dc85570996152428287890f761f243218a8e9b0713f403d805d01461a5c3d187310d2a1ed436b86b70d261ecc37381db029a184c30883550d561b6c2548dcf1bfe071c25e91a91b0531ce27e807b00ba028c34b87a30e621a543da86d70d6e076c1aa86ab18e536166c2858d1cad361627e807b00ba028c34b87a30e621a543da86d70d6e076c1aa86ab18e6088472e4c7380ba184436d832f09f6161c72e46db87863972355c05d0db513f60ed807b09fa0d2c3558b971bea31cc56f83a923c531ce1d983a51cb92e5e1a5918b15ef0e946f546ab8c260eec043836f05be0b2c01990ed00ba31cc5cb8df503ce086c05186930d2e1ecc3d1867b0e621aac6c28af71b91361602e8329065e0cec2818dc498e7184c1dd808706de0b2c1a5805d231619c463944fd83b6150c27e8415179913f60ed807b00ba028c34b87a30e6213f44738de7199635fe20a8de49997239c1698c7380ba37ac36dc33d065113f663986b90db613f40ed807b1996349e20a8dc899970174051841515ef021434b87a30d9a1a4c3d986e700ba37e40e3823503d207940b181af04c634d227ec07b00ba028c34b87a30d9a1cc419084fd1b9647646fd81c70362005419744fd80f6017405186970f461cc416984fd06520cf46e744fd85a6017405186970f461cc427e46db810a01ec02e80a303b6086c3d4844b03c6079c0f481630db6105434987b30d0e01ec6d18cdd007a022236dc07b00ba028c34987b30d0e1b6c01e8af700ba140c0e28d948db71a4c3d9868700f61b6c66546b980f61ae2639c1db0a86395c63983a31cb931ce6f78085172e375403d81f31a8121d634b87a30d9a37bc0428b971baa017443a81c502ca06bc1318d408a8718441e18543036708ac0d945438a86105443f4c5f84c6359243fc6bf1c8e0e8c72546bf87560e9472945438b1a0f0c03d805d0c22028c34b87a30e621b342a186bf1bca199c1138c5e8d7f0f0c03d869b0d7336dc0f98d248d37184411385150b0d199e02e8dc91bca37e4042822703ce071c0b181b08a8718441e1805d0d7e0b4c197832909f60cf46d9858683e7034c131919683b7184c0ed854303e643b472686b9056238ac72f8667076601ec02e816b0a02140c6398d94856301ec14a91a70c2643b443f8e5f1c9a0ecc02e80a30d261ecc34b87a30e62349c03286990f2a1c5c34a87b50dae) (q (ReplayFast.packedGroup 6 0x28a124c2491a750d3638a86948563092400a88e703b6017403d8e29069a37aa124c249002a0534308821d0ce509261bb801504920ac46c2837519a238aa1bac8e703b605343098611055a12a46c18bab1afe0a545de85451b5d0ab63098e4d1bda397c8768295055a3952158c07b00ba005412480a30d2a1ed439d88e703b6184c30386110b1a12246358ddd112a388c87683751c4909261bb801511ce076c03d814d00ba184c308833d0d7e163405186950f6a1cec1248ddd112a38ac31e84a917563892124c6970f461cc434a87b50e761adc00a88e703b601ec0a6805d0c26184415884a917560ca433f801304910ac60ed807b1cbe37b4158863d1ca91afe1bb8015043a239c03281db00f60174309858d01461a543da873b0912377444a863d1c4a021c8ca448986ee005410e88e700ca076c095814d0c26184424480c70182221446886412251122634c87950ec611f400a88e703b6184c30887830c822f042448295095e35b21bbc015043a053430883770ce745ac160867304b601ec02e80a30d2e1e8c3548d2b064e045c6ba463d85a631721bbc6bf002a239c08581db00f6017430986070c22028c34a87b50e7621d46358ddd1c46225487683bf1c4a38ac1bac5451c0e2ef4626835b05b20b6c14b863d06ea0ddc85d4875802a239c085807b00ba028c34c87950ec61afc0ed86130c2233ac2458875052a2ef45e085450ade2eec28d8e4d0776391a43acded077e379235fc10b03b601ec02e80a3226e1a543da873b0d7e38ac44a83bb1c4a0b4c70346bf802a01ec02e80a30d2a1ed436b86b7226e02b410e81db0d7e0a5409a801103ae07a411e46bf91ce37b41dd867f8d2e1e8c39888e71996379a1a6c29501461a543da86b70265042e1e083c316a100560a6861122be0054714801503b60534085834d0b1a36cc1d98e5c869b0e84309858d23d6397c1d983af19f2233a085c01500f60174085834d0b1a028c34b87a30e6239746398d27002a07cc69d434d83b6184c2de85b70c220efc1e186db0cfe373c2928503177631241538bdc821701ec02e80150b1a028c34c87950ec6042c72c81db0915042e03d805d01461a543da86b703b621d414a8132802b1afc0858dc1002a05343098611183a12a42c684ab19a20cf4638834c983b076c03d83bf07860eec71188951c4a140c1698afd1c0e2e1e39787158f6a1cea085c10b0d7f0e941d483a30b1a2b7a085c0150216105435f46eb810a086c06046bf8b1a01ec02e80a30d2e1e8c398834d0d7e372235cc08706d50d3602e833d1a39042e00a807b00ba0efc1dd80a30d2e1e8c398810b1b9237146e5410b80f6017405186950f6a1cec36b86930f661a1c1dd83bf017e02cc0ed810b067a2a3c7238b8706b60d5c2a2800919b9042e03d805d01461a543da873b0dae1adc34987b30cf60f0c1df83bb03b6042c7238b871b120d5a085c07b00ba028c34b87a30e621a543da86b703b6042c14a8ddb0269042e03d805d01461a5c3d1873110ea1ae428187a91a322bf40e28da6802b076c03d805d0c261bac66b8595069a3704711806721da38942c6889501461a4c34a86970f661ed43d1867b0e761aa470382cb002600546ce8337066a13ec6ca8d2d00de042a2cac613074e0e8c38a434d99ae1bac0ed807b029a017430986110b1a028c34c87950ec6233c033834d1ba237543208bc111a2122414a84af1b6e35a410d80c701810d3630990ed00f6017405186950f6a1cec0ed86110b2a339c60e82951782380403d81db0d2a1ed435b834c983b1a643ca87630d2a1ed439d81db00f6307443a4ce780f6017405186990f2a1d8c34a87b50d6e076c0098135052a07cc70188748b2b184c87686950f6a1cec35b86930f6619ec0ed807b00ba18442ca8ce7052a2f0409a800500e6044471d8e0198ba380271dc14d1c761e0a673c61321da019c34a87b50e76076c03d814d0c2221d467386411802387c8c5835706860dcc6f04e3b818e055a467c6130c22393472786411782233c14a8de51c3f086c70f4e3180ba028c34987b30cf601d40038d949c3f02140f18da38476030266bc6eb03b601ec02e86130c0e184405980bf0742368c7158c6b1c4643b41e08e25112a028c34986950f661ed434386b70dae1cec70380090026005416c82db026a335c6ee82970a8a31340ec835b0c7a1574707c3752175335e22581e319ae07a41bc808c9c0f31741ab8ddd06f2112c66b4d9d8c2643b4712805d0c42187c1658009059e01d470f81c51b3a0d1427b805721e60e6c18c4e018c82395260ec6210c26184430f8ce70c8212241e58357183a462c225839a99cf39546f6835708960de46734da38dd601740ed8da3074201ec0518ceb0d321e543b18e01074207cc701c48b1a7933ae34a87b50dae1adc03d8adf10ea0d546754e01874237442458dd499d71a543da873b074202b405981db00f62b7c1ab837106e60de47218ceb00a202622cac6950f6a1adc0ed807b0b29368e1d080bf016601ec1de83c11c8e372405186930d2a1ecc3da86870d6e1b5c39d8b8706ae00241aa8cdd9bca112c0f18cdd03d202325c3c0ad016601ec1b8837306f238c466e844b00a237945c3809a9b1301ec02e800906aa01d46f281c50f52368a3c1c61d0c4213040ed86131cbe362443a84af0f0534761908329065a) (ReplayFast.packedGroup 6 0x1c0a6861303b6099404390ed06de355c018813e84cb076c2c68015029a451c003814d1aae06cc0338e1e83b7163400a8007029a017430981db0696021c1b5836f06e200cc01882cb05be44c46aa8d5f1a92474c01f833b07660cbc396872f0e6a1ecc3da87650e4e198c368830306021804003813b0aa6131c632805d0c0e46446a5816b2372481400b81c504ca09741ee915483b705342c6914703b509260a6914683b70c845e6800700ba357c6a48d590366140c16987a9065e351c39a8165038a1d9436881b08367001c8ae4015802a06cc05c88e703b6184c059814d027e00bc06583a11712096c69d8deb00fa465a0edc0071ab506ce003801503b602fc059858d029a184c8958d5b027e00bc06580dd03ce47840d941db817e02cc003813b029a184c36d83bb1ab6394c09f8545005e079c6f54015874202fc05c80b30b1a053402e8613002a076c1aa88e7049204fc01780cb01ba06f41ba834b21da462c69a8d0300fa04540518b890d2e096c67843758a360f121aac0150b1a0d520edc0bf0166001c09d8a8f082a0eec0ed85451c8d0d561d080bf0166053402e8613049204fc01780cb01ba079c0d9834b21da462c6e48d351a0601f41318115233506ce1d08007027601740d9807d01461a5c3d186a906aa15146e58d3706ee341a1aac05d1a82344c1bb8dd483670e8405f80b300ba06cc6db8d2500fe098c051919d23fd09261d080bf0166001c09d805d0c26355c6af90ed243a35643d4844b03c601fc6a38cc503d2028c01e8379239a023200ac0bf017202cc2c6814d0c260d5409f802f01ba09240de84fb22560eec19e83a1017e02cc02e8015036634dc683807d0076045457c4249817e02cc309814d027e00bc0f380dd019617042db828322560eec12443658a8a3492124c3a1000e04ec02e837506ca01f405186970f461aa4124805d0a063504689837784c647f21bac3210b6e16f429283a1017e02cc02e8611002a395c6e581b31a6e341c0b5807d04c604548cc8b9286cb37bc2818db686ab0e84003813b00ba357c1aa88e7232233b490e4355800e357c19e83a1027635242818355243a0eec15d4355800e01743d4844b1a8e33140e286608577001c6af8d490a060c842db85bd0a4a0e8402e86111aba190447180a30d2e1e8c3988e18856337cc8a38d5683df45dc33d4135800e05343098d531bba020c09a41db800e05343098d57026a37920d9c007029a184c6ac8de7026b46d409f4069814635f4349401580ba01fc3388afc800f07bc00a800700d206cc09a83a103b601ec3098dff1b0a373c0e382bb1512074c55441b3836607ba156c2c3173506ce0d980690742001c0ed86130b8216dc7148d85052a373c69d826305062d920d9c1ef00d206a46ee8af723160d2c1d685431bd906a61d08df50d3621fa034c01500d2469a09acdeb044a04d2034c069000e0534308822d0582096c03d92011a7504d60a6918280d307bc003807b00ba06cc03480a30d2a1ed436b86b7035238a400381db00f6184c14a8885026a004406781d703d207b40f58d0f19c636ac6c28053015a025a124d1f11ba901a603481ef802a469a0f2c16303ca07a48eb41dd80ba028c34b87a30d9a1a4c3d986e7038e48d2034c0690366001c0ed86131b9e07bc71440698366001c6e78deb1c52021411381e703c6058c0f480688367001c00a8dfe82a7015433c4007802a076c30985c10b6e001c1d083a507520e8c2ca8adf0366077406c815321da38946e582490a85054e1d483a507462b7c0ed86131b92388c72381c71bea054c5cb4249850634dc14a826316c907be0e3815281b3184c8d84007802a187430f80070b2501a603d805d01461a5c3d186cd03b6071c8a081af04b61b4a003c1dd06ca076c03d805d0c26181c308800711ce36141e183bd078231bc7238e4d1c46379405182950d2a2ef45e087b50a82151c31f86b70dae1cec1aa813506ae036c06c8e0e800f0d9412482ad002a01ec02e8611000e388c6e0869b038e37740b58a7f0b0e02c405591d703d207b46a1400786ca09242b6801503b601ec02e86130c0e184405186930d2a1ecc3da867b0d6e1b5c0038295177a2f040348135067e004406d80d903ae07bc0f582b11776132c2f085070efe1e043e387bb0ee61e7c27485ab1772319c27b8c6c8563145453f8dc8800f005403d805d06ca092405186970f461b3415682b11bca001c0338515066e0cfc19a82dd1bc10ac630882270d36161c27d8666855b076c03d805d016602fc1e08dc91c46071c05186930d2e1ecc3d186e70d9a475c11b81e90da6078c12d91431bc909262b6801503b601ec02e86130c0e18446fc8c6921da0f0434d8dfb1be6375c4748dbb02d62ef45e08a7f0146151c5dd86950bc21ed428386b70f0204d43dd80db01b22f82034c1db00f601743098ba3026a001403a80730a6a01a45df400780f6017405186970f461b3434a87b50d6e1a4c3d986e70cf6076c6db8ddd038e01d40028007026a06bc152823682a70a545444015829a0054473821d04920e84158837702a647ac1568895075e0dd2156d1eb03b636cc156437785620e841d583b106eb184c3088e591ca62eac25442b18742184c30883a507520e8c2ca8adf095237cc5d58e468493005410e807b029a184415882c104b64804124434d869a))))) (q (q (q (ReplayFast.packedGroup 6 0x16521bec00723e90dde0038cba86eb001c65b436f800e32ca1b5c00719550d960038ca686bb001c6494355800e323a193c00719050b6e0038c7e85b3001c63b42c18cb218e215dc71b00e10ac60f4819a825f01ec067812e855f1bdc3cd86e4855b15ac1084297838608d2142c06104c60c9a132c67b0f661a948bc424989520fb422d41358c8e1aea085c00d050a003430882b904b6042c006821f0c220af40a58007217e184c51e410b8216003410f8611057a052c03f81350f52112c0d281e9000e321c85f8c8f18ee034c021808902621a1c0eec7b30d6904d600381dc8217003410f8611057a052c05e80a9021608bc03f82a30c26181c6908d1518c60abc69e8d6f075a08f40f482491a4a04d45ef81d9189a2ef436c86dd052e0b143d187650e3a1b3439e87bb036a0d743cf85e105b20b6c2d54249801a087c30882bd029634546b78c63045e0a8c30986070896330412489f914360dfc1be90bc826b01fc30881350b0e13ec8a481b48493188430f839a801b00349168007195e003403f80071906322c02f922b18fe03340899147029232dc1d6916483cb0334089810883bb325c2c68545197504860038c9e8217017c0308d20801b075c0b1810b052a09240068121234d076e0b780148243048400a801f11ce076c06180810c46187c00a816f0422025a00ac22b00ca00520edc007193632bc31186210c26187c10a8c7703da2b54569839b03b5042e09080a391ce04fa00ac517037900360858e250242239c8c88265234e00546bb81e51c46018c05186990f2a1d8c7148d8507860034715410b800e042c65741a987460ebc72e410b8242099447380071936077408581a884cb058c124c24904bb001c65742498b1a0484473919111ce001c65d8c97075e151414a888b08861ed45a5423781461a643ca8763090d07961e08df2824304840eb41e3810a42e20ebc007190d04860908163800e328a090c61d0242058c90841a9800e32ec64b8c8b0a8a0a543c44163835204840eb8085044e079c0b881630c2202f42c384fb0436001c64991fb190601840d880d304c621f20d4c61f0c4604840eb8085044e078c0f3817104320794061802500f606a406083c1237a086c113808503ce05c40f181e9000e324c8fd91d683cb04840f281d68437001c64d41e5810a089c0f181e702e207a403d80070352326c0038c93191647ec03082c32281075e00381d7195d07760038613192e326c64590bf052a0ab20ebc12103ad076e1a78ad083af01ec0038c931966325c64d806107460a540b580a30d2a1a643da87950dae1c5c0eb81e903da07ac63b8c8f0102013c0ed80c3012d076e0038c8b05861bb41318c82829b01845af4121800e321c03d858d0242021410d81e303d2112c3d48007195e001c65d83af192601840038cb3191e31dc02183790277311404641218b1a04ec09f8121029a389444a8545082a0c843098d31147905362e085b70506184414a814d1b9634dc72b806102d6034c1318b7116da15bc43e81b4824304fc2c685b70b7a149409085b70b1a16f4292813f02761704141829503b6372c69b8e5723b2098c5b541db827e163409d814d852a17042db8283029906ce4e382a913bd05360038c9319061aac65d413f800e325a090c1211c4904ee8a88c408243370471188950a06151452a400d889212bc2434007829a451c0a6800d03b609240d9813f0c2643b4006800700ba16f42db8d491aae35340e3813b024214941d985031526216490341b3829a451c00681b3029a076e3088229058209d40038d508367092409f80071a9a35646a481b30746356a0d9c1c7000e356403f800d029a017430880a3240e1a5c0d98d4b0f4608b436691d5058104fe280800c82170f0c6c2401587420eac6f98e22801b001c00682491aa5003600a810b001a469c06cc3bd1b09003600a8613021643b4043834b000e053400680d91aae372409f81c701ba076a006c0150216184c8768087029a16dc2df800d027e00c41b783bb0835003609d834b000e01746af8d4d1a92474c1d981c703ba38b416f8d55067638c4336800d0361077600383bb0576356a09dc61321da001c0a6805d077a37d4716803105be44c46aa8d4d1aae35248c8803f0676071c03a867b0f661a4c05183a51ab5042e085813b0216005412480071abe06cc6a68d591a9201fc1d781c7010a001c02e80a30d2e1e8c3668d1504c607940d7413b91ce09240d9413586ca3502085c007029a042c09a82b1026a042c00a814d228e04ea0edcd3503b6340a09dc0071ab2355c6a48415000e355c34d8d4b02d604ec2a0854700fe35340e38c6500ba184c30386111aba2a0c6ca80a303ba1a5c3d186cd23ae450c0e985e504ba2f04222843b217504d60a691470269076e13181151ac904d608580071ab2361400a80071a9a001c6a481c7026a089c6a5816b075601fc09d805d0c26184405186930d2e1ecc3d186e70e861b3411a8237035e356c0e982a9067a0f3c1a78bc0826b0b4c003813b0c2618442c3852f1ab60cf456c834f15310056003813b029a0174309858d002a354c6968895010604fc913803101ba33f408a813500fa151471290ed06de388c1d08e29067a2be209ac015026a086c6ee40158b1a053431086130c3e00540ed88e7228e06cc043836b06de2f3c27e41db802a) (ReplayFast.packedGroup 6 0x328e2248356993f014c0804c9b8d32193a64bc3a3190d324e04282250181323e2a3867c99171a240444c8780be4592641c4f7034131fe32c845898ef10ec2b38569013d31ce0b381eb03b1318e1dc8c6298e33d4420a8f4a98df46840864b7188ce2dc4259409b818a026a636d0fd0e3d31ae26284e698d31a643e64c6788ea18e2082c0dd027103fe082801d01fd319617883fa98c70b9419a4c5d8d6e1e2a18fc5610c710c5618a8021063d196e32d8638988301441c682df062d307634b864e97c3120423084b49553154c5544bdf8e9e1dd427285a507f52f761f3840e979f0a9c14e4bcd861a103a5e0c5f708352eee12082a904d92ee6186843a976f1c3487e9236975717dc13e4ba588fa11525d1c6970f5e17ea3aec07b00fe11441ec875d17371d441fe4b97844a0af25c4c7a70bf52dc63b4876b0e9e49041fe859b0bf52d965b2825496db0bc42724b6b89aa134c01a4b658b3a17ea5afc3e708852d461f6845495fb08e46d1445188c6114257cc58501812bde85382c695bf17bc22b4ad98d2a191a569c61b0b2e17ea14fc243053d05c60b881e0955301fc03e854c953349043c5454d898e1532228c3d908a111762f7845c9527020406180c0951f00740cd4a8388e6111253fc051013124ae35c8e1505be0582474c0530341238e020805f01120794468d18f0d0d233e2ea81a0911700fc19d832b03df07bc039487f804644ba43ec49b07da110a43ac5ef08b50aee16182ba90b313dc1a483188f8f0fb4237848d08851f0e06e87c1828204e2022c045070a02323dfc139228a039422147bda37e1ab23ddc67b00e91ee63dc83a70762426a3dcd0a1074a42723dac115022e3d6a3d9cfc3074e3f123d5c0bb02ad1e8e103863885cf0ba417385c88f4311dc1ca428584c60a148ab81ae8f3f160c22c479d87b211323cdc40d06351e660b286cf133e06ba3cbc34506691e561d386b28f231a1433383d28f1f164431c478d88c218fa110c22104791e2625f86388f0f052c15b478588f218e23bfc14b0efd1e0e0aa865f0c011e0616683288eff08b486847798d461a2a3bbd1f902a91dbe12182988edb09940384767806606823b2d1f30ec74394300420d841a082c31c475f84b60a223aac6b30d3a19ec39b807500120ca23a6c92b23e51d2e359915884f747cc13d81308e6b1cd415b4741804a066a39fd1f700e91cee1e0873985ba0cd239ac22d08b11cc60f480968e5f17bc22c472d81a647ca109c0410111083e1098635041d1cae16e834506351ca602780c30416025a393c64b045a0afa392d0db09d91c8e27b831a8e37034c345919f0212096c15b471985ba0c6a38bc68b233e47ca171c61b0d560b1a170c2e305c21722389c6590bde124c22c47078cf6463c8f946fb808607c437d42818bee0a0a13cc2790b760a02380c0d3021d1bee03c91a4827701e409d46ed80c23652373c60922651b962ef921e8dc3019c87046dd85ca438a149c07d05251b6e1d38e0a89170ed424545ff80f217fa36bc05321d51b4e1d28ba48d1f01e434746d18c1e488a366c60922791b1e30491148d87184c86b407580ba01d2038c05d00e101ce02e807280ef017403b454f8c16153a2a6c60b0a99152e305854a8a93182c2a4444d8c1a1132275c5cd09d513b62e684ec835f01840d7408d80f202320ecc07d03b104c603d81308657018c195408980f202221acc07f06b10ca60318328865f018c197432d80c60cb2099c07b026506d603081b4836301840d8410f80be043a086c05f02190d5e03f835686b701fc1ad408b80f2022a12bc5d104ad09562e8825484b3174412c43ff8b9e0ffa201c5cf080510062e7840087fb173c1fe42538ba2094a321c6090c850a66307829888a31834228444f8c1a113a14fc60f053d0a76307829c8537183c14d43fb8b9e0fea322c6090c891926304864889df173427744e58b9a1392273c5cd09cd1afe3d587a08d771eac38046b78f561dda326c7bb0c991ad63dd86e08b2b1e8c2ca46a38f461a8a359c7b3176d150e3d985428d571c9439146a98e4a1c4a352c7250df51a6e39286b28d331dbc3b646978ede1d5234ac79b0f191a4e3cd87848cff1e6c39f46798f361ce2339c79b0ef116ae3e385aa876f1f1c1db466f8f8e1e1a336c7c70efd157e38c855e88db1c64236466b8e321e62334c7190ecd199e38c874a8ccb1c6439546638eca1e5a1f1c79507c519863ca87628cbf1e5436145478f6a151a329c7b50e5119463da86c68c371f0c30d464f8f82186a326c7b90c35191e3df861a8c7f1ef430d45ab8f3a16aa2afc7910abd18f63c7855e88db1d7c23643e38e9a0f8a1dbc741076d005e33780168c0f19ac00b46018cd2005a2cac665002d151e33180168a87197c00b42bb80ba0aea280c22503cd042602f810889fb01945c444f98ba248ca274c6110e0d122604290f886cf021c1b3409f8102027a04dc081013506ee03281ba86d3021c1b4436d810e0db20dfc065037d06f603281bc838301940e041e7810a079a0f0c08503c11176308865288b7184432744598c22193222bc6110ca1115630984568897184c22c44458c26116a221c61308a90cd603383348133020404c40978102025a04ec081013910ee2ea84f8881f175c2074139810604e209ec08302790f16309845c82170d2c085437f874a)) (q (ReplayFast.packedGroup 6 0x3340898ede90af016c03d80d322e51f66032802700320c6c21b8c410a4e13dc08882190fb2215c74c87591d61215e42b85031cea3af403c91668fb3237445f88df10c6182c2e784672156155c5c246c9817202d4032805b004e12a47728f210fbe3aec03d869d0e6e38546718f1a89eb0ce419e83c90796389405c80b5004613d477b8f0f0fb6398c25487d90c763a840328edd00b601ec0f98f030c961b247884e63804600641f3847119a6103a464c023003203ea3edc339067a3a8419b843721a604440928ec71cba03348f986a70e2a1f6c21c8dd71d6a114c785887f85a60d5a3edcea1016a008c3ac87d9a25e3ad23acc07b22cd13d619e83c907960cdc7128e6f086e044427a87591dfe3a7c3eb849d0fbe459c75947599cde0cdc71283cb07920cf427a85ef086e04440138019063613dc29384f10baa3d6c03290d3024a398c208849d0b9208fc3ef87db0eb239fc73b87d91cf11f6e0328ec11d2a3ab43ecc7d922cd1d6611f802700320cdc18d84f70a4e0cf41e4806509621f6c74c8e970fb2011c0b28e93019e1d623efc0b510fd1d6602d8b4b0d3a151c39b83250eb11f6e19b806500b603348f9919f0fb6471c03c807f1cd2310477047db819a08fc3ec8c868eb322fc46f832f21560b4c3d287590f3a23223ecc07f00f61f7c3ec87db08a213fc28285cf0c1a0f6487f4e6380b611647548e8f0b1a033476b91f30fa6468227ace25086e0444033806509ea3b947548e631e1240342fb82830b8e106a731c0b7016a0af227ace25004e006418d84f10baa0c5c27a8f5b017202dc05a8411082e12a42e484730c720af405c80b5095210e420884370222009c00c831b09ee149c18b903721a604947318ebf1cfa3a5c81c8dd708a63aba81bc06500b63b6c74f87d71dea3a6e1318c6e9cc702e405a84a9082210dc088802700320c5c05b8065004a434c092903704b640e462081e70b0e0a840f48e631cd239fc76088e31d31398e02d8165212639dc74d8e63008e01f48e75093821a1ab48a990930a0606d2849cecf1d22238c73a5039816a008c09c8a82a06f008c012824ea01b016c13187d518dd3d6e05c80b50c22184c25483749cdf3d6c737500b8f4e3f1688e82529eb73894779c42305213b5e0328ee51dae070c7794f51831e13e26b7cd6f215539be19c833d1dee103473744f5804e00642b184f5063139be1e48e6f016a029c088815f1c8539be74f8e83019a3b7a3bcc08b0ef203ca3ebc07900fe1f5c737838d1df53b7e64384230fa13a1e72b8ef89cbf0dc418e4e5d80ce397419e833f1ef539760338e8906723a1a72cc10722d9395e19e833f20ed395633d91770651394e2b486389c9f45f4367488b859a222a726c06700ca3b7c80581c9206d392e0328ee3201a072481c4e479aca094a346c68d0469215e0338ea31d2e3aac74e85030386215a712ce250222108471586051c76390e7218e471d06044c74f4e479d8a390e721811702323d22721cf57022a3e4a71fcea702263a3271dc02300320402718c1171ff138ae05a80a702b138a675482631e11389621687e29c470b1470fc6ab0f9d386600c80250ace15ac0d14e0f819a321a705c11702323d3a6e2cdc50fc5381e69e92369c0701bc7624e0180ce3ecc77c81171fe537fe0e381c5202137ee7da8efd022e3fda6fcc0671df2071c82e4df3803200940d04d378c6234da6f7c6810e660cf41948009801201ca6f6c16503611cfe39f87469bd7437c19a43c187820cd23cfc6570f3d379e1c68de585be0d9a6f0c0c7097a05726eec5f108b51cf61ac85770cc61cf26edc05f247921f61f782ed0b910d86239836110f9375e069811304f5375657b90aa9ba30ef417683689b9f24ac8674dcb8cde1bc26e4c9bd120603b45164dc5900e03b440f4dc18f4e1dd42724dbb8afa17b422c4db787ca36ce2fb85c89b2b15646ca4daf85fa36ae26384e49b4f17dc2158d9c9a87166c2ce8d429b3b0fb42218c630835365617d84e49b131184240844c9aab17446aa4d85a06641042a290469b07182c44844e98bda13a26bfc2a308b535f664d84b49aa311dc6a84d778d2e0fea45cc55d117135be3d3911d246d35462b18d5090cb15544324d6d8102006c042802b0342085a6b4c081010a085410785691a55359633986f69abb090412a4d5b845e164a6aad0d909f1354e3d3911d09f1354604380810735353626384e69173155c45c4d4787b20ff269dc087010611c469d4d4387fa350612a8d3d8d4a1d5a69dc3e70889143e28785c89a6f233c10b4d358c8e19cc2724d3189a21722696c2171a57006c01581a095b32b642a54d27810e020c692c3ed093a0f1268cc5df1a31348688087ca9a3b0b4c6474d1984da34562fd86770f61344e1f684449a1f095467ec6a519f9341e01c80730b5e1a3a35fc6bf0f952e6e5cd863e983b30741fd4d038b9617ec3d387750c9a167c2734cfd8f6217ea67cc22302ee06f2678c21d19d505fe0be817f0b9133b603e923c99d705bc0de4ce780c205942a1479785ba1e5a671c3af05a6140c1974cdd86d2385466bc47316a1334603f83ad0d65332e2f08644998b031c0a180c09983031c0a280c099773fcc82e90710286087c15b4cb7a4421e92659d0b50bf532be17d834f212507be0f7832899570f0422c4ca7882a0ba422c851d0669) (q (ReplayFast.packedGroup 6 0x100c2318643118a127446c477783e60cdc01380190fe212dc0f985050eee213c42acef706723bf2427c72703e51dde19b802700321ddc3f8c40d0a4e0c6a3f7c1c520411dde19e87768fbf0494427477780ce215403787f30a1f049443b450583e612c428284b70846213a282c1f300ce141216bc7a7223a35720f9c2d703e6019c74484b7109e12dc0f980671f020b5c21180671d1239740328f6b066e1c8c2878f6285af07cc0338e891f020cfc72e8f831e9601947b584b7066e12f47ac811705ae10bc3918f630eee1b3a16bc0671d123d2c7c184bd1eb2045c7ba86050ff610743f78493091a1ffc3f881cb08c61e9c3a7840283e707cc25b82d706760cf43ef8f7c909f1fcc03788548fbf1f7c3ec8f648fbf01947b6850f838a215216bc33703e60cec19e8f89083a01942468f4f1eda3df439184bd1eca1f7c7ae8f531c16034c16ac2650d9d07ce0f98269884e38920f9c4b71d1e019473f8e770822105c1348493091a3a341d287df1cf201ec06981f3232e3a1412d8adc84d331f40328e7f1cee31e419b805b0fba23547468e5d074a0984748826909f6163474080651cfe215429b81c309ee39f2134c7dd11a631f40328e7f1cee31e463d82db00b609841348e91047e143a134d1c723820cbc00982d705aa465c13484fe84c3140c8e391c1065e004c16b82d5232e09a413084ff8bf616ac3d244b789560d5c25b84ff1d191fb639991c121ca471c00591f289ff12ac27f45058e4e3be227fc8c906ae12dc0928efc81af131c2a984e681ab016c5a5923d0dda151c8a9850509fe035406b81af0b5639643d285fb0ff5056605a80a702b23ffa25bc4b70fda1c9e09288c88a17447412c44b786ae019c7c087ed06ae0cec7be850b109e12dc6f98f64896f01947b68f4f1c4a07143938f6f0fa6216c855858d0f5e3e2c34c83b322fe12da393cf8900ca3db40b281c51e9e02d44528f5d1c162d643678c5f04b619ec7bc91850e4e06c42818f8a909f01947b68e25061a13dc7b281c510b6213c855846921e9142e19b833b1efa01947b68e250e463d940e2850a914b049c71547ed86ae3ddc3f681231c551fb619b8e250fda0444700833b086e22862068fb1022e3fc23f6c7ed0fc521de83f8851867641ea3f6c42309611c8e01380190e45142e42d8b7110a112c6011801902050d5e19b8f5b1c4a019c03280270046006401283570962383477c903f1f66420472b850b1eea103421b831b0222105c20884f109ee172480e86cf0cf6463c3f6810c8a1712c403383571df2395c84083cb016a03a443b867d0d061a2437788a11e7622942858de10251142e1ab806709623be47d9811501d2142a452c06700ca40fc053801920ba37e439882349143019c77c803b011521de0338ef91f660454032903f0d9e40743ecc4f71be513d603c8039239d12c627a833f06ae0cdc71280670fb2044443b8e2b09623eec08b8ffc863f175418f48778fb2044427a8357016a029c43b815910c521de08c811718e1218e0338f95022a3d6242bc4c70feb370485547d989ea0cfc1ab83c907960cdc0338065004e006401287d90a16108c3fa831b1cba3eec8248127019a3ff48bc86a721ca1a2434086cf23ba409c8318857033d1fd64318337004e00643fa831690c70cfc03380650032009472e8fbb2092049c0668ffd22f21a9c87286890d021b3c8ee902720c6066c42bc1e9040a1a3c7a047f5866e159c2ea8f5b1c4a02dc053806700ca13dc09387f51f523f847b5803b019a45e435390e50d121a040388e4d047a07a42c8868f1e661fe61c887a28feb13dc27880670fea3e840e286cf0cf6016c3fbc7d30d651fd609385d500ce016c3fb81e90fea1b3c8168fd91ec6105c20880cd0b9245e435386890d1e1fe4796902518823a6c03f90288ff309c414447f580b61fd433d47f7816e029c03387f70cf61b3c7b191dd047a40523fbc05b0feb463c8f9800b0d651fb612d824e8a170cfc1ab83cb066e38943fd87ed21561e9c3d687a50eea1a4c856850b0fea10dc3f4c3e50fb711e45e6450b8a161fdc3ed856d0afa1ffc2ed86428a171774262850b09d607143f447db80ce01942f98525098613942a987f88fb304943f146c98be614da27ac35700ce3c5c36483c909ea04440928e8900ce383c75146c980ce01fc03d8f131d6e114c3ef44f580ce0d5c05a80a709ea056476444f586ae019c7518e25066e10dc1e488c910c63a22258c125081a10da1abc3cb07920cf427a858b066e189c31486570d921f641ab84b10fb50d5e21c806500b63b9422983571dc120e6093815e89630fb421c883908a612c475588571d4920e605b80b500ce3c8420d85030bee17cc15f8e2910ed12c621c8027003212c4211831b0a4e228428188389143016c78e835780fe0b4c1a68356896310e471280b5014e10dc0af840d09623b3c765885785a6338c5c38356896312c442b87e291330a9c890485782a2044c45088a518fa31e47488e8b0bb6140c169873d0a7617f23edc339067a0f241e58e25016a029c77b8f0f0fb6114c211839502be1fb444c81511d8d1f6619b83c9067a0ce427a86270c5218ac32b858b0b221b2421c8f5b1c4a02e405a8b5104921f6475088571d691f6621c80b5014e016c3ec840d0846057c45f8e771d26033c03d9172917f215c7568e7910c7) (ReplayFast.packedGroup 6 0x82400580b500461814130847308f244bc7e68dd7108a207c85583d911bd098622f8209029a0cec19e86051c6a38e4032904d014e016c00c80991e8601e4416884521561ebc34c84b30762237413090670b1a4262398c86d1c6d1c9e32b86388413082400580e91c8604443bc471b874a321a104c209066e002c74f80cd1dfa05341d283391dee3a7c0138019190e3b7c3eb8371062d1a8e0138019072231f2104c14d067a019c032820910ee410c36787d92041082633e82090d46002c0a6833d1f6a033419b86a10d1200ec01380190e360c5c45e83f70e4e3cfa38dc371071a022c79f46a38016053419e8fb5019a0194821867d0cf600ec19b805b004e0064842807f05a6339c3ff902120aa1c8c27b8409063220e470c839a8ca303348f94209829a0cec19e907a829b019c42a8209029a395c83f414d8016019c1048fb310aa0454032903f003200940a6867b0d9e320c80e414d8412215400580671f660454066814d20fe1a8c25e9081074e1944151814f231e042412d8cbb00ce019481f805b038e1fda351c14d016a029c0ae465180ce3ecc032903f00b609e483882630faa466a179c25b021108263e8814c832b049c148414d90aa002c033814d032a3fac17988bd114208240338d7b06d61e8c1c886508b1f163c3d142f380ce3e5406680651fc203a4431803b066e016c01380191e5201e4351868b0112022c0f483710e823f6436781650cfa151c35082f301e63ff41fb83168d47019c7ca80cd00ca3f84074886300760cdc8fb86a30d9e03cc7ec83f70e4619467fe833f20010656005814d10aa019c7ca80cd01d2218c0328fe123ba19f432886a10d1200ec07983f7200201940338fe1038e0cdc053802700320cfc3f88723062e0c6c7ec837109ba059404581950e623ca20a6c14d10aa002c08c806700ca1c6c8278fc120d21f8e0668cb68e372154005811900760cdc0338065067e0d5c0aa86c123ee1a8c03888c50fc647747d4871b20911f8e03390631f5a1c6e39180cd07ee03ca1abc4ab06ad053642a800b00ce1abc3f18fd100ce3f0408c803b19a2019c7e08065209e02dc05a80a70d9e40ac11e82050f5207a47a290570112053438d908e8fc7215400581190fc63102668c0cd04c932de13291dc98fb102418b4c4186ae20b23afc75f11c52dc60669178918b23140338e4d038a405246cc067003200944678da08fc710a43f1474180321d0242dc0b7014e08f242ac06700163be43e88ec910aa12ac0338ea3019a044c8f9919f0d82055242ac0671d46002c77c87d11d92033408991f3233e1b0478a815506af12bc1ab4839814e00640ff80968fff01f40b585468ff7010404547d1824e1de605a80a702ad1c9e02080f28d5f02d4011813887a301043bc41598b86103a008c47907ca103a005c0110016019c1e8800b00221c9c0ac450f80ce13d67638ecd06723b2225bc3391dc5101e73983391ce10f4642a8ef8865f3a840f9c3391d4d056672e8e8c8023056419f801100ce41fc3938f80835f098c5ac41ad83e202320acc0670016004483b87271ef503563d690aa80d7121c33486ae80230cf419d800b00ce3df428781f308fa0cf419d83b100160cdc033806520f63efc71c8e35209a181442d8437080e106c2fb85ef02b2016c08b87d10ff6403446c87fe80170cdc013801900220c5c2118019066e009c008800b0c0a0c5c20281f308fa019c20d85f7051900460058023003212dc1e882db03e606bc1d8800b066e21b40328e8d0c0a3d3c7b68d0d1a1213d47928391071a0e4c7c282d30f463dbc03f81c700b623748e3811100d6470406a832f002206b48cb47a3816e029c11e85058b221e8a27ac37100b613d21e8c1af067a07cc1b883b10a0a02e402d83d10e861d8466886b3090e3a2c03c84391bce3982282c00b035e0cf40f980b5014e12ac25788391cf506be00581f300ce14147c081af095612bc4528f58835f019c7448605074e01947b5833700b6009c00c8c4116e2471c34e91f72406199c0d7831918f30dc41e841af89ee3d8c0e281650d9e06bc0888c7184b60a2a62fc69d0cce0f42620c439074e016c11b80a700ce006403c807f1e463dfc1c6809896e302e4033807900fe3c8c6f38f7e8a0b141400547df83a6428a33ac6752155002e033800b081a12c67418f75067a3dda005c1f3066e019402d8b71076212c47bb8efd1f6a410c39187df204237ec7fb803d038a01c433d918f22f2002c72744b196e20cf42588e8296e3019c2588f748fbf048c3ef4add8b8e16ec20d48df8cea0fea46ec1c70d66321c33d800500e1236613086cc91ab35942774799838a1e62469c03d03e21a3c2d78070918b08bc0e38e4c917f32dc0e546e9832a08d432886e8917b029c00c80989143029c00c80968ddb070c376486d804e00642eb85d506351dde085825c8807118c6a341f388061ddc0f9485b883a38ea427ccfd246d1fce7fb833d1fe51fc67fe833d1ffd1f7e2068e3a8a0b10342824777883a12c2282c1251c7512de206812501f9100e0f984b7066e389446a85050eee234c2ee85fb0f4e44743a7840306761f7c3f884370fe638ac45047f1884622f41ff85a904aa21b2201c1f30046006466984b71c4a23543bb88d30bba17ec3d290ad0f4e1d3c28281f300ca3b6c77f85031dfa0ce477b840d117a)))) (q (q (ReplayFast.packedGroup 6 0x14cc18b4eb39d6628642348a2a9d6711ac2338a1c9ab715b46ad4eb1809e0262757c5551d5b177474a4d43845e08425b8cd4316e13aae1f68bc09d53149c4df4b258ade2c92753c5550aa6308a752c5cf11893a6e2aa8553143d3a660c78c6a9d2f174446f4e958ba217f2749c2e507720da2748c56f19953a3e1de85869d1b154c3264e8587b237ea73dc60b098e154c73cd0db09cd39de120900a9ceb049c13f4e73845a164a738c4d11cdf17cc2e448a7858619044534e678c22399a736c23f1bcd39ae88f90aa9cd3182405c47dd810e00d407d87dc9ccf17bc2e44e6583fe0e7a731c42301f539863c586b71b5539762e585cd16a92b7e32b8ade9cb30a9457b4e4f8caa329a458c00b116122b600588ac912f002c44b4e4d85522bda725c147057938ee0188021020138e607482549c6b03b412a454d8aa61532715c2911b2d38a62f182a90c8938661768e149c0317cc2924dfb8c16132c2ee84fe9bf344343b74df5a46e447c0e547cb877a089c0f380331c291cf639e87ca9be7443c3224b718bf61e9c88e874f16e1379e80590aa9bc31e9c8554dbb8c9a18fc3d390fd16c936de21680fe9b5f18147624d83885a2e3a6afc0ed1215356628587a69aaf0fc42e44d4b86920c6a6a4ca03140a27fc2b786cc9a8f03b447b4d378b86039a68ec481117d196e2e9865a9a1b00840d04d098cba130267ec5ad0c71057e05d815e8a9f132c2b7854e99db02dc01a42d785ae42a257bcaf72151338e1888cd3833210ea668c5cb0b9e2d0a662c7a7039531be02f8c6e920303b4480486b801621aa54cca992155205e0058816997734f412c48ab801622aa65bc15111e1329e2f38456993703740814c8f89a23672372c2a50dc931f60a0815c9883089c2c94ba78e7a1c325b8c3fd0b52095246fc6090bb617f2462cb85215522f6307860b16251cf692081ca875f0ebc39e48a58832329a42cc05710b11b9630786e4914318b469b41ad808606b243bc5531b5d21b62eb8db690cb087c66245ff807217fa197c149065d1c5e0a4871690c70aa4363475d88c61d720f2c05f03c91b0e00386c28fb301ec309807f1ab243b46ab807d1a96239c6a48df51abe16f42db87d890b7184c09e8031228a02f470a8147001906c628981b090ab157443248398c1e360a3ffc6571b751fde32a91068fc71ae41b483e70fbb0b7c207429f80f601f414f47d98a06149441d47d78c12191a3eac18b0ab631aa3e9c21d03811f46017801d03411e8e0b781be8f1f003c19447798786052c32584a88edb12745a8475f8cb2115a3a6c05302051d06231846b14351cc61f384548e470524082413b875204ea38dc4d900690ac62ed82b08d5f14541e0448982ee1222197c3bb08a612a2192c325065e26440c789a2865f06240c589bc864b25cc4c3819112e9082601080fa836316e42d885bd0b86449c10e81bc829b014404b405b8ab21392005c2090e36229402d814d001606c474a8c411d4d06c645280e900ca00ec19e832f1f561f647d181c51f32382c367867b230a01947d5816503620c943578f8f00f6033c673471b84121814376c42905210cbe197833b067a3efa351c479081d163e19c8f1e86af118c1ec83fa856344ec321426182ca1bb202dc00b0412016c6e280a788420a4202dc429029a002c104826100b6029c1d281270222033415883570fba321a1c5d11b21550ac61d280cd1d9601fc64340b9993612e2053cf19075601fc0888e0e80b70ac419b80270032016c211831680b70cdc1588027017238b443682610222002c066837107120e2c1c686a3014e163c1308209024e053402d8e731cca0e941ab8c5e814f02dc053807d00f239ac3c781fb04791a8e158838d066e0984104812700ca1a8c03c8e731cca39a473683570fba10bc3918e6703861f4a351c2b1071a0dc41308111001603340a686a30e3639ca38bc453225d1a8e088800b019a163e38b87fa8a1f16cc2d6841a880f066c21d42b1829a0984088800b0a1e02dc01282b100fa079c77442b19e1a012416682b1019a016c2c786890d421ffc2a38ee902ca3b5407982f901162e9c203458f8d4e47ca287c2610412049c287811100160d5c1c9c39302a912de0b6916119d90e4e066874c85ab43948f942b180ca12dc76e4261829a0cf419d800b0076001c104812702220cdc032873104c20e4c15882d5209a3344038858f0fb2392a16ac33706760cf439887e305aa334400386cf0b1e405a16ac33706760cf43988007019a1f642c78cb720cd0ac619d833d05aa0ac43ec8f42856300ec00c802516e21a9c34482b101110b5606686a3067a019479a82d51e5d1a8e302833d00760334351876d0e82392a351c605067a00ec06686a319a2477480b874190b607a43af4393866e0cec19e87310076033403380650fe23f941c98f2b0fb21a8c7ed439387261f647ed439380ca3f9401d800700b6059445e8393071a1e8c8018fed00fe0b4c64791dc8d4705940e280790d9e19ec8c28ce7064a06c2130c00b029a0824214833d067600ec0938111019a0cdc033806500b6009c00c82610fe23f9420486a30e460c5c7958fdb071201e436781651a3a400a130c14d067a002c066833704c210243519179004e006418b83710076019435390e50d121a0404580711e6a07143918f2e84c3117c0a6833d0676) (ReplayFast.packedGroup 6 0x90c87c510d861a0e7a885c18d09f14426307860b17a5441e18483e9081d44062ae8557175d43fe2ce91109aaf07ac3b74b61a1ea2d822f9c5f31aad31b61538c6c9d6b158475a40b98aba0f2c23480b8a1af021c86b50f58c2643d287cc2a7053508f605280b10479227e44f81caa1eb02dc6d9c3ed1b650926124844aa1d7101c1b450e3817e438a873c1d30531088685f8220a1c702b411e50e1880e385286fc147225d2a3e0178a8ea1af0b7c01a4eb5803e00cc75a47b9875a1ee2868cb5b1595431e2a281d89c5b38b400642eb85d60d9a37ac6f504a5111e6278ccf088e0a6a668c5d119a1424e11481bca10308b42c343bf877e0cd2834c5e31775419e5ea82a517313bc615382c698db3e8c63684f895673bc4833833b20d11fce3f98ec495372a6c55983cb153d17d62fa80b70b912dee8408b7a875f15141d74ec988d23b226ffd0931da237fc80350c5831213e260ec55718392d6e58a81d316b5430e208841702e942ee2fb8d569d0b172c74240b7849642ea05ac065016e02d285fc0ab015a161a84fc2431bf7172c6fd5093a13e424a85dc24d006942e611581bc91bb018446e50b585220482830c1511ff311a485a4ba1a08a3bfc8308fb716b23fe25bdcba105562dea85ac3cb09712c965928b26870f15541c3509f8392070c76d509d8bee0fc412685c898ab1de41404c478c92332c623848118a9426e2fb827ea133090c6f35097854e0a6249ec2a51279424e81a8dff1dd50b8612782e082030154080508185520a9c5b75077854e0a649238648a0bb037c07085c8a0470fbc1774df989f20a9c6fc501f848609045b34d539aa6072a808c1ab21e1403e2c682109f7f2acc0d58c54816b02d415e827892570fcc1b4435fa19e24ac1af90d49f770bf478548d591aa094a750cfbf1d420cf47dd4f9da01e408c2a2901e8a93131c2a44933877a24ca0d7ced11f3a401c8089019035e3f5215fc21f057d415e15482c4a0ab0bfc82a4e1f9c3e1912578c47d15e1415617e8bf691bf172c7c188df1721413e7ed914ea09b0ea46cc504981d23e827bccf7909cd1c6e26b871aa0730c1420744ed8ab613b206ac0d509cd13b62e681910c7e1adc87e825904a603a42d384ed081d40de2b1839e8d6b1ad438e4afb8ab6154c57d502d88ce1734462502b8cae115a814c65708b5035633980d4a04f195c6ee4e619cc2405225bc16b096d13fe2ef84fea04b195c8844933810e24ca71ac2411c6929b60c88a6d159913b617884eca02f158c32d5015898e152a6a6c18f1a993c2e3058f0aa01b062c487500b85fa0d5a6a6cebb1aca35327ffce471a993ff68898fed98da0952572c1ab0a112b8e5718ae49cf7173473d4feb809a04027f2c34b07293f862e588de9d8f0544763861a9fb70eec35c4fd987de17227e8c34b05e20e527e6c75106ad3066306860b183135060768d4108053b261e58ec89f5b11a42338b309f5718243058c60974719343e4864896730eec1b4475381da100a33fc47d08ad0e1e1ec834f05f20f2c1fd83870cfe1d4a570c5df17460d5a564cac90aba15545744ac9982a155c5704ac395862ce4564444f87b2113a7c4c59b183934c62ea8d3095a7182c7c445fd95a61a9412985a30b3a17f27d4c2410bbe09aa7d1c23105892e4e2ed85df0bba2e4a59cc55d1671325e03f8c96830313540c04fa18ba2442a625c60d0c16312a569c7b115a51c9e2ea85610e4d3e6616f83689f2b176c6874f8f9f1e15542ab8ae69f1f2bec2ae8c289c730f5c2d48e389c47388c3224e399c72103a7c5c17503353e26304860d18993e160c48eba9f07177c74a4f8188d2288a7bec2df06d93b0632a8ec09b7736ec2cb85a31a1d3dee85b87a70b4e3f127bcc59d1c8d3dbe84b909f06763c7a6accd5921553db60c7898a987b35946354a678322063c5334c1b983611942308c1e983730f42348c1a8c87120432144d98bea13642e44f6b8322063c5354f659492118451f4f638b9623127aec9bb08c226e26ddc5cb1b753d6e1e584b29ea7410c0e38efc9e9f27fc7a2c73d0c853d0e4fc846113f53d062e585fc9e6b17ec2ed85dd14b1309e2ed85dd184d3cce0a88908955f062455749a38aa6155c4d14f2f944a11a45244f2d855242a472687a5095a42b43634f2b948611a450f4f2993f63c9623489f49e47292c2348a269e4326ec23489b49e3b11c41f3805700a6103a203c561080d3c562aa855318253c367868a289e27446c2fd4f11a1ea072a786c461145532ce2a98cb31b5535de610914d0c851dee6bb877a94c706440c78a629e17436c6d54f0988c611ac5994ee9837614921fec0ed07f93b9617e83fa9dc71adc38f4ee180ae0c6a321c56f0bc2190a27fc24109fd3b7e17f8bde9dbb118c2338a369daf03b45b84a6d831e29b276ac46713a519b633687a49d9f09042f285aa9d9b0a8c88c4ecb8a4e27fa764c15101713b1e355870a9a6317dc69847ab818e1eac11e4c1d8b9e307273bc0ed11f12ca62b98e0e8eaf39dc854469b88ce26ea08fc7570d36047a592cb2516513b062f384589d7f15b42c94ebd83223aee12082529d6f191c34a8c2095c7154c5714407806600842034c21899615bc2a44ac38aae15545614af1829e3422572caf10ab615645724af195e215746104ae38aae1554571440785da0b7c2034eb58876)) (q (ReplayFast.packedGroup 6 0x44469c8707021200c400e85d50ba6175c8ce86cf066e373418d85370a3638dc195c33b1c91084e2e9829119f50426658801d006217542eb8d4b0cbe084c11c8ca524421d2401785ad0b6a163465c83a9021214bc0de8e74821348843a48c8104b6044406585d50ba614dc27d915319520b34195873321ca04228a9c023005216b42da851b05060ccc432465f842600749108749006217542d685b50ba6175c19b831b0a6e329419c8ca90a3639d2109c01d24421d24640825b0baa1f446468111019600c42e985d704260cdc18d85370212329427d86ad0672454c654851b192205940da42138cbe084a3a4c5d30512327232fd221024a3272109c5d50fa2323411d801d0062175c32f858d19720ea41098745079e0dc418e8ca5070a026463a4213997231ec01885b50b6607a48e88689042631d40fe8c9502ce07642a28cad21aa114c073465f991248840888cb50db612bc3a4865f02a9489e91d83cea44b175431885d7042e22847704cf199f233c410b522385222eaa910c5d305223272450c03300422282468c8d10219472e02891caa43f18bc2ea85d7062a015c1cd82df063548761cf8cd91c5e3a4c34783791c65486e6438399242f004c1945215874e0012498c905145e03b44df492f925e24c2909cd5f1389483e90788ec96cf0a9c1548b66a423119c4c0520f930a05444bd4e1f8bc2387a903c4a901060302902c0e302712a560de828294e329c45318a9495b7156456d5105803e00cc18d4e6f87ca39ba40dc465103522ce2b388b2916b42a488290a2916711e4186913a910b183430788848493092445a8461116509262328469118d02ce1218d408107184c05980af010e020c124520381020214313862b042d47fe7f781171f5d3fb61218feca3fb1a2c8e0916a9e8f00cc018824e8cb7159432d415988f20c340ac8bb89a9b154c6a64a8393d2119c4f243f380620fcc5418f47088547ee5198467149147e630c91aca3eb119c51651f193ce118c4f242c18c220b028f6c9e708c227a28f5c46913d1334e2b4831319a5479e10b80c50131479626a81971771478e24e872e9c3f0a9c70f8ef0a2bf0a9c8af8ef0a3bb47745a151e1867a36828eec2ff1675222e699888b1a5d476e2ac8f78969f03340844aed94a6063c4c74ac5871a29fa557ca79169e062c562476780ae1d9c18d4a6794ce2abc57651d9831e26122d3c5a704a547562ea8324a367156c8d951d3871a0c728e7c4c51a693c2e2a98f0aa39b12943cf51cb8baa175c38c51c5946603b44e151c38836107c1e051bf831e354a572c5e515c946ee15290a3058a07446a151b981d235ba8dbca83236b1c8c2214d7f8ada35fa8d9c1911ef12f7e5ef8b88a36317242929127045209dc0dd51af809a027a8d6c18f1ef142ee85d8034a35717bc253845685d70fb417551a780ba469a301c6030521469e02f80631d451bee16186fa91d305bc47451a58bae184c2388638a29f17444e146338c6618dc10a4b559c5a0b7c00649238b9e174449140e181ba038422a4227844e079a582c5e50356453a535cab714f606445354acf8312062c5aa4abf957e2c140c48ace957f063c0c58abe80e300f4038519d807a01ca8cdd05d01f546660698130a32b05fc0f04071839201c28c9c85b03ad464601c80728d230074348429b848e0a6a7a3c14902713a767a38e9d1d01068e02b80350612068a348c03106310b86019803105c119963328690a3172914482815113fd088e0bb8223037546265028a4b02a2242a0d8c1b119e210ea8c3c2df167145fe1da83a9096509be02f806104dd1d8e137917f00be1d8a8c1c46f091e1152115c22b03813dee238876c9ef33dec2cc8f789ef73dec2fd51818d1a01d227fc5d109fd39e61d183ce8347015c0d14d038b9a340c2cc85971cf145fe8f9826e8d7f1afc888517d80ae435a690c5e31a421b1a614cc5b0ab230a2119c05d046545d689381bea25300ec0678131225201ca8b5c3ab05a60ca28b4c0cf0261459e3fd88d103c93d1e08c81171e8d457e8af871c8e6311c4398467f8cfe12d28b2c2a30cfd458e2338b709f6f0a948ae4e319f6e38c477f515f989e4576121829aa2b704ac368487990f2448a8acc3ed093a106a8aac5c50b7209fa8a8c60f048616aa673d11d0c1e090c2d5864d08be38e23ddc03d19ce1eea8a7c247054a09aa6f7c3a51bdd405608986508f7311f43dc45498aa61522786c55320291c9e30887269dbb3b747864ce38ad6338a6d5c5531b552ee62b38bb8994f19546534b3f88de2cfa884c609221139762e88e5c8fdb017c8cd439980be1fb21cbc3990c660e5a8a6c33f03df00fc0394005822e37bc19e90e522f2004c00281ee98d312cc6349110a293196424984c0a28f119431f5143a1de03f2653c5e708b208b465351418932130257cc58315f144fe24b879e9fdb3fb4778513d89021b1a89dc081010e0e7289bc083010e1112899cc63072942ee05b90baa263171c5d54b09854e2c22676c0b119d93a7608c81131d3944ae8b5800ca253460433e492f854e24ba890c14b0579057e055815ea0cf419c5f7511fa076071477a511b89aa3ad27ecc5f71fb1446685f85929e13085c10c823903cd37ce1538df309f1372e0e981f6967f12345a84b319e122cfc2328b308a97074c8628dcb0a95445690b821aa21f) (q (ReplayFast.packedGroup 6 0xdc01d811105220404167403b8ba6175429b85d70d9e00ec28d82231c5e383412d83150522049409383711a6634048b38d7a8077174c6de829105120494093825b19ea347c4718d66806f0cf419f83370baa175c0f4867b0cfa1d84344868f06e20f2c1e38379062a38cc71790c1082a10e42438e3c804b13ec1a18cdb0222146c66681c50d9e267c6f640098baa174c2b28037025e048c0048337067e163401d85368013048c01b812f03f222842ea8d2b004a08e4142834302220bcc0048cd9229a1a1433383cf07420e9c1d28ce511b23302004c037025e07e44508123050a0d0c17981110baa175c02b81a102de33342c68ce907521cac1e78cdb0e8e140c8e091f700121b4a179c5d50bae0dc4179805706390bce1b8811119b20dcc8a68cdf0cf616348bb8ce91d260ea43c08cda850b048c01b812f03f2228401181e9050a0bcc1c282cf022217fa167c5d3059d0bce2e985d706b2341a142c5d50ba6175c02b831d06e2341c0888291020304041794123806e04bc0fc88a1004617542eb856503d20ebc091922500ae0cdc18e83711a0e3382091c285025e07e401b862f0baa174c2b283370a6e163427d803b19c237a41cf8e5b0676048c7244285806e3384011812f075e07a41428d06875f174c2eb835982220a4464f82f2850b00dc1428ce08687174c1488cd4850b0dc401b812f03f2228401182851ca20dec71b42cf85223822142c62f0b6609961b48b3906da02f409c8454825f00dc664812f028204440ddc1e90bfd05062e98e2a825f00dc664807900ba17542eb81e9066e16346d48db1067e0ea46cf831506e231143474037840a00dc0978141066e0cfc8e58d9e828304bc01b820503fa050404a80511b3e16346c78db11d260ea46d282cf0375050601b820503fa363c03e805d047602641b8858d1b620ea4034412f8b1a00dc1028da1067a0e940fe8d8f047636c409781dd1b4a15141698a7f06e205041e741dd80a217542eb81dc825f08140fe8d8f006e368419e83a500fa367c01f812e83770dcc383854502831d1438a8358825f01742e986b30cf60eba01bc2051b5100962ea85d30aca04bc01283370b1a14dc01b82051b3e36a48e591e0806f0cdc02e85d50bae07a401d8d9f1b5236c418a833d06e236843958cc9006e04ea01dc3370c5e07a40fc921f1c6e0e7c6ef8e41067a38bc90e851b1d261a1c6e18e330daa05ac8634025825e008c2ea85d7047207a40128da91c6e360489281f900ae099467088a11cbe341a012c12f004607a40dd8343004a35e41428cd8804b07e4450862f0baa174c2eb856503d2015c18e83710736009466381411a0d00962ea8057034200942eb81f911420c741b8802303d209943a68d07197a00ec03986850cce1b6c1ea8ce51986435421c912887ab1b6c1e78ce507420524084434399920d0c2ff436780aa040a0ddc12f0baa175c1028d9f00a206ec0eec2df23a506ee09782051b3e01441a180230bae36940dd80730076040c67941bb874617542eb86850cce0f3c1b88349062904be11c81e9007e06ec1b382051b520cfc1a1807323ee1a143a3812f0e0e3692097c205068601cc33d81dd1b5207f46c780230bae199c36d8dad0776114c35c8371012a0f541e781030e2e12ac1d48cf31a8a36c40978779052a366a229c43908a61bac6a243438ba60d0a375c5d7225233cc32fc04d02050d9e0f48239037600fc17880230c5e175c2b2839f0cbe3384664833f03f2099445080730d0a199c36d8ce50dd60f0c3838cdf06ce10e42298cc322521d3465e470786e639e2375cce907522ce41e7837319bd197e01185d50ba607a432f8337067e0cec29b858d1b52396c72484fb03f237a4091ce930246394232fc03f0ba60a146d480450d1647dc1d7c0730687044471542858bfe09962eb81110232327c10941bb807e174c6b18d81224a0cfc66380450d1647dc039814182220a446b84123859e0dec1d741098baa18c411d856515fa1bac0408d2c8047174c0a08023024a0a42011c1411a5204242ea87d11b2e06ec011802915fa048c6b88117019600c400e85d71c26352c18d8e0904ca0a12091c1230bae03fa0ddc1410bae06ec08880fe837702f40a08d2901ba353c2ea87d11b2e04240118029005e08e40dd814b10ca385c6b883430cbe38221a1c031003a17542eb831b0686383490a8e128cbf042469480cb0e0e0a168a68e12837734a42d685b504fa38140dd8dbd038a059414241418cbe174c0a082910baa1f446cb82131ceb17542eb8d919b9223c4445c18f11d9197e08485d302820a44179c213022a34a20a0c239005e0bcc2da85b301ce051c2d685d3028204a41448283037a052428d8bc085e7032c2ea87d10212008c0148afd022200c400e82f31b5233cc68d803b0cbe0cdc6c8465f874217542d685d70b660c6c6cf833f229a1a1433383cf06e636941dd83b908350bce06585d5021208e4011802915fa0444018801d005e175c32f8d4b06360e842ea85d30b1a14dc44582f30cf64674367914d067a370c28d8e2e85e7174c2ea8537231e0ccc2d885ad05e63ba2445c4fb1a5e222c8a6851b0cf6347c8c281c51bd9352e084803d0742032c018801d005e17542eb8239066e0d1c039867b0d0a463c33383cf06e20c742c6852f037a47cc69f8d331a3e140c445465f8196) (ReplayFast.packedGroup 6 0x177c7a04b9d831e139a5ccc60f048e333a5c8c49d08e6369a5c1c25121f2033c09a44ad917e12b46ea41358ede43e409a8c72879f0e941e744e78ba2191c30d86730d4a169c273411d80be017408e4b69854e3f840e588bf0f6212b45b44b77854e2d3445f4b698d563bc25a3cd210f921f3c88e8c4f0d562d1c91b4b4d88fa12b45a8812b22bd2d2e2f182a904821744304864d0c361b9c7d086ff0e3a1aa42408bbb168f3bc46eb90f895d70e940024aad81da27da553c4f904b203b44f248d5848623524cfc99f0aa6241a4cfc8ed031e14b44828c6b0efa1a9427c88f492bb154c7dd495b8baa338c87a49478792120c788493d8a2e08aa38bc3bb0e2d24de09c813d0292110a49ac0551c760c6a497c39f08e638541cb47358e6a115a15dc1c9057523be1d68ca291c70ebc1d28e5491b346d468948c588e22b4c52e842114be172c23c8a270aaa117c46248cf8bde40a2463c5250ada0ac2450cb7b17311e060c7878104b12196775905f067e416a3f6c14b09d11f460c787998486477a3c9c5630cba42c23b0c65d18cd0c3e18786a28e0f167c85b44eb8eaa13ac2ee8c3b09d21d5455387550bba30ec3c987610aa2177c3aa8b8309d60ad4463882d0e0e17642ad8aeb0cae473457e85928f271d545a387550bba30ec8d687618a4e30e23aac4eb0e0e1c4a275c5dd0bb616742cc8c3f18921d846218b4d155a063c12986f70ce613ac3aa852f18011e066b284ea8ec3176c2ee852718911c1e38385db0bba312462685270bb62d3462185db155a154c2ce818f1ffd1d5617e841d185d1cfe2b5820f043218dc3e5839a8e570e7c1cd871785be3852383c5dd0afa28ea375c4a71781082601882088da703b44dd46cb94521a0607689b88cc30d1c28d8c628cbf3ed47bb81151df917fe03c81ed23ad15ee1f385db081e0bc46594523a1ea0a2228fc1f5055e094a229c5690875102686c8f84826b04d409843d5822203fc721415d871a3df2097c12f02ba0aa41558936878f01743aa4025807e0cfc01243b388120c521d7c33d00e90e6603380c1005a0cd21acd127037907e616e81f8868b147c29185c886870e64194432d8cce1b6a179c3390f0108d60bf81e68427084c2bd41b5836a455c38041eb83d608d2167c3a712b90a5e03e91c6852707ac14b42858c964202109c6610f2507e61a286ae806f182c01b41e58c8a176c62341bb87ca470a0dbcb9117d20a945e54195832a2ddc1558b9c832b0aa41538b6882ef106420985c882bb04bc49e8946825f24bc49a412396f6419a086d21312b5042605b8baa820323bc4ce80ed132100ee32b91aa806f18343078bbc804b1cfc3834023806605ec75a831c8013002401192211912049c0048c9c80470024011825b0e91008e0a7800903d2009403292210e9232c46408111004604a463d827511c603340f28ca118ea1a9c0fe820523a23254646816700760a4c1d083a7190a04240a48cb4804700243a48025004618c42b2803719e206dc0808053119d040601285650c62239c10b40378bae197a012c0250012174c0f480370522320463a88e3024a31ea012c025006f00242d685b504fe1d22012c02503fa00242e982910222320464a8cb100fa0ea463740258b1a32e4004c0230ba6002401281fd006e0a44144811104b6043413a81010b1a1e6402e8db5024637346e9807d21ca4132091c5d71a3e079432f8cf4820300dc2e98289021a09d4080825b0522044400487991acd043608080370ba60a440918d17024a33bc066810d0512096c088858d1b02361c1d4803a8247043403e80370ba60a440888025001200f402e81230b1a34e469f83a9238e47dc039914d066e0cf469791cb1a65048e004810d02ce174c01b8291024a044401281e9024601f402e858d1a1634441d48b4b238e47448fb81d9229a151467f81dd1a09048e004810d02ce01f42da85ad0ba600dc14482910506019412d8111004a020401e805d0046175406681e50d4e43942a38681059601cc19b85370b1a06dc28d803500a2048c72d8e49076600ea091d14d067a38ba086c5b50b5a174c01b828905220a0c092810104b6044401281fd001200f42ea8d2319ee35ac0f290e50d0201cc19b85370a3637a419e8de28203174c0ca8036807701f43f64037804a002401185d70076197c08082131a52056c08a80371c2504062eb8023004a00ec32f81fd1bb2002411d8cfb1a52059c03e811100ba07a4709803702ba31f40a281431a9e385c70283a724120a4a01bc4ab097a385c1d381010cf61d0c63c80368203463c328403b804a008c2eb803b0cbe33ea01dc03b01d204a201dc5d7004600947f58d710426046473a8008806f17542eb919d229a0cdc18a8e08804b002401e8025006e01cc33d918f007633542e9828904b6043465f403b804a06ec01bc037004a15943188009007a174c0f4811105220d0c044868b238247dc03a81c51b7a1634678851b1c3613ec70683a9065900de2e9803702220a447094037804a07a42ff8ce0804b159431880090306085c011862f0baa174c2eb81e9066e14dc27d802519c200dc6e680650a3605dc1118e4904b60cec71b831506e20e6c86b80551a16384c14881271a72459c6c04037807a07146f68c8b0d9500962e985d5066e14dc2b286310012060c10b80230bae07a419f833d004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c68789f084272d8c5b88b6e825f03fc0bd8d8d025d06e60a889e8825f056c15c8f571ee24624097815116cd065615c842708520a2c0ca8b0116c62dbc0d7c17b16e106564d780ff048205ec7a48f7104ce0aa449b8bd482f7279407688f481c309044f9880f13e220341548d190d9a393480a85732341032e1528247168e218a00cc3ed184a12748f18d1119dd0016210801906c218dc20f83ed0c6218ac00280cb093a33bc4528bc08197001477980b50c4618c431b801906c606bc2fb83ed226e0654065830f006a02dc084827f01ce06e472540cb832a3bcc31b80050846038436b80cb07e505e61a2827e819705e407484fb087210540658b511c6204140a3827902f6148461f864109160ed410943f38032001477980b50c5618dc1b1836107da44dc31a841d1782127c57e81fb041e024c04a92070b2608b408441fb972e239c13c4195883e038429b40cb8196154c4e0896f127637d44b840cb924e25a44b58df512710016144862b0f760ae40708005019605ee088841d02b6310a065c1950aa627040658a5d131646fc4f740058032099407084230009032e5bd8c60800b18dc31587bb000a0ae409781fb0dae40640bc8fef01963eba0bcc15b0f862cfa065cef50c4607a40bc867b0cfa463c34491790d1e032c79b809501f505e603886cf20b240ec3e984fd02f205ec1f941fb87ee0fb4351838d03f5001615c83ed236e110c3e38423082a056c721812f20e63fbc7d790711dea0eac00290748f7712747bd86c98bde115c348c1470e690f467b88fef02263eba0fdc2b9025e3dc47d78f37019a0f420d7c5f707da092c893827e803303841f68637083e06bc074840f0d220384210841f0d92038431b841f07da06bc074840f05be0c6400c8859192607ec1078cab082f0fb489b849b093e2bf20fdc63707da06bc074840f0c560b7c31a81fb16720fb4074840f083607e42c941af835e10547498b5e835f18dc1328cd5084228940d7842307da2f0420b840f11b2082459c44178c6e038420f83ed082e1a463488444882f099466a8421144a06bc1f69187178106be4da89e3048637d468785df17010386211826501c20c3431b842119aa0c2418983ed226e18c420e840d035e11f420b8a27144a22fc4fa82a70552220c5b0441788fa0c3426882cd12aa25644ab8f4512a50b360ad82911c8506be5af80e1061a0fb4655841d02b60384206830d084209942fb828b1c8623ea070c3ed0c6e103c21181af0b72105c07041af8c6e107c21083ed081e107421188d9226e18c431182cd0b8a134436e8d9d093a126c24f81ae859b18c43118cd3233506be31886230b8a135426884f3035e0a4413e41af8e460ae40d741bf9fe23fcc7628fd51fee1fcc166804b11c506be145815b119206fc57e81af1bfe483c7f88f931f923fcc7628fdf059a0cec03d80d30f752e4e6448a4684cb18dc66f826508420dc466a83ed226e18c45c9841d081e441c211831309e2056c68b828b19fe0ae40ad84f70a4e483c721812f1dea40640e481c520b21f4c81d4d17a1ea0a4405a4cff85720a2c7f78e43025d2e4e31b8cdf04ca10841b8841f19aa0fb446c841d084610341048e9317260fb459c8bc097270a2c15c815b0a4e318c5c98cff23122dec77a9071188641bc19d894e99ff0ae47628ff31fde3fc45bd833b18212e4e5c985fb0f4e1ebc88e869902b603a467f8d171376407c12a4d178aaa3222070ccd301c203ea67fc6191d8a3fcc7f88383067612e4506426599be14c467f8cfb19be155431b86310c6a09942938d071a2e347c0c184f31a01347e21d85b9215636743d2847d093a42b4500889914b9345e2aa89ee9a2337442214d078aaa296a682ca5f14ae17846f9426599fe0dc41f6863721de111416f826497070a9c5c186f29a031d5c6f3823f0486327c4e34cff8a66337a12bcd3d04ad33ee2aa89c099ef0a9c45f4cf5868e106a677c3ed093a1db42f784571cce33a60a3920499cb2c3c590889916a5337e2ac8cd98aaa293a0dbc89914a506560ca81b6974b04ac5d24cd587da12742f78b5f19573a4c20d42358b7616d42e085c704692c5e2528caa926f343c58b4445926e1112666c0e3027931e62ac8c78998f05446424cc388ce3b921f9c5d71cdd0d8e1b183f2997f155c6e5487f875621fa179c3a505e51d562558754997b11e481c47a18ac61e8203ac03900e92d7e2388b5e997317bc8e644478c1e111a65ac5651e11328e2a98ffe8bfb17442fe4ca18c1a40b264fc6131b6532762a98e60870f118c1c344d984961362035c06b0ca1325602991169927014416f838d0631322e0a38c928ae319042b842299d0e41fa0e0c22903813226483815114012f7e23482ff17bd321677890a703952d767c48f40964f1e9c627829a894312843cf41cd835607322cfcf410bf6167c6e04b1396ba2c9c45f82a7162531f623b82c098f713445dc4c7988d63b7a633c5d51ca531362e684c50ab2436c6ca47618bae1d82624c65d08ee1302623c09306bd311618a831b00a2433a621d1ff1de930fe7fd8fb9022e3c021cec4730ace0d8c183839c8f83038c3e04bfb8b9a173c5fd4935881a24d261dc07d24151e6e02a879a98733d1c1734c2f8e3a1bca600c055081a450a5e5c40d01fd09f613e827f04520d625decfdf17773e9c08b8eda9757) (ReplayFast.packedGroup 6 0x18ac24e876d0bde038202cc6370c5617a402c849d0eda038622b80e10d2107ee132871d11e227144dd81fb136109962e7869b0c9907ee1539112816b002c1538a8280b3001402c406b8b8a09f202cc427085a056c21080ff0c0a18dc29a85e907da10e431886230a6214b46ce8e4308fa127c49181d51a260d2c0358059138224b46bb892880d7002c4a1893f128225744a2405980b225944b08d7712c5016649181fb00b201ac05a41fb9226244448b8915242225720ead20521f604e209ac243031e328a05aca311aee28ba035d10900d602d42338a471aee291205ac2a7048617443db861b23d21aac3528d55246e443c14f86f30dce2e8c07591690bc204d470e88370ae63662035c9ef1aee27b202cca352212292c2338b9d0a62294a005c9f708ce27ea002c0050a6a016423e806b01c2099405a800a832b14f40ec40b5800a14cc05a863706c6016424f849b08fa01ac07083ed226e18ac31a81950aa62c4c1768a5d056222fc2b682a70b26223457e41958a6611f43158635032a15b42c98207069224ba0cac2b114a502d600280278a66019200cc2e70dc1002e4fa8a2700322892002c00b004e0014216806594b6154c52840058c6e019402c849f0936123403580e10bee00141f69137086e389457e8e250c6e0d8c89b86310c4618d4302852d04fa065405b40658016009c02c848d000a0994512842d01fe056c3028e4312aa154c4a8400b8016009c2fc8536803333dc4f1400b804e18dc02c847d00d603842fb8265087218c431580190016171403288bf0546144c141406584ce294c2a989c10682090c5e9401993ea019467b80190aa630aa032c9eb0aa62eba005c059082a11f403585f70c6e18ac31a800b0562231c2b68065082e164a005c63706c600142fc8059091a10dc24f849b00d603841f691370c62188c31a8a17001602d42fa8afd032b07ec04a820f00ae0e7a05ac63706c601ac3188c9f00b2105424f849b07da44dc09382731c0216042c6852301820254064402780b2105431b848d08fa01ac07085f7000a099430c83ed226e18c43118531016a469c013819503aa0e7469884d104e6256c46388b0873b0d141ce8a5d13e6263c51a89c51496285c52c884d04862dc48558dfb1bce011c07587af07b6061434c859509660f248e3439d917e0ac415389ef0ade27b21a2ca051e9e28020eac6230c6218dc132800500d6038402c8027032a123423e86190c2a185c1f69137115a256c26184d11386292450189f114b6295c50a898d108e297c51982430bc215bc15390771a0a1afc63481d5031a0f741ed83c922d9065651289f5032a278a013c06b07da18dc3188033004e00c401084d3088a435c1a28c9e832b11f40ca84d1184e17ec3d290ad1132289a0cac3ed213a2ce422240b5800a01642468531086e18dc24f806b01c217dc13283ed226e18c431180b5032a1714902824d1a260d1416f836712b604a40a78a2513ea278c6428a26868b171402c847d00d6038413283ed0c6e44dc31886230c5618d421d8183041a066405b839d068a2c6c5858b3d19ee2cea1a2ce6d14490656698827c80b301641f6863700d62f042fb83470a4e367202cc05900d60fb431b84431782065433082788683270485587a70f62447462786ab04aa094c4f78b83031e2af2176c55304ce2fac5cf91bf152d06de5d3910e826f18c431183450505016603583ed0c6e43a402c8da7178218ac31a85150b2501661f6806b0c62188c31b90e91b4e13645a88125085210ac2168bc1088603841dc82e50642019c0959137045e081c1018afd026e00d402c82f10a221b7411f82ed13d626f452890ab0f4e1eb43d287b1189e19e485686ab22ba283c4fe82a7068206dc16484af18a10bb62a989c11316063c6808fc518c22f446178bea832b01ac1f6863716a22f0422186310c46051c90283470db903862fb83ed0c6e18c4315849d23c61db422b8cef056a110c1de82ed02722f0401788a50a3a14cc26d406b8c6e18ac035849d0d921db2035c00501c2065403583d1854a2dca035c6370c560f440a7806b06c31234260406b800a01ac5158005032a0f440358a3501c2054447e89cf085a084c519406b87a20d8400280e10c3210e40359189085a090c52f89dd16e234648548dd7164d01ae1e88361032a001407083ed087218dc035815107e64574095845508fa032c479842d117e276a1f9c1e9000a03841b08243032a1c3492083f311e610b40e589da87e7313c38e870d0d7643f475d906921e20954162865103861ef2035c2430872274c065847d16a204ac7db870d0d5243f435d87cf04aa41a47148113076a01aa1e8c00501c20d840ca861907da10e431b82c70e3a1c84627869922ba04ac59f845508fa12d452580cb13a50d864d6800501c20d8410989c486c30d8421689c286c30d8421389c286c3056c00280ff032a038415c82a511e20a1c1e842138bc60aac31b88bf0bf611f43d38b51189e456a0cac00501c20fb431b81951392084c2138a028427001410980e10572056c50282ab01fe0a1c1e888f684cf2fa42a98bec842710b4501800501c218dc1f681959392177c2fd87a70f4a281462790ad05561b445d286c681c303844ef412f8c0a3d5a070c619032a26bc30c812f085a27940708b7104262f52070c9c701c227ba109c2130482)) (q (ReplayFast.packedGroup 6 0x23d43f287e111f2032c627874f04ca0d5c0778243054e354c642812d05ea05e2133ca3f026628cc13289f0835f176c2fd87a7223a2a9c13391f1035e2792133c5db0bf61e9c627911d04860a9c91b81b719ee0a6407686cb090a10f40b3881d088e3a5c29f8c3a842726e44e189b7135e26cc2ed8c8519ee17ec0a7847d0f4e1d3c1ab82f9189226d2070c2c70e3a1c7c88e924116c9019e02c841d084e001431b862b00ce26e44e289c3136e17bc249845701c22c1c2ee87ff137d038607082a30515019e213842500b2107400286370c56084c51a89e5146617bc24984570546099c03385fb05171ec435582c7029e1302033c5dd00cd099e42785dd0ffe28ba109c4ab042628fc47f89e709d61a04427421388c6084c0d789f084270994109813284cb381c20142138486118c2558b711abe03bc07680eb0bde124c22b87e50fc223e415180e10f4e1ec488e874f0d56094c1ab82c705ea313c0bcc29902ce1e0a070d12300cf1ffc4984059883a109c00289f913ee280c4d888f708c63b5a002c05901c2001420e806702f2281450189df136223dc1218aad1f2905e6214800480cf0014214841d167e04ac25580e10872019c0bc80cb042605ec07681b7146905e603380050956038421c8179042727144d78809100a0a9c67b86cd076a08da0bcc0e1000a2cfc09580670c6e1074212848d0c6205e46b789f282f3072c7ca81b70f4e16a411f824113ca27843a783ff138e0bf42fb8c9f191e27aa065c90b11e206dc47a406780b218dc002841d0852109459f848d01c20fb452f80670bee2f046ce8291019504ce8e28908819703fc0bc87c11c862422033c0ff05720a2c5bd89091ee23ebc08a8ef4800b016400280670bee032c099860904ca084c1338b69138e0aa42568f82842704cc002805900ce17dc06589df04262722132c133000a016403385f7019627a410989d28267038452580e1140a10e4002805901c2019c2ec85f7019604cc1e889f28267271450289f313ba183c1218f83109e0d0457b8dd71a31032e0708a5f149218dc4e18a030872032c4f883dd13b5019e02c80e1000a019c0998a5f01c2292c4f98a350c1e119c752413380ce18dc02c80e1000a04cc211841f0b960fb452589c513e628144858a170c1e3b245138a5d1ade03a420787e905e2215c529413381c2297a033c06700b204cc1328a02819727c44e180cb13b50996132863700b20014318862313e20fb422a847d229e344c89b843908460d144228f2f06c62924153834b1386242452d824301963ff46bb89db01d2295c18784d90fba02dc07343458c1229247998d7c84cb18dc1f68455000a016423e843919a218248fd89f1140609941538ba30dce166c524807b0c9a1da48bf8843146636645cd8e1d22d104ce0028133068a002c7f043458266277c1ce81330c6e0fb40338d1301c200141dc80e9081e107c16f8fe11e4a205c187863707da115423e91370c62084c4e480b721ea0d14073871a877304cc6fa89b0873b27ec099c63707da019c22a847d01c204cc1ce873d19c90e76099800503f72da44d741338c6e0fb4033845508fa016421c81fb073a119c5bb89e5101a203c4f782b10ae636642118e1d02b623d4099815105223f221cec63707da019c22a847d19ee27a20fdc0051fc1019e002812b00ce11f439181fb073a3f8431b83b9137627a44fd8899248e443a1dcc5db07da11a41dc89f50016103c3f482f113fa32cc50043b988ce0ee44d789b7198e108c47843b988d2176c1f68b771506278c20787e905e227ac65989ee873b07ec318862307da019c24f92050b92130c39180e1000a18dc1ce8f231496119c51a840f0fd20bc43fa8a52873b03844f981fb000a0bb63078f6283f701640708a5f00ce11f40958059000a07ea132c2a70c121edc37391e90b3a43e20fdc1fb084627c450189c322be3ccc52441fb8c1233448fd864d0f6e1f248f489f114060a9c87f90f880cf04ac02c80e1000a019c20f842b04ca47ec52f83f301c2297c3048b1503f62d0a132c0670856107c0ad812b00b20384002826523120a4407f83d5021a3d5a132c60903963f843d38a8300162da40db82651681019e17683ed0c6e110c20d82e50772019c09580e1000a44dc31886231b3a1b84288839d047e02dc20b90ab0f4e4474245825501d2126c7f084b3036e002c1878e9289672a0c8f5830f13c5126e07089f301d2038400283ed0c6e44dc3078f631e46256c1878a53235a484455a448b989e27141338b0f21f22c8220bc0e102560164002841713860fcc52f441780b23bcc8fd43f38c1217443db91e91406443c4f841798c62188c0bc439d85ca0ee433086e119d209e2176c3ed08360d1c0708637025601646ce852705da270c1ce8b531606084c587439d81c22714002826685db03848848059000a1744176839d14a10f765a68b4a873b0e741a088de873b2f0c5f181b718a10bb6070910905da29241ce8bc717ce1b945c6439da03e18dc7f085db1a1e03a41ce8a830af62f121cec1b704262dd2176c0e1087218dc176834113e2276c5018a5f169a032a1a0c3410bbe17ec3d38c4f073a27cc7db8a04873b1b4479689de8683271c4ee81b713910bb63db863f23d2490485582ed16de22848ae42ed93e21b447db8bee84e70a9414d4267935e2da44d840e18c6e) (ReplayFast.packedGroup 6 0xa8c14e8541138104c60778005137203bc21588f101de0164079842b026203d42fb80051eba044c4d88151032a0a6c4e2413196821b4c49240f581de03d44d640f38c4618dc002805901d203d407780f3026104de2fb8ccd228a02f40a48bc1028e04dc19a413187ca18dc20782f11eba27044de85cb1e1503ce20f886b07ca103c8838313135a202c0db40ef81ea03a400286370c4603bc079813107ca103c20f91070626205444b89c9036f0f9405b886d1a622dac0d79145017a052419a8bc0826303bc4fb800501de27e41ec80f30226090c098818321561e9c3a7835705e2114c2688a011bf627fa098d099022503ce077811313fa25ec0c7909881df03bc21580f30bde001402c80ef083e3b740db8131120106de51588fd02f7054414d41698ed21c740a88293222504c607980ef0226090c00283f708ce03b421588ff11da09ac4988de107b2090c30785cb223a313c3ad864d09f2063c295835281e7044c121860f0b96016400281e901e604c44158a4b054e176c67b81cb0d9a12146a981b70f4e10f4627864d088e0a640b48539187504c68558113000a01640798195109a212c23080ef066e090c30785cb0f4e1ebc88e864d0d3213e409884b5097211fc03485590a66294a098c0592312108c51a82f515d903ce4128827146e290467b8483036e033c8b940ef8226090c002820101e603ac077817b19ee120c0db819500f604c4412917082f7285c52083d902f6294c17ac3d92156379c3d381830e9e0d5c178845309a229746fd8a5882f719d466140ef81e6001402c80e902f6108c76e81130486183c07a80ef13a2282c8558de71ec61e9c0c1877505ea0c8c1a2ca39031e260a191c005147a001451d88290bde205c31886231bf615541eb8a1b19720c8c1838311066a02dc37585c9228a06bc5b54323800a18dc31a84531c320e5217aca3d10ee149c51c40ef81e6205c07780eb000a0164074817b08463b7408982430c1e03d41ec90ab1bce3d8c3d38183189e1d3c3ad829f06ae0bc4271832305ea0be41a8834506a613442294353949e13a43ff82a308fa0a642a0844c86a342ac0c187a70b9607a42ee8dfb199e130c0b484531066165431e4345800a18dc31a89d7107a293451084530b86134c26a9133073e1bac04a9145035e00d2191ca0f08a6284c2688dfb142103ce100817b0846044c0028a29032a03cc51a4195890233da079c20121561ebc34c87a7189e044c1218de7008e060c3d2800500b205ec2118edd0c1e3d8c07a89cf1042282440e8a29115604440f483450546457414c80cf02ce03cc34f86d50a861acc0ca835108fe0f2419183b6868b17dc411800500b23b7431584572356377423e84a51eb62bf457c8a19059b024c39f429ba1561ebc34c862b1baa0a4e8b284b4848b1a6433f420182f6108c02c8a2b00b205ec21180051dba044c121860f146e0f648558f630f4e1d3c1ab8de705e2060c2718a4308a6291c2688dfb148905ee0bd80e90bf20164166417b902e05ec08982430c1e03d407480050c6e188c47f88f308c20804481824511fa09ac49884d121561e9c6f3874f03060d5c178845284d70f646fd8906848b1f9c1f2840f220e1fa418988fb016e34c44828eaf120d08064458de682f70164480882d0226183c07a80e9000a18dc31189d3145620c451b83e5081e05ec1008a430626441c18680b7143a34c4232918b1d5a1554523420180b2044c12191d91bcd05ee31b83e5081e0bc4418882d0c5632145258dd5054646ac6ee91450afa291489187a70eea05ec5218dab148d05ee31b83e5081e18c41899107016e399c0738b6a822701644f4800500b247b44ef8113084603d431588f502a2279c4e385f702f612d443c876b0ee227b492086ab0396444c4f982a30afa37720bdc47d090227cc22b82a31ba9044e4d789e5000a279c02c89e90226278429989eb1942154c4f7411393ca00144f383d9101a203c02c89e901de03ac07a817b022218dc8f6863521561e9c3a783fb19860bc417c82f513d6149c4f189ed13de37ec12282510b2a151c36c86a7169e0e7c0f48201041605b47cd40f5822603d4002805923da279c4d78ae10c1a0f643ab8f8305e2138c27f818313d6130c229411381ea277c002805923da096c31589e913ca108c47a90a902a21ebc57b8e4d0d320a8c4f984b50bde46ac08941d989962b92089c47d0e6903d602c800501ea3d0c30785df022627e44d883d90eae3e0c27f85fb0306137c26187a713fa1d3c6328452822703d44fb863700b203d400283e5140203a42ef8f430c1e3d042a9855513ee27f45e689f481eb091c2ef81e9054a0d148548af71a321e9c3d287b10226033480a8c4f0eb61bf435586a70d5a467c851829b04d60b148e886a10dde1b0403e8dd702d6321c0ec815506a6118422683d905261d5c07a4345854a091c8548af71a321e9c08980cd202a313c8cf90a305361b0403e8dd7190e11fc0aa43418a62240c4cf88f085570af410f8e72851745340e3868c84cf484c51a42138a6a27820d9c41d01fd040e0188021020506be2e28d3680b310a402c4109816202dc08441798366032e1e880cb140904b68778366821317dc8c6810881970aac4e440678a221e5a02cc4ab000a07a42138425083a334402c80670c76084c13385db0bf606bc3d388ff11fa))) (q (q (ReplayFast.packedGroup 6 0x490402d8bfb082e3c2c606405ba2462fcc02d8c028907156c56d447f825e123c23784558ffe0f22228c5590aa62fd2227c46b140d0d0e3df844a80b711ac17f83430b32166c3bd805a888731e45c4412f9412110c50589b3085a04ba226c2691aa2158c32b849915fa164c6238af887fb3d446b287d484af118c1ec80ed04ae0ff2221c4431411111e2a98a12844b079c113822508b5110e507844308c6282a221ca130aa6100c7b18a14887b0d3c14d441797fa415460344038c16284a1ffc48f18fd0f262f78d9c82c3158c0b0426984d20f221f9c563036d0f2640b841f07910f760e18c9087a33b1477f84af1df90f26212842b105a21146e2881f08ce2dc440343b99ece3a040e28f60876f0cec800439d88e22f721a9c60d228d0d462b58218868715645ef43418cba164a191c5551ec50bd6112823480770ad401d42cd86f21a3a14dcdab053331742a44293a3ea290a135ca67155d003e90d800f06850996852840e84ab3f6485d424587520f4a109c74d06ce10ea106c04f03410806234898482f304945e540cb82f2032c4f941b78bae1e120cad0a9215e38a20a6ca6d14fa062c0c78acc827b195c2c9411f88d62822079ca3308d62892077c87f170e45aa050c39b029a0e52032c0651846157457940658ab61564573405995f62bcc2ab8c5a8093063c61e8f50804f08243f140058c6e188c0028059009203cc09e8195023e3d9452489f10c1e090c0138a3301420194077815108462422077c0e9246e447438e86f90d3229247b2862b1fda0b1c52f82a30bde19fa032c065084624240a8841f142a0f942078845109227c43f49107062628940db8ff913b61dc415286ab2225028652485d10c9e1a640508a51083e28547d080e908461fa44849061144902862e8863f0d6e295c82484c507ca2db42074027823e01244f8860f00b200147b2813d004e02845288b9d13190286013811f009227c43078059000a3d9409e80a103063552050c11f0092028451283f7040204cc0028a3f00b2292452d838708562852050c13d0ba2047c024805913e2183c0028f65004e18fc3a880a0804f047c0248005147e0f6409e89f10486183c0798a570ba218dc31886230c56009c0c1820d09f21bc452d84cb0aaa16ac51285e114be32e409b4027823e01240138a5104261a5c12280a1840203a4024811f01e6295c0028a3f108a21244f880591492065409e86370c6a14cc1ab82f108a626341cf809501422dac07789da804f084c34b8005023e012451f83d900b2292466180271429084e38287210f9a1be4388813d023e01244f88243032a03cc52b898d160a094c4ed8183042609166838a248427047c0248059149217dc09e8195000a28fc422884913e218ac1228a5f1972084c15182b3056a1dbc0608afd03a2024c1074213997246ac22d8afd059a2be2100c11f009227c409e82010df248da100c049000a047c51f86970805009e08f8049004d06be2f08481222104be47c80b313c1028615283d9048218342e885e5160a06ac37f87030cee1aec88e8c4f199e1a4c3e7871f1d760954885829f2146133c26684cb227a0b140758c730db21b7c2ca866b0142018c2bc850c823f10b40978201000a016431584211dba17a40ca813d04ca047c4f288fd035e447491b8aa7031e06e62988dc8835f054438e81690371047e09e81950842080409782650426047c1a040ef81de06ba08fc15100de1d4c076811e84cb25e447680b31301084e132826b1a82090c109426b8a6a2822132c53511f104be0ca8201000a0164210813d085a28a40ad80ff11fe0544076812e8403001402c813d146e10844f48a2b04ca10b44804195800a27e40248195140610844fb41958092280c09e89df085a351c13241498c1a183c586413d829201640028f5d0a6a10844d989b70b9e14c44de895d1381039609e914501ca00c405e8335083505ee2e68f0a829301244e141378c6e18d439540f582924512079c00501e601242968a3e81e7012402c817b0a5e14b402480f5026e065440b89f11092242450a842314660f64100871d0f9209140798a5e848b18ac31a8481054e1bcc6ad864884031d3c661852714a106560a88195058e0a8c274852d13e23bc452f41b993ca3bc451a419588c21c8434c8be1096a11f43ff852d14bd05ee2968a48826f012409b852d138504de024852d13b601244c6852714a2353452d40f58a5a280a070c5ef05ba2c5c19a404981ea01246b780e0826306b48d191c881c301644f4800500b247b407a804901c22dc44f240e193be001402c80f5009218ac4f391ed01c206e421188f481c3038415181311a1e09542ec85db0df209144f941318b3a09042fd89c70f5e17dc34c84b517c211f422b89f282271cfc2c940f5800a26e402c89bb135e26c47ae8195138a17bc07a817b11e103d66f08049000a26e43a78403084626da079c62b0c6a15f43ff84e91972164c25382b31b4503c60a191aa809303cc02c85f90262012421b40ef827a03940188136809303bc0798005137226dc088805901de04c40028f5d022618dc31a83d9136220244d989bb100a065485589c50f4e03d43a7875b019e0d5c178804905f203c44da869f04023f94226420188fe1aca07ac0ef00b203d42fb80051eba044c307862b1ec642ac3d38c4f0eb61144227847d08ae) (ReplayFast.packedGroup 6 0x29d2244c4430306177c2fd87a7223a3aec4d844438bf210dc293815b0ac213742ef85fb0f621aac2fc828f0886122429186dd000a0b24111c2231fa9148e0ad85df0bf61ec435587a7223a17e41478ebb0782001429143c18bbe17ec3d686932316132c0ca81ab15ca46241e086908a470b24111c22f038608441118fde8913056c2ef85fb0f621aac3d3911d0bf20a3c907800512ea3f540f48d5d0592011c117821104463f7c0b286e8888726c42ef85fb0f4e44746ae80e902b20c8e794860b064627d2220c533020d0b163e9822b0b25051e117858d028e0b1221fcd750816103431c8ff10b223fdc01f8fe9067e071c8c041bf8aca02ac11d82350421041e2ef85f9051e17ec3d3911d087e041c0df8dc91aba26f20dfc9bd0bbe17ec3d3911d1d761ec435585f9083a056c372841f0592393457b8ec50a6e0a8c0e484e91571046e2918c30820f10fc2ef85fb0f4e1dd42fc828f01ae041c19285f90bbe17ec3d3877501ae36ac178811b037e154c8a5860b051e11045d541bf81fe060c147815b0dba3d5c21b852f068e24c476281bf035607247ef87d31fd1041e2ef85fb0f4e1dd406b8dab0096154c88e860b07ee107425a810702b61b740f480051aea1c8c1f985911fee3b147f4833f03924602220c5650cba117c36587a102c20d2c2a481210ada164c10380090c71046e0c7811b130103462ef85fb0f4e1dd406b8dab2296154c3d286fd189e44743058e951d7a046c068443f8bbe17ec3d3877513fa035c4d8818f12f50fe63058f6287c7298c538818b15810b46090876084df15b446742639bae09b212fc443149d05b65098907148e4184511411d9e422eaa08dc55321521e9430585df04820fe474a410787ca177c2fd87af0d621e9c8a5911d0eea182c2e58553098e2aa46d580d717560bc425a845f083a103c36e815b1eba03a46ea843911e2012c08d811d020e098c12f8bbd199e122416883e31fce059c30040d180962aa4263860b0bbe09046ae818709fe09bc16880d10c0e18048b083e3087e11042a6827302d91c8e2a9860b0b961c86790864c894b129c252471f8aba11ac17c86788e3b39dc4d944b59756117c25a46dfa2022b52367c6cf1435138636f89c8896b1d5c17884e109691c4638888a48e3717448a8444d891e1132375c5970dd5008e0b780228d1b16ec34647118bde2c5a1b1c47306c517d632c85f487d30fa465e47078ba2339a382c60b15b11c0e2e5914e8dff119c7a042bb807a0aea375c6150e0d008e00f802289cb174476744c98c1e355217bc2f709921392373cb930aa61b964fe890302a2290a36fc9d302a223ca36eccb7137512e685587a7223a1dd430584c7097236aa221ca23088628c22cac5650ec104162c08369017a04142ca468d8b8e1a348c145ab85e236aa1fcc5cb098e32cc1fc85aa8db30034876871708351b5e8848f628dab273c23189d08c4f28f42328a22840b189c3158210832b15bc0ca409b840a026a369c0e907391b46517846714891b3e2308a1c8bc7178c51746cb936e11ac4da46c9946211ac51146c7894e1cba35fc9cd0aaa276235dcfad168211ac59a46b7946a11ac51346ad93ee11ac4fa46a99daa273a100c20112fd1a8e516846b143d15c61da85708d43273423489d28d3f3e0452346418c82260233bc67724222a82335c46f0b7219aa337c2a90cde22fa34dc56b036d1a36247868c8d2334547d4468d99d21d7a340c6991ff119fe2ea856718f919e65ae85a18b420fea33bc467130919d62338a4a8c2f185c108466fa1521ec43558195076a475c82b466b8b86123c68883fe8c7b33e431e40fda0ba03f2330c69b136d192624e84711b390ace1598585204d1906235897e8c7b06f410e82108c77052c25446359332157450346179d620852304c0b710d917d62f882b50932115a2f2c1cb0f621aac3d38c4f054e354c6ab86f28bc711ac51045d98aaa0d3c75b412b8256335a2e7c46f0c71067e0198021033d0d6689883588b370f9420d45958e620eec2c0c3e708e223622bcc777222915ce15980c08a87001410b420d8422083410a4541801245ba29cc353145111462288a0e8a57093413f452388d2119c60945218c1244d2271c0b70b91113e2718a0a823f113c08f8bf0892f1bf47d44027804e2ce2241c55b1d8d016e02d8421142a195c02d8611141e125c2a885210a46120a290c6110cae15642a88521140d125e2958a0e889b125c226452b936646b44be4523854206da290c005036d14760e98f0c89fb1dcc3378f0c89c7119450340e781ce0c3c01a44df941a11a450344cf893a0f22266c0ab2191129625280c086e71334267837906e63ce2267d079070a3cf2266cf3f210a0dec83d44c5a1be46ac89744b985e212d671c84fe896719340b44269818a0272132c26904c909561348254895b09a464a410984d2042224fc2691915126e134917c891b09a45b541a384d2068a245c26915f102de13480b6890b09a4660447f84d22bf220bc26915250fd6134877e818309a4060403584d200d21e0c56d028f0a8c467412f8782106a02dc12f00b6179c2e9861107ea11cc1f6849d1c9e1ffc0a38cab07890fd620b812e828f051c09c83f503a9115624791831256112a02dc12f00b611cc20bc49d08a9016e504812f089e11fc507849d0ffe100c5fd84510c7e)) (q (ReplayFast.packedGroup 6 0x1154018813881d726e423189b681ab260c231898081971dd48a58dab1fa2152205cc5f12055002e05c800b13b102e606584290171032e06a80cb01d6002c354800b01720c3407b818313a611844d689d10da6356207bc8b302b22ee407b80f90919035600580d48197182c0658f630016155c4c940cb801626b400580eb023a043400290ab0f4a273c065852713ae132c4e385dd0e35032e1ec89d108e6149c39389d713ba15bc06586cc821b002c30581cd1ec503ae00586a101d5041e1218e8481d7002c30586bf1ec5011e5188467148d002e00580471382177c2fd87a7223a269c7c2898a81a346cc4d340478bbe002c0c685fb0f4a1bf43d38c4f13821d5c0c182411a1e011c07581070ad628c44f7860f054a09cc72c80d104c5041e12085df1a1e04343ab40eb8016293c2ef85fb0f4e44744e081951315011e08d800b031a177c2fd87a7223a270408e861504be15a46ae8757008e060c12087a50dfa02e4088883f146203440758527147a262c52a8107030a06ac808853307da0a8c3b18a5d119e0b2c2f7849d025d046e005811d0d92288c005811b1461097e00580b90bbe108c12f42478b4a10020c6c00b1401046e2ef85fb0f4e1d3c00580b913823e0c33c82f90856100a06dc159061a47940cc826481a30f6457084ff05e2130c21d400b801602e4088842301a210a408d899d1342177c2fd87a50dfa1e9c30586ff01b6265208dc5df0bf61e9c627860b0aae1f7c5418baa81b70a9406d40d18172046c00580d1031a0f040f48111048e00142b184290bbe17ec3d886ab0f4e313c4dd82c713d1091e2ef860b0dfe17ec3d286fd0f4e447406580db135e203c40689f3020e19ba06dcc4f0bbe091c13982d104da036c1ec827a878300142b185df0c16149c393845f08e63d042ef85fb0f621aac3d38c4f078246ec168818307b21d5c4dc43c1935e27b44f382411d090b1e1e0875683b302140408216831b108c088818d0bbe17ec3d286fd215a1e9c88e8821136e28d46ae8e29165241a20c6c00508460444293872708e6177c2fd87a50dfa20844db8a2f130228a412087571bf606140c681ab07c20b1a068c00b0172076421485df0c16108c06889a31e81076605c84290172046c0058563000a177c2fd87b10d561e9c627860b084603447a0855313d646ec0c187571379034633080d10525002e05c81d9084610a4005860b132e0f7e2ab8f6283b302e421483df0172177c221843f140a17ec22081d8887f108c2ef8527087e17ec0ecc7ad0d263b2c0ec897a887f195c2f7800b0ada233c22c82a308fa122430585df0bf63d043d3853b0eb610fc3ce8b1e887f1e9437e8ecb087e3ea2244c5df163a2f6c54885fb0356125c3d2444387be001408d84730e4e177c2fd87a5215a281422080cb0c8911062b78eca87bf02e4214811d0016182c2ef8f410aa627f208dc0b90852046a1edc5550a710c8e2b28d6c858f0f7c3b1411b8bbe046c30580b9022204747598f410aaa26d485487a50dfa1e9c88e860b0bbe09043ab8d5d008e149c50c80eb103225fc5108185099613940d583db0ec5047621180b882370c8c2ef811b0c163acc74d8f408237046c50f90a90f4e447430585df0aa632cc25a811c8237182c2aa82c71756046c22f8f2109723caa163c60b058d046e3058f1517561aec068811a887f06ac4bd43c1830646ea168c5df0b9622d429f8b988593155456842499a760922163c55508d62eaa111c469146d073e4da8465137105ee34685c882db0bc40bd40b98172276405c85df0bf605b43d3911d039e270475d8189134d073e05c898a82db02e42fc828f039e00142ef85fb0f5e1a643d3911d13823aec6ae898b0306063c0748b8f149e05642b4853305a205b20e7c0b9140106560c78eba817302e447981950172088c4bb8993135a42ac3d886ab0f5a2de4118870b0312073c08c8d58844702e411180d5135a02e416386191dae273a163c0b90c163d8c22f86a90daa1974309800518cd088e2fc828f044615941e04223858e06540ad85f9051e02e427080050a4e42ac3d886ab059215944bb82230f4642ac3d886ab05923f7c0e38ec4858f02e406a41cd8aa6275206ac9ad13aa03544bb41958172272206ac4c70aa6063c06a410d830603a40ac41078bbe3aec78981c31f5102e60838441021a065405c88f10bbe17ec4ba87ad16f226444d9823100de073475440b9821a02e42ef85fb0f4e44746ae843f1f0a107408041958886043605c85f9051e0b1c08689750bbe17ec3d686931d52132c57281950ada1c4c4e2410d8bbe17ec3d686930f4e44746ae8527087e107449884cb15ca06542b684890e260432244ce350e2628d221fd11d083a23b471a8980858f177c2fd87a7223a26c42b082c70783001416842c79aba09be6a38aad128102e62ef85fb0f621aac3d686930f4e10fc22180b907821b7438582c71c9a149c56382a3159a132c1378ae48783056c2ef85fb0f621aac3d3911d0bf20a3c75d852707820b240e48ec4817317e42e5920f086e25d488e860b1d7635740c180e902b225f44c2897f017225ca221c5df0bf61e9c88e897b13623e144cb443f82b615842ea85df0bf61ec435587af0d3217e414781e90886060c24487570dba3b1429384370f4600147ef843f0fd2148c0e382c88a4729e44878a7320c2) (q (ReplayFast.packedGroup 6 0x161a111ce7b138108062db8cfc83cb00cc68641cf8b9a156c0c890b282f7001434d414789ba0c92065c56d0195034606889c081ef023c07b8a1f0237046c0a3841d01ee023c79583f9149d046e0bd80f7011e1a8c0e785a51b76046c6e441cf81ee023c164417b81ee023c3518147137a36ec2148dc8828f03dc0478cd8823703dc0478a2d028e10ac2a64105800a0a8207bc0f7020a046c0bd81cf235a08042cb8dbb05e203a41ce8c191ec505ee082817a839f04144da411b883a03de08280f71d66046a086c60b0aa63d8a07bc00b039e079430c86b701ee04320f2c1050237288c2a9811a839f04140e7861904461b2a0e7cfe102f7154c511411b85da278a082c5590016073c08286110be2079414c846502f60ffc08d869f215635bc3d380e90eea16aa1ffc0f70eaa189c2fd8cb3098e0ffa14cc1e5039e15646dd859701d20bc41ce85e283cb041400581e508ca11ac75980f7145107960e78559235a165c17f8980820b073c0f28299020a167c2298cb30bb610747914453883a1a7a082c9f301f214fc08289ee83cb15640f291ad053246cc23586b713ca207441085db054e0ed645f86cd076a3c4a0f2c5590d5a3f8450241cf801622f40f284531e4203dc0e744538ab23d8a0f2c9c10ab207942c78f21039e2714082c453085e04120bdc5d701f214fc1f3866b02f5167e178841d1e46046c3698df4853315648d685971b760bc40748299073a16665698f62853315642cb82ff053107962ac86cb1fc207942cbc5cb0b3e16642cb8d348c0333ec59b45d985f623522d5c5ab073916867f082671b7515ee32c91408aa3046c367412f88ee04ba0eac85b03a913be30585d881cf0fa407340278776009a272d22f2329114e238857a888317bc32443ff8f4e1e94178870685933a6c5274223a35a19047f041e585fe2d120d7c2ff09dd05fe11483fe828f11ac17c81e4811f149c0a3808f035e1074211848d02fe30643678f6282ff172c855822302b617e434f8b931ec60a446b941478a66023c21190ab0f5e1a6420e82c913ea06bc00585f1011e42ac32b8a230aae1ec4355855107ca17544cd8005028e05fc10842c98aaa2e4c5238ff9142506be00581af011e17dc2ea85f908460a4403541af8016023c20e85610bf210ec1898309088221b412580b70492108c14881af0591110621190b483cb172c0f287a70bf6165c7c441e58e9e1392047c5a12236023c2fc8291001606be00285d5196a020409081af08a6181c32241af8bee01aa047c5a1000a002c2fb8569223610a40f281af056a195c3938225196a11ec220808123c6023c24541af88523acc36b85a108521804005911b03ca0a8c30481ae83cb00142b4863d050217140df8cb514fe114a0d7d0ab0f4a42b42fc81af0aaa289c510856f03c906be5238a5d14aa06bc51e46458baa114c02882548c1300142b4863d001617dc65a86090b8a0a0c15185011a860e2a304c0050baa114c64f8607837e29fa300c9f50aaa28022d0c5a10c0214cc2fc84368b4315842ea86070a661684086c5cb215604342f1460785420d8a300c533085216847598f630c1e182c4f745e3806e3d8a2d0cac90c6a42ac3d385a10e9e155c38f8a228bbf02fc896406b8b8616f4035419586260c240ca42c98dae39ac16485a08b9f04141ce42c995860b242ab855d218a2a722d0c5a11335169645e8f628b4315544d3458f9fc227121a9c569043104161048104844749041a987a70c16088c3264573a0e241d419e8ef48a9b100c26f8f6289cb168432643638cba0d8a04ec09d217e13921abca8706ae2a22164c6df22020b222a4d11f203114fe8f589e28a7711cc28844ff8b1a13fa29cc2b50ae5148e4af834f12ad1446308902489ff032424541f783ee1ad47d144fd89fa035a04dc04f013513d67538c2882ff18440bf82248473159411c859289cb09a42c943c198660bfc60f427395660f0413943ed87da399a270c5cd0e49133e7058e3e83c7183c3058bd0834b078c0d2845a8987050c22b44b99d3a3d5476181151f210ebe1d785dd0bc50ebe2e58f410bf6043636487412482043201ec03d075d12d604b80c508c50aae0a582aa892f19d451a448d88e2107c26743b5876a475a244ca0302a22922231d0bf068111862e691ce876f13d43f8833f076d11566068bf7069e2ffa19dcec506763fc2136c5c704d911068f38210887f10fc2208c3684c7098c51944439172215442f444185f20bf4611443f85f60bf460b43638c26173a19dc33b1fe509061208ec481070d8c2398083006910062b0843a87ff021c040837311510f86061839684cb099455d43db8a2205da177c3db05de0cec19f908e87b74234781833d21150f0619f833d20c5070e73e81c31cfd0ef6018831a86d31ae47ed879e8687158426a843a85df3c1419c8f0684bf0bbc76d41f39d42097c0f98ea285df40fc19e904285a33c3c2c78f16858f015418d42a5a03a0cf4810424184823fda14ccfe1154909ee14c80d684e73bb419c8eee84bf0cfc19d8fc0845308a412f88511df909b62e282ee84cb2a7c1a78aaa84c7118c51f425f9cae0ce477b4241867e3fc20e6d09304fd06562468608831b19b42fd412f889a342208ec81b1051046e2348465146d04361ed8a1881f3278c23289e681ef17d42f8846f091e0ffc1a183bd06d2) (ReplayFast.packedGroup 6 0x410c0079045074e038c798807901ce3f7c0638edb206a017401c8fa701de46647e5806301121e5434340ef80ba01e48b840e7a086003c82283a7029e12bc24386690d8a2ef40aa40e3a086003c82280c31fbe12bc76d8067015a3e9c5de81550d821af436291f70762199c0f7903f048a40f43cb8515208d018e00185bb0b8e02ac6de81e903da018a007d043001e40f40718edb229a19ec8bb82f3082a40fa071c00f207a410c20a903f015a02a40558bbd082e3cc41c281ac801f410c00783a9074a07e4823406389ca40ca007c0a5015a02ac0718fdf090a018c7988edb0072017403c800300ce105481f8fa7001e1a7411981150e6e37fc7b4916b02e6037c24d904081c73b6c01e904280c7410c0618edb1fbe00f620a80e3207d000e0b88f312086018c81f800300ce02b405480ab014a36f46df82371fbe12f42428295007a06b481e834901ce13dc820805b095210e407741ada0860f3c3a391c105e500f681a9007007a16bc0d640e785be0d2425e805709ee3b843cd805b080a0c6419790c301cd0a561b8800302e23cc4821837920820e148c3903c846f3b6c071904282e3410c031903f1db6030c7ef80e395d63e9a031c415000702b46de8dbf0006018c81f8019868e1064209801880c702a405580ad208641142578fdf082e3cc40b8904100c602a405580ad208612bc7ef84171e62031c81a80e3015202ac0569043095e3f7c20b8f311db60e9c03392270d1d05c682184af1fbe031c81a80a9015602b420b8f311db6019c0b891fd059905c605580e383d207c40f68171200d018e82180ad06e20e147cc903c8007000c81f8063208900f676d8dff007a401a031d043074e019c1e9806320860e9c03387470e8647043c787948007410c82283a701c63cc406182371db6410c0338bbd00ba1d1c3a191f70f2a000c039423780ce0f4c82140e3a08641141d3806700f23e9c02f80e282e305c481940e38d6608dc3a18439079a0dc41bc90c12081019e12f80ad00ce145414a406784be410c0568dbd1b7e0b948228307207a1e5c16e806709f60f6c28c84131f4e038c81a80c71fbe2ef425783931ed2103482e836681c7017c8229047015202ac05280e31e62014406180b71fbe0adc81d845d114e15c2071d043208e08bc822805f075202b46de8dbf00f2376c2b88663207615dc17a90331b0a17fc66e80e31bfd0c1e82182ed867e3b6a172c41504bd0b4e82180ad06e20de47cc904083f307e481f42959db6410c12f833f0f2e40f2149c6550bce3b043c3845a842f3b8c3ea41fd831231b20d4c49d0ffd02d615980c0808f3acc76e80470526184c22f81a9202e47ec0fe8660808f011c05a85270da102d676e86131d66117c0d4901723f61c9c24b856f016a1b320fed1f90ced06a60d4800505d906a60f482a082c71b0c3bb415d8e3a282209dced91fba40bc8188aeb1f49036600685790e12048205ec6210ad202f406c84f71cc9036605e88e710b61f6431186130b8216f42db85bf06e215a40f4861f06160c1c8c9835506ba018406c821905b21ddc02187cb06de04ec1bb40d991ce0d7403080850c260dc40ae809303fa003412e836f07463afc1bb86af07ea0dac1ba82d3069a23ba05ec5bd19c6188c309856903d202f410b8c77055a0574006813f04ba0d54151858d02ce06a444a83270a8a017c61d40bd8c4215a427b839f0ad202f404981e90ce2184c31084f7072a43b41a582e501b246f48c9813f02c60dbc1be835d052a0e9425b40d981b20dda338c62109ee0e5433890f30b2519c6309822d12650b968798ebe817b15a431084f70c2602f417280311c2a0e52172c5690c4213dc89d85a509ee18841ca834b05ca216c3ec84f706fa0d948d3836f074a19c417942478d2e091a0fbc2a703ed187e2ea843b0c3e1722337c53100b5181e2e585330a4e181c31a8b84880b101418d466da1123c0419e908287a33b6c7628efb07a2018403f874a8cd729ac3358acf1ed62b2a335cab7159e2bca324c15b1ead152e2ab854a855f08c415743b5854e1f448d983b4855f062465f82af218919162e685d1165519062aa8c208c0f17ec0e586068c1330445eb82a71751181e2ee8c0a8bd7284c2aa8a068bc7276c52b81ab1319176e1448dff131916ae5848b188b4b06640cb803481c717240ba80e30935167e56f849d1fb5165e6048c110ade30322c5c5270a66318a164c2c914e22c8c0c48ad68b13162c2c4457f8afe14922c7c5db1e8113be23284ee8197197423b85630196164a2c3c5d50b0d0f3e19c83ce8763463c8bb83b1242e47ca0a2c143028a393a0fbc23103ed0ef600e83bc8b0f159c858427f841202dc13f454d849a43ea0b5c16b187514ae2b48cf9037a06c4055861685a30b447b7446b8bee02dc13e410988d604240de42d185a20cf419f909089c73c7c829900520da2d647e344c78ad213540cb843a88d717dc29543098be218442ea84f10611008e2b081b1004606f2233c55709961c12229c3e70c26175c78e8f8a86270c1c18880b686130c4c202830909c50ffe0c78e7a87f3024c06442ed85da26821acc9c1031e27040c88a6884f317ac2e9835904f10f8e1f1890d031e24621f4c20907d10db643e836c87c7064480642ed88ce2672164c4dd07c50a6e1a582f105350a6600d802d063644ea05dc0bb017a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dd2061c94b129a0d3c4a4409d94b628fc1a78a248137148c4b7408586e6281a01ec4f704da1692011c023092600f404285270a620274110809b0a66105421482910cda285204ec41d0a620234293809d011e14cc50a808d011e19742b085930a66030c39d812d0a6214cc2148291018d030e2988415017710a4073409d89261244046803d010a149c32e85610b264204298809d0a662b4c02084f7083a44e408f8335076e0bbc139814d0586280a042c493092212542b0847f010a149c23140858922125423f8005011a158432e80c11882185a01ec08d1fb615842ea865d010a020405d80050a86036401e40bb811a14c4249811d00362b4c01585270336023c47088eb1176239443988a30ba2030a011c0230ada158432e85930a4e02c4016802b08fa15842ea865d037a058c11e8005007b12ec31c40238ada02ec04d85310922125423f816b0a4e295c0468fdb0046105401e850320fe05c483e40238a4e023410e841d004505c61348f3b06f228920b5c5310dd9026e299809b092a124423f409b811a023c04d852709ee44e41df8713029b02342fc8fdb0dda05320abc56f14b502ee32e856d0ac2164a046c04108ee452404640a9880e4352046c041189211dc2b085d50cba02a429380bb06c618e410085bf0b7a170405e861f0e2e023205dc0411892149c32e8477000a02342b080bb01120eec04b802101c6385205dc0410cba31242b080e306bd02a605484f702c102a605d8477041602a205dc4770ac2175432e81570c7101062b085d50cba010427b80bb08ee058439486390cfe055e05e80a8817712fc05d415583a607da0a6c373045218d42278fe117f104fe265854a8177010429385610cba04fc2c980bb032e089c0a68463000a185a0a6c0bb0baa158400282c0817715842ea80bb05420b0205dc65d0ac204fc2c980410a6613dc2938531017644e4357814d080610bc08f414d824e08a208fc533023e285209fc04109ee149c2b0865d09561ea40d8809b027e0c7c10184290f55047e08f8606827f184c895836506de04fc16c835d1fb60e141bf807d00c2317a08ac8cb10e222dc444846509910106298804081e3165c6088bd71c3e2ea2020c429008103be150831e818715bc2f0855509de44d41538bbe80830a4402087ab000a15842ea865d02421e22020c65d0ac2164c29385d50cba02ec30885850b06030c04780410016161c2fa8417206e04dc2788cee8187149c05d85850ac203bc061829101e210ec1a181611ba206f41b98dff153d03c62b085270176184432e85d501de12fc31c80c30b0613c40788cef026d03c629385330e760a442998c01018f107409980c681df149c05d865d01e2055a05dc56108c602ec0ab40e7852208a2071c46f06c1031e2588a14815b175473840a98ac613dc2939037009e12d2052cabf14de29840c88a808143053455c8af503122d5a022c3e3008902362b1839b01420226062911880ef195c03ac5630b2501ce2ee818d0a11019e6f98df90ade15d40b54063854e1b3202ac5d10811011648e892703122452020c47701ed003e2738222800700141a94001801e3da400090410006410c7d380cd192d00fe1e18284807b3e9c81f80012082003c7b4800304be45ac39990e50ca100e657f91a8802701ec3a54001a086000481e8003002619ec8a68eda8027463c01c40018002004c7984039801e3da40018038800300045624013807a410c76d825f207e0e940078f690082000c039867b22ee0ca40098fa700060b546f7403d882a411401f904300020e9c7d3803d008900fe1c690431e620e9c7d3803d80f2003c7b480031c1d00e63288fa6801f003c21481b2801f00e4215800f01fd00e601c800f1b6d00e601c903d001e432c7ef8edb007a00e4183903c807b00fc00180730d0a199c821803d0db6411201cc039001e0d9a022ca7f1e6100e67d3800f077a00e481f804521963f7c76d8aeb208501166de8dbf0bd213c482e403980aa003c6de8dbf0e320b7418b837100723f2c1b3802f01be3e9c02284d10be5011616e800318c60cd41df873b208202fc1d090450e5a1124353871506b6079c6c24039801e015464d400f883e410c01c84210846003a01cd043081a40f417683f700063b6c01f914d0cf619f48c786530602004c8f98fa6801f103481e80e900060e041c18edb067e24846dd894e8007000c7d381111db604540d98f6880072eec7ef811102b5000601c8bbd00023cc476d80c5001e411401c8fdf2086019c0229033000607fc6ff8077065a1a12022c05d00fa0b3a001c00301560112000c00f208a00e47ef9043095e0e9c033807900c60f343a287430d12022c000879480c7410c1c282d3207900e600180ad015202ac20b80c71e6240d401c81e903da40cc022c17d03c100e603a868b015202ac05684171e623b6c01c806320860114166808d207a41041b88de480eb01d47b480a9015602b420b8f311db6019c8fb9191022a3e9a03ac0a9015602b420b8f311db600e400185bb0b8e019c82180a51b7a36fc06f8075011205cc25682cb0342066c26e84f703d240f41c280450cca0c0a044c0a9015602b420b8f3100f23b6c01c80c72086003c82283a700ce37fc1194075818e40d405480ab015a105c7988edb00ce410c02980551bfe401c81e807503e216bc02240638872) (ReplayFast.packedGroup 6 0x2dc05c849d204e00ac054803b0cae18442ea84f3213a05bc2d2804f09fe0394077c47b01dd0396211815a810b149c04880730ac2195c2f88611020a0c7c0428593007e3aac070c59b08f502163088657020a0c7c299802b00e6024429880a9016a00ec65c847f018a43ac54781391a4a11ec21182910452021205bc4d3204502a603980910a4e158421d85310152195c2f883430b8a1844082831f22b20234211847a815317c42b0843b0b8a0acc2938283037a33ac1a140918cae00ac293853319720cd401980210ac20384269843b033600143088c670be21754173803b08fe07a415981bd006201cc2c5825b0b26089c31984170272349423d8091082a115c211827104fe390c0008ba111f221940e68f5305160e9c1e840918c2217c41738021082a17c422b842304e223b413f8e4280e700ac05a85270ac232e432b853300e6038419a8c630066008426983970876024c0cd40738a6201cc048898c80e700ac2938531016a01cc06286570ac2164c083856d012602a4048c5d5005602d4039865701221844082831f03ce0e3c072826d016d0396159802b0a4e195c2b080b500e603142c985d50a6204140f3813f0be2184418f84730a6603941c78281007e2f041eb811504b608a416882910f7204440f98c6f0eb201fc0ff413f99d60d0c85c41079972108c87b848d07d23852054ca571352334402380a913822d6c23340a993e204fc52d40738a6201cc4c6802b0a4e00ec03985d5197202a418984f11cce0f5c4c589791312427c4ba40a98ac205fa039c02b0076158465c817f0a6200ac01d807303c632e42ea82f1061a13dc2788313008e399c1eb820b135228cc60e8a5a80e700ac01d8cb90cae17c42ea807308fe16348f1845901520e5c27883130822399a039c14d005602d429385611972195c29985f10c2217542c981070ada0c4418684f709e20c4c0018c9f04aa069401b81810192069c001804700e608540c483df1381085686980e280e7269c03989a4829b14c4299814d1429082e23f8002829b00ac01d8561197205340bfc92f072e041c23f8406829b1754299802b0a4e13c41898e6707ae04564d98a1113c2427c50941078ac20acc2f886110baa24bc1cf83970c6e21f42038235042900ae4208d27105204540a68527116600ac44d889d1102041c434402b822a053429388b30ac2202c4088081005605fc46088530bba0abc3cc886103060014784417f84860f646fd883c829b14c442441159072349c299813302fe14c4293814d022a228c43988d7119a22ec45785d1070e3b2446184230ff905fe22180051ad2006c29980810ac200ac784802d0052195c2f886110baa13cc29384f70b1a37ac22d845902fe09c420885c8829b270444888e5029a132208ac133110a023c0c18f410bba04520b7c6110baa427405b803502de0a02080c0451b9204040c5816284130c5418d805106a1080e47989cf01da26b204bc09701320014156420181da32ea078c0f114ad07fe75c8fd3067a3f3a039c4cb00e507e691b89e883ef196424c84c30af507c624580c108b6087c2c941c38772070c0e481c71ebd07be0e488d283db1fbc77e41e7872214420e6c1cd10c9074e2c687f7043e0a4a0e6c001038e3bda0d9c209066906c630d84e10d4a169a0d6c4f913d1068606b89c0816b32e401d80b4831b085c7d1417b8a020a0a0b9c18f04b21e0412386f882ab155c0aa41718aa6163a0b5c55908d22e720b1c98101da25d20aec18301d2056404740779d9a01da0a6c183011d01ae2dc806a818f22cc06341338492011a07ac22d0471039607a80e480d716c4035412d8026283a05ec61d0179047e2b78df2823b3efc5c5411b9382182c74640fd856a11fa073c6570c2205ea071c2a51da1036e28e8d7f21cd03660288cb4818f11e406d409d891e1ffc247846f084a0f22046c2910399010613789b080470dc408d40138026010432e80e2802700dc011808d0c4e004a011c08d00461074293860b013a030e30c83ae8177140430b409d8c16004e298808d0046023c27b80130a4e14cc04e85eb14223ab44d9409d864202ea011c41d0a4e14c4299808d14ae008c52d8a25142a28cc51f809d05f219047e6878a8047008c2988a5e8047008c298841d011a32e435c8429131a027409980ff121201bc74540238a6214cc50a4013883a10a407f841d0a62334402080c70852004c3898527011a0a44721890711fe23ec48284ef1215004e299852718c610742988023011a01042ea865d0956163439d80e70d5e130420c802105d2188421480fd023a0a44000811f01b20184721809b0186002c432824104b6004c5ac80e51f19047e7218efb1d063a7c03f8e0e81b304b40a6815d023e3f8c825811701b1057625c80d920c905367de8f4d1f2e046406c411f8f6a047a096d00320d63c648288fc3099e047e0e387eb11b9047608e87b3023e0e9c801906b1e3241448428c7116b1047e78d90a1212a3e1c19f815c823b0e8c1d684e318e2421a073c52703b6446c85c40c78852031a06cd14d067e1e42063c5330a621074046804101b217dc1468ff31df23ecc08b907f11f2395c27b8c01011e031a06cc41d0a6214cc0118add011a17541b5836d008203fc06c808f02663dfc7448f591e96045c04d40d98a6203fc27b82911eea08a40ae40c78266)) (q (ReplayFast.packedGroup 6 0x129c20d40538cae158402981052349014e009802b001605bc2988f8f1836312c029887b10ce21cc02a885c80a717bc30883e50baa004c015852722ea14cc029853102de32e4875815f0a62004c211840d235e02da0afc01300560a24005816f0bde18441f285d50a4e45d4299805308462424077815f2206197c6ff8a9a80a7149c009802b00160f9465c85ef0c2217540ba8a8f2272068c19a84230842056c147805282df149c18684790ac232e420f844121c20e5203cc567221900e603c803882d301e43b2414d80f20ed209fc0790d6504e603c83c6825f01e4130410b80f22372034c07900d1005e03c8016820f01e42a340fb80f21a72077ce4302522422076c2eb1781036667681bc81a702fc2ef83331529031e3f687fe815b181411440ab815a195406380d30aca19542f380ab03e1034e23f83f90181031e23f85650c22133420b813707e608640f28ee1125d02b62f3913f025e113403d8d51028a329c060407f8bf61e9c88e84f913cd01f60a88a2a80f715940498dce80f301ec03c807d15322aa203ec07d0f4e036203ecc4f015901ee41f80c700f201ec3c59241039617ec46d85dd01a501ee03c80c700fe20ec29388db198a204c03d807d189e2f3c443407f80fe01f42a7884c818f031c03c80e780160376009802a818f03643d38c4f018d0366855807881a7149c41d40c790de0a7c44340ad93820a7c4474079815a211c03c807d1006031c410880901b220040c481f50a3e1b8c2d190fd04b203b43f28435008e073c06940d9902602b440182311001031e2108846815b211c2108809108e031c413882101b202b2069c5311069031e407884710120374063882101da02b2063c0e71026213440480dd01d20a7c38690fd189e027441788470caa179c21987e502d2034c06388351ea22002073c84700fe01f441f80e70e1e1a54554854f106a14a441d40e780f601f44078bcf1025039634a87d681bb2edc14f40d981da1d72069c469103102b621687e4814f07e44dd4099800a1652008c421001a002c211841d0bde003400283e5051e056c04c80e70aca195c05391a501ba413c72180108137175c04d40a7800a159432b91a5098902662eb83e51ef6107400685ef083e001404c809b88f2144204cc0a902b60a3c82780111fea1154701826480af00340054011851e056c005809b01523fd2006c41f006a015c21184210022003443680990522455204cc00d0022144c436400d801a00d42fb83e50b7a188404c80ad0afe029c474840e815b00341f28621006a048405688e904ea2d5420740ad8132004430985bd0bee149420e8c550b35029e30985bd0bee04842bf82750db1026631086130c22096c1f2832106620ccc7168099083a103c31d92190fb20c9c1be837503ae0eb49004099806a38b430983210c22108c12d841d0c7624d4193837d05b60dd4066807f075a465a006c423083e108485a8565013200444368513000a003401a8421014e150c10880c501a602b4151828081a700142c8869a815b397420e80f714fe13d4797839d189602a4171864f17ca2f5c3408bd8814f0264008886d0a260f942eb84d90022028e2fb817a813300d402bc4210a6d00362b2800d00ae02642fb83e50022175c4368035224e144c26d4099802200344369155000a175c20586030c71015e008800d10da00142eb840b0c72015c301915480af0014006801110da135c019863c801b103420e825b06aa0d94193804b00be0034165922b0fb2075c38080d30d4e151c0b2816701460d72006c1210c2618741f28057013243540068275007e1ddc2c940998242184c2fb83e5083606ec876800d241a09d43bb821a80af0c9c09086130bee096c27d8057083643b4006827524320d740eb81650369015e30985bd0bee105486a800d04ea1de429240358846029c008803507ca02b42fb85d704f9014e50a80a9067500d60908527083a0044029800d04ea184412d825d006a0c9c3bb807f2432086c0eb80d3232e48341d0908080a702f430985f707ca413a01ac121001a09d412e810b04360c9c03f861304b60b6c0669197241a0eb462a83748023108402980350b8a15a421d809919a6108c0c18011083a0394126823f07ca00ac2e780fb081e2314015829101b2015c50a40d98aa244248558f630f4e1ebc88e8699010a094c4e080ef0aaa2f8408340998a66014e210841f00a6004601a824d04960042029c423006a1074072823f0b9e154401b80d90306026414880531ec61b9c1204115849617dc00280b5044a08ec1064099884600d420e809881b3108c01a841d01ee026650a80e50522015e054824080a7114402d8a0f11f2340c08a401180a6108c07d8010806b015c125824d01b2020401a85c1032a07941828005037e026206cc00500ae092c6418cb480af092c002805701b1014e00283e50ad6025418780531e11039620e80e4822b2f5c3048b2d180a054437a41079666354c5d640ef8dba26c205bc0f702b60a4405480011fe23f547628ff51e4e07141bd8a9e811b093401785f7011a488a054c489121102465e58179049a00a401883f1003a10ac3cd85d5024202b42354085835a26ea015c5f10122456402780730056195c3088085000a319c184847a810b01cc015804f0c221754278909d032a195c30880ee809f024403980850b3e) (q (ReplayFast.packedGroup 6 0x4c02dc9b3142a02bc50780b1008e02ec02d800d1395016e0578a0f0162011c50a90ab0f4e44744d984df13321fa4074805b04b102ee3ab815d05ad02c650a80b10b96100c85587a70c9a284c2ab8998816302bc0018a0e815f28542e584032156490405784470c7d02be50a89b3012f47e44be405b831225f2015ca3109ba025c02d802b008e0bf44e0898b1b0605ca04bc0190a6a296a015ca5b003300640158047015e182c04b8f6d138102be00c802b21561e9c88e80470b9619342a989c100ef262c7a889ee8057039c00590ab0f4a1e9c0158019008e172c5168a4f149a290c4de860b099617748b1864d1b923a6c5c889bd14720f6438d89ea805701dc00c802b001501de00c80470b9642ac3d387b10d5602bc4fe8a4f0c16193474d84e90afa01da057d0ab0f4e006402385cb023602bc00c804714620ffc4c040afa1561e9c3a787750a5e016c8058877035228f2051c5cb0c9a025e30a860b0bfa270204accb90111006600580190bea17bc89f82b3010b158c23b809d2292105c6e7407b81d605243264019813a01ec07580f70306006485587a71586021203dc0f70306027404a8e6b00f5025607b81830032004c57185fc810b172c32685fd029101ee59884f901f100660098019020a0c8a00cc56500160acc2f7913f0bea027423f80c1068201ec2be801321561e9c04e85cb006e030c32680f7030642ac3d3877500320684300401981ee060c85587a7223a0062041c16311d901fe135808480e73b8410440618bde34948ac92050e220fb202ac9ef0aae2652027c9c10aae264201ed11d0c1e13e4390401989f227bc2aa89e2800700a400184f700260064027800a803300a400985270a62000c0518018805314c4001852700aa004c2988073000613cc0cb81990306149c014803d0696018452b89c31e5e44242e8807f0dee1a9434a861b01060254616855518c1025652d8641012e2f62041cbd117aa19045d8407f8ba213e45e88bd5176219042aa80e480c30d2c0c185d51e6a1e9c88e875b010a018412984f90b5208fc2ce8c9f00fe36244f940618b96442479089c1135e02543264029805200b405780b10266036415e80610b9602ec11f828080c3295c44988eb11ca21cc04b88a2807b004c29880730006060c29381e9001a011c6688083047e093401e83210176297c52b89c304a61bdc349815700c102ee8848f350f4e44743268253138226bc04ac55514422cf458d80678ade018a030c5e10a0e1434265806113822fac0338bd08107149c039800309ee065c002852b09e606642b485d504aa0a043bb917b017501ce04a800309ee004c02780730026000c0c18095017a13dc27981970332149c2ea800d213a011c041859902ea034c11f82550102021c1cb40d3a1561e9c627911d04a627040bc8b250ade14f484b8b1080e714c403989c2814713dc02740738a6227c42988a030a62000c0c1852714ae025427b801300e6315c04b804f18b1025e2f0811e80e714c4001818309f21bc4856852714ae025405e84f3032e066400985d500e642740418a5f14b6190c51f40958a62000c29380558f46015200cc7a3003101561448025801605fa00cc28902fd000e00c80bd0a6614c429380130ad21754001802500aa025401784d5012e08bc002854319e205f421b81770426028c84d81290572002c0a781230ae603c2051c28905020a8c051838b1a922802051c17b14ad025e10c820f0c5618dc0ef85931d1e0e6a04ac025000a32d202ac0190ad211e488640258006006405e85330baa009402a84c70802134c04a85b90b8a170c06986e0812b015420085b90b8a170c26380250006149c2b480950c5218dc31e8bc105560a0a04ac019012a10042e284c7012602f4293856901ea001404b863d014503d62b485d50a090156002801300320c34023838d072213c4012808106260bc40498531000602f429385690baa0c7c2c48591040a074467c82810546177c24f8501172e052c0a18797005e112c1098bc107ae01540e180f521561e9c3d2874f215a0fec0af40f599a2442452b8a5f0bc2270c52d856f0996332c09d87c904a2333a02ac98d21561e9c627874f06ae0fec3b78a76804b14c4001800b02460ae400c80bd0a4e15a42ea80550fa6164410387f90c720e3c144907320ea152483780251de90156293856900aa33e410282c480ab14c400585da8007195c00c85330ad2175400285ef1972076400181e7012610042e1871100aa07c2001c569000a076465c86570006082c2c686c681db128c05c40898cae377407e85928033065408e8527002615a42ea80050056003488d863d011210042e185bd0b8a18e4140847b01ea177c7259121003203b41e2417b94be17840ab817a81130474006911b002600ac00281950a4e15a40448cb4832b149c08e8591040a33e4006911b032a10042e280a2832b04742b485910c560864006911b240618742ea84f100a229fc0df82548303003464f847a8113022453f411d8a620a242b48527023a33e449e87d3040a164a08ec5330026023c2988527000204744c6800114ae06ac5be8b7f079607b20bfc5e3000105ee52f8e23140505e615889bb09022c7c0318b0c82eb42ac3d3911d138a13e44f9416f8c1a1e320afca31146a3a4451740ab9972174c002853b015502de2e884b280ab) (ReplayFast.packedGroup 6 0x42ac3d387750306036406b80171445015e07b801780160344006801700ee42ac3d387750116016c43b89e4802f01dc85587a701aa186403d8f790eea36ac178808b00b621dc0c3819305ee015c21c8c4f223a0dc491b80e9073a00644fb881d002e48dc067910f1469005e02384ab08da005a06ac10d00ef01ec85587a7223a01da02bc05721561e9c88e807b01d613e40c7874f0116016c011900b00322a9485587a700f603ac88e80d509f2063c01b81711315035603d90ab0f4e447407584f9031e015c06a40eb81a2002c00690ab0f4e1d3c045805b0046402c01b801917662ed42a991f10b1d034e00680d080af015c06840cb8ad608643158112811710ac20f807b21561e9c3ba80d10bf2034c14880eb1b560bc40658121011503ae88e8b950a1648dc0c78a8a81a7107c2fc8019008e01ec14885a102b603fc26e85530dce2e547ab409ba1561ec435586f31ab6018a03dc0eb00f6026c00c407b80f626ec85587a70eea06844e0855309ba034a03dc0eb001627042a980d10ad602bc03d40eb800a0342065c161040e032a069c9b103f6034a03dd0ab0f4e172c006807a81a3034485587a70eea051c06b40e58d96193206cc559035d034e57689c481930a8405240c3833a03fc071810109610026004818080c3002403040bd801230e205dc0090b1102c6004854c815f00241b140a580121442050c00918f9025e00481d4811700243c94075801246c2038c00905c101a60048e6680bb00241734051801218e2021c5cd090500fe00f802109b500ce114805a8047008c0198a3e80730bf402d4023807e27e402180390032290401184ab09d6209451c814d13cd010e0118043007203ac58f80191482008c85585990f4a1ec42ac90ad0d562ccc23b8b0d1de22bc444c404380262d2201fc013004500e620e80228067109c011ca3713f200cc47f81510046260c0ad853500b601bc6d74033885a008e4fc8a3713ce26e40118183213228fa011c2430046379c51f4023947e008c07b834509ba00542998527008e006402d8a41128e0a9c5b485e50d9a209451d856f0abe03ea00ad1b902b1002600486250c5a164c05d8033002a14bc01f4033807200cc2da85d3050201c201cc043017612740288015006600e419b80090b6a174c14087490512384c6f880011c1a38441d180c2808716b401985b50506010a028c34b01760024312862d0b260f0c2b680330baa18c42e985d7003238540f287cb0162084455b8abb0cd609ea021c5d3008500ce01c8015066e02ec23e80090baa18c431285d70c5a164c29781db0ada42e467c8211003e00cc0288c8d1b5236846c7805d074a0a5c03491c106e20c741798d9e80a317542e985d70cd60064028407185123812028c2b10141005600a80391952016c0288ca5067232c2028c0970baa175c18a801500a201c43b380090c4a02c428b807480a313ec2ea85d700123264312862d00a207742c98cb1063632b428b83a303ca32440978c8c80e3175c2ea831506e200543b38c75001232640988c8c8073105405d40158176105402d801500e2016c2ea85d7062a02f200ac05b002a00e4038c33f065500e605e805a802b00e40048df70bae1754316862f053218942e985931c9201c421b81111a66022c1cd8e4500a20e8c18d8033002a042c6e3408b8bae392400486250c5a164c6fb805b0176175416f81dd015e3b84869808a80e30024312862d0b2637dc2eb85d50c5e0a6402d80bb097a01c472282df03ba3b84045c0c9014a0fd40e4808a80e312ac724837100ba0e8c866813f0e8500e62ea85d70c5a18bc14c805b01760024312833d01a612f403a8d8101b231147288033075601c46d48039022e34e2038c5d503c900e66c080091bfa017405d81c900e200e43418e270dde0fd411681eb07f207846f440d99b0200246fe80bb0baa175c16f81dd058e3b840648d0b1b520fd408c82bb1c4d034e2eb85d500b60cf41b880090ba610dc0888dfd1a72034c72882df03ba3b8467081ef1b51034e02d833d001237f4312862d0b2604441d580970a2e042c6e640c3838e04e205ece2f1c6e0cf465240bb8012189431685930baa16b42e985b319ea143c28a8536816302c405d8c8d038e362a05dc1c907b902c60048c991b2607146dc40a5a3c236a2045c0091bee38846bd86fb19b5010e00581228013010c00485410ba60a242ea85d7033a365c33582c9014a006415f80a105523812021c5b50086087c10e82808087096c2ea80090f8a067488180b1022210a4215805b017631d46468c811962010c13583cb11a2022a05dc009220602c405d85d5033a096c11785d30bae02f46b1866b0592006444f80a0817b10ac02d85d5033a1f142eb91d51b52332468d833f23de367c3538125062a1a2467983710ff502ee2ea819d064a365a058c5d5033a174c1489221028235c402281171a5102be02d833d1c19025e2ea85d30a6d016e02d852d1422025c2f080af00b614c45078645017602f44e08553016102f602d897d0a62283c1ff8a128177025c2b78a12816316ac290409780b6025c0588b2f0ba2303c05784030aa6191c3398e9912f902c6337805a815f26cc4f0805b0a62283c121897d0c323a640c78e46812f14c4507405b942a016c04b812d0b96100c85587a7088e193204bc9b3142a02bc04b8a0e815f)))) (q (q (ReplayFast.packedGroup 6 0x8c306805b08be108407a8019001600fe626804e806b00a4011805b0c6e17c400980e10012037400986570c220fcc01a801d8016005c00e4035801203742168605018500be23d809f076610841b9807a804b006c63180250053127475540258036318c06e85f106d20e2402d80ad0a6d00262f78009003d00466ff812907aa23b2004c0030036004c008860b001203d40058553007e128401280c90a6e010c01484310b9d00a601a846101ce03ac17f816b00510096001800b004a11cc2b2802f0112024c2b6903705360e6a021c2f108c100fe0018043002600240058011019e39ec0c180490b1a032c049803e809300240018565004a0252021c0130aca195c308800d000a014201ac063006a012404740098a6a000c2b280130cae184400680050076196c1918115015611ec00491e31ba20182008c0030026293c008802a805b27040168c35179202cc4b3402d808e18340168359008629a44768ab1152e156c05b4043808e183402b805915aa2e7c021893a80b3090c27c86f70ce601645748d41123d01662ad87d500b225b202bc9e918a60ff4577402d808e015c0c7806713d228ac121802d04ae246a033c5530c1a01646aa88f480b3183405b89f704021d4a02bc553008e18344768057048600b46a08a6480af27a405b8a84809f0264031802d011d00fe00283230169009e23883e7004e1112017c5f109420acc02b402580b2006400580670145007e01285e70036195c30885351972020401f801f08221cd40a2804f00b614c4302802f0451013e01285e70102184400d8535197200fc00f83ef00b601d42988005050e013c0398228807f02f419a401f804a007c29a80ad00b5007e012853500ea179c298801b0c2201c41de831b003e093c01f8068810310b4012407588420092027c1d3004900be0ce805b126a390c02280e2805b064427c86f70de21a548f4824301b5009600d8657004a08ac0e08874804b0a24012801b8cae15f400d8527005a15942c9402d8a5e00b429680f3010201940ce801b09d21ffc2be805b001617b4308802f1bfe144c28d841100e900b62968291024e0674296828909d203cc13a8291003614b412d852f0102108c016402f806a00bc2ec804e805b016c18a80d71f3e404c8048ed316b23f5a00dc52f0afa195c8f18cb90036149c2968e5d0016020400980d109d2008c306805b045e0a8c063847f00ca03cc86e82fb0115006e02d80810026006c01680871a4e008c296852701360064053800b06320f2c657408189d2021410f80810ac6031c3ff80130cae184429680c5047600140db80470a4e002c19180c107760e5c0b68018818b0214040857d0cae031487191e3026d031629680130c22195c2b181b7008e149c050c00b01e639ec00c40858ac615f409e40818ac615f432b8593010213a43ff821f018a1292009c085084e01ec213809d004600641a784270032004c00584250e2602842b6827a814300640c1805b09ba0274389841d004615b4050808501ae10f404781910131021638985850bde32e423b81f70109028602d87130ada107400c84dd0aca001405080d7193a074480740fb8796016a045d0bd0115007626e8cd10c1a011c31f87510016402c00e4067826a019a058c3eb016103e6009800b80162942077c00b01dd03de00589088153002c05440f58016295a079c00b0cd503c60058a9a81db002c86840eb80164772073c00b0781039600581e281b3002c13140d7801610fa06ac00b01e50196005806481a7002c7d540d18016306a067c00b1ec903260058f2e814f002c45d40a3801621ca04dc00b11ad02660058ae6811f002c59d408b80162f6203fc00b131901ee0058a2480ef002c524406b801626a2033c00b10b9018e0058bb080b3002c44940558016280a029c00b13e1013e0058a8c807b002c52f403580162a7a018c00b138500be0058a7a8053002c551401d801628ca00cc00b14b5005e00580dd00b10056017801d00620422005c019002e002c00a8029009d005600c80170016005401490ab0f4e447402a90c5134e149c4cb89ab00ce2692005d0ab0f4e00d400b85cb0016023c0c1803d0a7e42ac05187a68017006485587a70b96002c884864c8017005c01a90ab0f4e447492085cb008e1fa407480a702de002c01140358026005a005c017006a002c2fc84230bee114c5dc8c7b052201aa01ac0350015005e00b80530032294c00b89eb137a0c946a940538032014c00b8a5280a7014c00b8a4e80a71594029801713d6197400b809b13f9014e00b8a43002e014c4f58e9b03961e9485687a7189e005c4fe8063054e226429e8d1d053a11f4095802280a7005c4f5801716d227f200cc0e7001617c400c861100a611d42fa807701ee02640ce4077a27e027432b8563014a354409b82a1012607c2029c0e700a642ac3d3911d0032004403f40538032004402940578a7203b40604053801642ac92085f10032172c02b802302de014c00c8ae308f2032202bc01908e2114c06480f6802b005c4c3897500ae42ac3d3911d12f213e40c1801480af015c2558019008e01dc7f0898b0aae00a44b940778032263a02bc057002e261a00ac015011d015e009898480a311ec02840178016034c03b90ab0f4e1dd402b818301ae005c60a86eb21561e9c00b85cb0ab2476c072407780ae) (ReplayFast.packedGroup 5 0xbe2988002805b00e40dc402b8a5a000a014c03902e5009e2138002803b007c741401b885a000a00cc003085a003407f865e802714d400140118c0a000a007cef52032072482c400b93ee01f447e400380aa000c018806b0012002c01e40038012000a005c05303fa01fa001c00301a6004400580190aa600c45ce807e801b1084211841d083e0034147815b01523b14007802300523fc2007c28f02b602a47fb400d801e14c4007801d083a108c07b800d009a056c0548013004e006c14880f1003e3b12013c0a902b60a447fb400d801a003a00ec00f003a00363f4841d0846004c006801101520024013806b00f601dc01e855d0e0639a2013c07b01f601da00ec00f0bee00341f28e6301be024400e84d1151e187a00ece6308460232009c533001f10840098479001a0194005803100d601ec0c8801d0c1a117c00780268027108400683e500d60044018800901a6004a007c41f001d00a60ad828f081a03ba013c5cd0361009619e805a80470cfc02d402180da016a00fc06f00b500762388022803711e403c401780be05a2009c4ed00150046009841d0021004e03f801101f20064009818b00d6035406c80110ad6001405740138026035406c80110ac602bc029800500d6055402a40138022036404e803c8023004c06780c9008e00641f387db01d2004430c852700a6160407a834b18421e2c87e92370061004e005805300fe00c409a8018802300f4004c009003d003e17d805a80130044308800f01760024150400f802e016c008800901ba17c400d80130cae184422c82a1014a2b8c00e8021004a293c0158359016210cc0138037001d00963088013003617c400480dd002e195c22c8ddd00220a84052805b003a0084571847d05460094192860b033a10b40ad86e51ac20b8c5f1860b0dca35f2012c6110026006c2f8800901ba005c32b845900220a84052805b003a00841928e7a8043011c2a880b10866009a00ec0f50032002c07280c9007d005e00480dd0036195c29a80f50016005c6ee82a300d601540c6807e802f14d400c800901ba002c079856d09fa006c07a801718d61df4352801d01d9004600480dd08be004429a80a0803b13e40294011804a006c2f8803b0012037400e8cb9066a0fbc04b8d250c2201740cf802105660e643cb86370026195c20a8459017216341388277005e0fcc1f0810300210076012805b0c6e037400d86570c2200a4011803500860fcc00e864b0a6e0acc00d86110c0a09e200ec0090be2195c0d280dd0036004c00e842d0c0a0674016815b07aa01147ce401d80120374009801c8087195c014801308f6002400d80dd0be2)) (q (ReplayFast.packedGroup 3 0x7c0108019004a008c017801700660c543b391050ac640740e28045000a000200bc01b11e2004c001873903660cd47d88f7305960794066901b030a005a007c01b001a00d2001c00b017e177c001400b801a00bc00d80130056009c01a8009001624c4101802d035600040e087d30f46003a005c03501fe011c018801d0dca002c01488f0806b03fc0ad8083241e3d5a016c26704060aa4020400384f2000a002c0050c7900660018535000610b40018019084e056a00cc003084e000c7fb800d006a3ddc00c88fd006e00b483d403780060034298801911da23c43b386e5031e408201ac00d01fd00c600184270c91) (q (ReplayFast.packedGroup 2 0x9c01580050036004c0178007001a003c76880010242000a000c00b04b606cc19a82cb1dee3a7c741804b00be033408786a7020e05940b3800119f23b9a007c1e50242000c19a400d800e004c019400780160054002801b02a6006c741800d005e004c3b38ed11b22056c1ea40058036004c0068007001e) (ReplayFast.packedGroup 0 0x110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33595 : (runProg 6 (evenMask 217) (s33595,get4 s33595 0) p33595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h8 h14 h15 h23 h28 h30 h64 h68 h75 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7469 u104 104),(R u1 Z3 1)⟩,⟨Z1110,(R (R (R (R Z4987 u14 14) u78 78) u96 96) u117 117),Z1110,Z1110⟩,⟨Z2161,Z5686,Z2161,Z2161⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6524,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4372 u93 93) u96 96),(R Z7751 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1392 u75 75),(R Z5096 u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2404,(R (R Z5962 u68 68) u75 75),Z2404,Z2404⟩,⟨Z3355,(R Z6737 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4744 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1734,(R (R Z5313 u90 90) u93 93),Z1734,Z1734⟩,⟨Z2631,Z6142,Z2631,Z2631⟩,⟨Z3575,(R (R Z6847 u28 28) u68 68),Z3575,Z3575⟩⟩,⟨⟨Z859,(R (R (R Z4911 u14 14) u78 78) u84 84),Z859,Z859⟩,⟨Z1935,Z5463,Z1935,Z1935⟩,⟨(R u120 Z2858 120),(R Z6330 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3786,(R Z7153 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4083 u14 14) u78 78),(R (R Z7526 u28 28) u104 104),(R u65 Z23 65)⟩,⟨(R u71 Z1165 71),(R (R Z5007 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5739 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3198 126),Z6574,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4462 u96 96),(R Z7834 u104 104),(R u7 Z313 7)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z5150 u84 84),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨Z2441,(R Z5994 u68 68),Z2441,Z2441⟩,⟨Z3413,(R (R Z6756 u68 68) u75 75),Z3413,Z3413⟩⟩,⟨⟨Z584,(R Z4787 u90 90),Z584,Z584⟩,⟨Z1765,(R (R Z5345 u90 90) u96 96),Z1765,Z1765⟩,⟨Z2658,(R Z6184 u75 75),Z2658,Z2658⟩,⟨Z3618,(R Z6882 u68 68),Z3618,Z3618⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4930 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,(R (R Z5519 u93 93) u96 96),Z1977,Z1977⟩,⟨(R u57 Z2943 57),Z6374,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3837,(R Z7208 u75 75),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),(R (R Z5035 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2302,(R Z5824 u117 117),Z2302,Z2302⟩,⟨Z3231,Z6626,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),Z4572,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1605 u93 93),(R (R Z5195 u90 90) u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2504 u104 104),(R Z6036 u75 75),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3471,(R Z6780 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),(R Z4828 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5375 u90 90),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2729,(R Z6232 u75 75),Z2729,Z2729⟩,⟨Z3680,Z7009,Z3680,Z3680⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5565 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z6416,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3878,(R (R Z7273 u75 75) u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4216,(R Z7694 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1355,(R Z5058 u84 84),Z1355,Z1355⟩,⟨(R u62 Z2351 62),(R Z5871 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3318,(R Z6713 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),Z5258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,(R Z6082 u104 104),Z2570,Z2570⟩,⟨Z3528,(R Z6812 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4884,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1899,(R Z5420 u93 93),Z1899,Z1899⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6293,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3750,Z7084,Z3750,Z3750⟩⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z4967 u14 14) u78 78) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2102 57),(R Z5631 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3029 57),Z6464,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z3973 u14 14) u78 78),Z7416,(R (R Z3973 u14 14) u78 78),(R (R Z3973 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4059 u14 14) u78 78) u90 90),Z7493,(R u1 Z7 1)⟩,⟨Z1118,(R (R Z4992 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u108 Z2173 108),Z5700,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6538 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4404 u93 93),(R (R Z7762 u28 28) u104 104),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5107 u84 84) u93 93),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2425 u15 15),(R Z5970 u68 68),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3373,(R Z6741 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4749 u14 14) u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1746,(R (R Z5328 u90 90) u93 93),Z1746,Z1746⟩,⟨(R Z2635 u52 52),(R Z6149 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3589,(R Z6853 u68 68),Z3589,Z3589⟩⟩,⟨⟨Z875,(R (R (R Z4916 u14 14) u78 78) u84 84),Z875,Z875⟩,⟨Z1955,(R Z5490 u117 117),Z1955,Z1955⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6348,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3803,(R Z7164 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4092 u14 14) u78 78),Z7546,(R u65 Z28 65)⟩,⟨(R u71 Z1172 71),(R (R Z5013 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5748 u117 117),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3202 126),(R Z6584 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4472,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1560,(R (R Z5168 u84 84) u117 117),Z1560,Z1560⟩,⟨Z2451,(R Z6002 u68 68),Z2451,Z2451⟩,⟨Z3425,(R (R Z6761 u68 68) u75 75),Z3425,Z3425⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R Z4794 u90 90),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨(R Z1787 u43 43),(R (R Z5351 u90 90) u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2694 116),(R (R Z6194 u28 28) u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3633,Z6939,Z3633,Z3633⟩⟩,⟨⟨Z919,(R (R Z4935 u14 14) u78 78),Z919,Z919⟩,⟨(R u7 Z1987 7),(R Z5530 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z6382 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3860,(R Z7220 u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4116 u14 14) u78 78),Z7605,(R u1 Z44 1)⟩,⟨(R u57 Z1254 57),(R (R Z5040 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,Z5831,Z2310,Z2310⟩,⟨(R Z3235 u64 64),(R Z6634 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4630,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5204 u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6046,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,(R Z6786 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),Z4838,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5391 u90 90),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2740,Z6244,Z2740,Z2740⟩,⟨Z3692,(R (R Z7043 u28 28) u75 75),Z3692,Z3692⟩⟩,⟨⟨Z982,(R (R (R Z4953 u14 14) u78 78) u96 96),Z982,Z982⟩,⟨Z2035,(R (R Z5573 u93 93) u117 117),Z2035,Z2035⟩,⟨(R u121 Z2964 121),Z6424,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3882,(R Z7297 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4264 u90 90) u96 96),(R Z7713 u104 104),Z155⟩,⟨Z1361,(R (R Z5069 u84 84) u117 117),Z1361,Z1361⟩,⟨(R u62 Z2362 62),Z5910,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3323,(R Z6718 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z440,(R Z4719 u117 117),Z440,Z440⟩,⟨(R u65 Z1701 65),(R Z5273 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2583 u52 52),Z6098,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3546,(R (R Z6824 u68 68) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z821 1),Z4892,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1920 u117 117),(R Z5425 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),Z6300,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3759,(R Z7097 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z1076,(R (R (R Z4972 u14 14) u78 78) u93 93),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5642 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6474 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R Z3978 u84 84),(R Z7434 u28 28),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4068 u14 14) u78 78) u93 93),(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨Z1124,(R (R Z4997 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5707,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6546 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z286,(R (R Z4408 u93 93) u117 117),Z7800,Z286⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5117 u84 84) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2432 107),(R Z5978 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3380,(R Z6747 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z546,(R Z4756 u84 84),Z546,Z546⟩,⟨Z1757,(R (R Z5335 u90 90) u93 93),Z1757,Z1757⟩,⟨(R u116 Z2642 116),Z6166,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3595,(R Z6862 u68 68),Z3595,Z3595⟩⟩,⟨⟨Z882,(R (R (R Z4921 u14 14) u78 78) u90 90),Z882,Z882⟩,⟨Z1968,Z5498,Z1968,Z1968⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6356,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3817,(R Z7191 u75 75),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u14 14) u78 78),(R Z7560 u104 104),(R u65 Z32 65)⟩,⟨Z1193,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1193,Z1193⟩,⟨(R u108 Z2283 108),Z5768,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 Z3206 126),Z6604,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4510,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5174 u84 84) u117 117),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2469,(R (R Z6010 u68 68) u104 104),Z2469,Z2469⟩,⟨Z3437,(R Z6766 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4800 u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u107 Z1805 107),(R Z5363 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6204 u75 75),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3645,(R Z6961 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1995 7),(R Z5540 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6398,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3864,(R (R Z7249 u28 28) u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u84 84),(R Z7618 u104 104),(R u65 Z68 65)⟩,⟨Z1296,(R (R Z5045 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2320,Z5842,Z2320,Z2320⟩,⟨Z3260,(R Z6654 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z396 1),Z4648,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1668 1),(R Z5224 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),Z6056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,(R (R Z6796 u28 28) u68 68),Z3505,Z3505⟩⟩,⟨⟨Z777,Z4853,Z777,Z777⟩,⟨Z1882,(R (R Z5399 u90 90) u117 117),Z1882,Z1882⟩,⟨Z2772,(R Z6256 u28 28),Z2772,Z2772⟩,⟨Z3710,(R Z7050 u75 75),Z3710,Z3710⟩⟩,⟨⟨Z1023,(R (R Z4958 u14 14) u78 78),Z1023,Z1023⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5582 u93 93) u117 117),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6440,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3895,(R Z7378 u104 104),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4296 u90 90),(R Z7734 u28 28),(R Z162 u8 8)⟩,⟨Z1368,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1368,Z1368⟩,⟨(R u126 Z2380 126),Z5930,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,(R Z6723 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1712,(R Z5299 u117 117),Z1712,Z1712⟩,⟨(R u116 Z2589 116),Z6112,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3563,(R (R Z6834 u68 68) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R Z4900 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5430 u93 93),Z1924,Z1924⟩,⟨Z2837,(R Z6310 u28 28),Z2837,Z2837⟩,⟨Z3764,(R Z7128 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z1088,(R (R (R Z4977 u14 14) u78 78) u93 93),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5653,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3057 121),(R Z6494 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨Z4018,(R Z7445 u28 28),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4079 u14 14) u78 78),(R Z7522 u28 28),(R u65 Z19 65)⟩,⟨Z1128,(R (R Z5002 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5728 u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u62 Z3191 62),(R Z6560 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4426 u96 96),(R Z7811 u104 104),(R Z295 u78 78)⟩,⟨(R Z1469 u30 30),(R Z5130 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2437,(R Z5986 u68 68),Z2437,Z2437⟩,⟨Z3386,(R (R Z6751 u68 68) u75 75),Z3386,Z3386⟩⟩,⟨⟨Z557,(R Z4768 u90 90),Z557,Z557⟩,⟨Z1761,(R (R Z5340 u90 90) u96 96),Z1761,Z1761⟩,⟨(R u116 Z2647 116),(R Z6176 u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3613,(R (R Z6869 u68 68) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z909,(R (R Z4925 u14 14) u78 78),Z909,Z909⟩,⟨(R Z1973 u104 104),Z5508,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2939 57),(R Z6364 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3825,(R (R Z7197 u75 75) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4102 u14 14) u78 78),(R Z7583 u104 104),(R u1 Z36 1)⟩,⟨(R u120 Z1212 120),(R (R Z5030 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,Z5817,Z2295,Z2295⟩,⟨(R u126 Z3210 126),(R Z6611 u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4540 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5182 u84 84),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6026 u68 68),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3445,(R Z6773 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4820 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1819,(R (R Z5369 u90 90) u117 117),Z1819,Z1819⟩,⟨Z2720,(R (R Z6214 u75 75) u104 104),Z2720,Z2720⟩,⟨Z3656,(R Z6993 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z961,(R (R (R Z4944 u14 14) u78 78) u90 90),Z961,Z961⟩,⟨(R u71 Z2016 71),(R Z5560 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6406,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3874,(R (R Z7256 u28 28) u75 75),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4171 u84 84),(R Z7688 u28 28),(R Z87 u68 68)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5050 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨(R u126 Z3293 126),(R Z6680 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4670,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1677 1),(R (R Z5243 u96 96) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),Z6070,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,(R Z6805 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z806 u78 78),Z4858,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1894,(R (R Z5408 u90 90) u117 117),Z1894,Z1894⟩,⟨(R u62 Z2789 62),Z6272,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3733,Z7075,Z3733,Z3733⟩⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z4962 u14 14) u78 78) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2089 57),(R Z5606 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z6454 u28 28),Z3018,Z3018⟩,⟨Z3935,Z7404,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4355 u117 117),(R Z7742 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1388 u75 75),(R (R Z5081 u84 84) u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2391 126),(R Z5957 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3341,(R Z6732 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z481,(R (R Z4739 u14 14) u78 78),Z481,Z481⟩,⟨Z1723,Z5306,Z1723,Z1723⟩,⟨Z2611,Z6124,Z2611,Z2611⟩,⟨Z3569,(R (R Z6841 u28 28) u68 68),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4907 u14 14) u78 78) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R Z5439 u96 96) u117 117),Z1928,Z1928⟩,⟨(R (R Z2849 u23 23) u56 56),Z6318,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3780,(R Z7140 u104 104),Z3780,Z3780⟩⟩,⟨⟨Z1103,(R (R (R Z4983 u14 14) u78 78) u96 96),Z1103,Z1103⟩,⟨Z2141,Z5662,Z2141,Z2141⟩,⟨Z3071,Z6508,Z3071,Z3071⟩,⟨(R Z4034 u117 117),(R Z7450 u28 28),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4055 u14 14) u78 78),(R Z7474 u104 104),(R u1 Z4 1)⟩,⟨Z1113,(R (R (R Z4989 u14 14) u78 78) u96 96),Z1113,Z1113⟩,⟨(R Z2162 u44 44),Z5688,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3116 108),Z6532,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4378 u93 93),(R Z7753 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1393 u75 75),(R Z5101 u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2409,(R (R Z5964 u68 68) u75 75),Z2409,Z2409⟩,⟨Z3357,(R (R Z6738 u28 28) u68 68),Z3357,Z3357⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4745 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1735,(R Z5320 u90 90),Z1735,Z1735⟩,⟨Z2632,Z6144,Z2632,Z2632⟩,⟨Z3577,(R Z6848 u68 68),Z3577,Z3577⟩⟩,⟨⟨Z864,(R (R (R Z4913 u14 14) u78 78) u84 84),Z864,Z864⟩,⟨Z1936,Z5481,Z1936,Z1936⟩,⟨(R u120 Z2859 120),(R Z6332 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3787,Z7155,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4084 u14 14) u78 78),(R Z7530 u28 28),(R u65 Z25 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5741,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3199 126),Z6576,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R Z4464 u96 96),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨Z1553,(R Z5155 u84 84),Z1553,Z1553⟩,⟨Z2443,(R Z5996 u68 68),Z2443,Z2443⟩,⟨Z3415,(R (R Z6757 u68 68) u75 75),Z3415,Z3415⟩⟩,⟨⟨(R u108 Z585 108),(R Z4789 u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1766,(R (R Z5346 u90 90) u96 96),Z1766,Z1766⟩,⟨Z2659,(R Z6186 u75 75),Z2659,Z2659⟩,⟨Z3619,Z6894,Z3619,Z3619⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4931 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1981 7),(R Z5524 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),Z6376,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3854,(R (R Z7210 u75 75) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4113 u14 14) u78 78),(R (R Z7592 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),(R (R Z5036 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2304,Z5827,Z2304,Z2304⟩,⟨(R Z3232 u64 64),Z6628,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4584,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1614,(R Z5197 u90 90),Z1614,Z1614⟩,⟨Z2507,Z6038,Z2507,Z2507⟩,⟨Z3472,(R Z6782 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R Z4832 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1846 108),(R Z5380 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2732,Z6236,Z2732,Z2732⟩,⟨Z3689,(R Z7011 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z971,(R (R (R Z4950 u14 14) u78 78) u90 90),Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z5566 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6418,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3879,(R (R Z7278 u75 75) u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4234,Z7705,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,(R (R Z5060 u84 84) u96 96),Z1358,Z1358⟩,⟨(R u62 Z2354 62),(R Z5886 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,(R (R Z6714 u68 68) u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),Z4707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),Z5262,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2579,(R Z6084 u104 104),Z2579,Z2579⟩,⟨Z3530,(R (R Z6813 u68 68) u104 104),Z3530,Z3530⟩⟩,⟨⟨Z811,(R Z4885 u117 117),Z811,Z811⟩,⟨Z1902,(R Z5421 u93 93),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6294,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3754,Z7088,Z3754,Z3754⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4968 u14 14) u78 78) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2105 u43 43),(R Z5632 u96 96),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3031 57),Z6466,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z3974 u14 14) u78 78),Z7417,(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7494,(R u1 Z12 1)⟩,⟨Z1119,(R (R Z4994 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u108 Z2175 108),Z5701,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6540 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4405 u93 93) u117 117),Z7769,(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2427 u15 15) u43 43),(R Z5972 u68 68),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3375,(R Z6742 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R Z4750 u14 14) u78 78),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1750,(R (R Z5329 u90 90) u93 93),Z1750,Z1750⟩,⟨(R Z2637 u52 52),(R Z6150 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3591,(R Z6857 u68 68),Z3591,Z3591⟩⟩,⟨⟨Z877,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z877,Z877⟩,⟨Z1956,Z5492,Z1956,Z1956⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6350,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3805,(R Z7166 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4093 u14 14) u78 78),(R Z7547 u104 104),(R u65 Z29 65)⟩,⟨(R u71 Z1174 71),(R (R Z5014 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5749 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3203 126),Z6592,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4474,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1566,(R Z5170 u84 84),Z1566,Z1566⟩,⟨Z2454,(R Z6004 u68 68),Z2454,Z2454⟩,⟨Z3427,(R (R Z6763 u68 68) u75 75),Z3427,Z3427⟩⟩,⟨⟨Z599,(R (R Z4795 u90 90) u117 117),Z599,Z599⟩,⟨Z1788,(R Z5357 u90 90),Z1788,Z1788⟩,⟨(R u116 Z2695 116),(R (R Z6196 u28 28) u75 75),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3641,(R Z6941 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z926,(R (R Z4936 u14 14) u78 78),Z926,Z926⟩,⟨(R u7 Z1990 7),(R Z5531 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),(R Z6384 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3861,(R (R Z7222 u75 75) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4117 u14 14) u78 78),Z7606,(R u1 Z45 1)⟩,⟨(R u121 Z1276 121),(R (R Z5041 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R Z5833 u117 117),Z2313,Z2313⟩,⟨Z3257,(R Z6636 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z387,Z4632,Z387,Z387⟩,⟨Z1659,(R Z5206 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6048,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,(R Z6787 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),Z4841,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R (R Z5393 u90 90) u117 117),Z1871,Z1871⟩,⟨Z2741,Z6248,Z2741,Z2741⟩,⟨Z3696,(R Z7046 u75 75),Z3696,Z3696⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z4954 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2041,(R Z5576 u93 93),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6428,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3883,(R Z7322 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z156,(R Z4266 u90 90),(R Z7718 u104 104),Z156⟩,⟨(R Z1363 u28 28),(R Z5071 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2365 62),Z5918,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3325,(R Z6719 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z450,Z4732,Z450,Z450⟩,⟨(R u65 Z1703 65),Z5285,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u52 52),Z6100,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3547,(R (R Z6829 u28 28) u68 68),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),Z4893,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),(R Z5426 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2818 126),Z6302,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3760,Z7100,Z3760,Z3760⟩⟩,⟨⟨Z1077,(R (R (R Z4973 u14 14) u78 78) u93 93),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R (R Z5648 u96 96) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z6476 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z3979 u84 84),Z7437,(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4071 u14 14) u78 78) u96 96),Z7514,(R u1 Z16 1)⟩,⟨Z1125,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1125,Z1125⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5711,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6550 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z289,(R Z4416 u93 93),(R Z7803 u104 104),Z289⟩,⟨Z1458,(R (R Z5119 u84 84) u96 96),Z1458,Z1458⟩,⟨(R u107 Z2433 107),(R Z5980 u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3382,(R (R Z6748 u68 68) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z4758 u84 84),Z547,Z547⟩,⟨Z1758,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1758,Z1758⟩,⟨(R u116 Z2643 116),Z6168,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3596,(R Z6863 u68 68),Z3596,Z3596⟩⟩,⟨⟨Z884,(R (R Z4922 u14 14) u78 78),Z884,Z884⟩,⟨Z1969,Z5502,Z1969,Z1969⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6358,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨Z3822,(R (R Z7192 u28 28) u75 75),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4097 u14 14) u78 78),(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z1203 u8 8) u23 23),(R (R Z5019 u14 14) u78 78),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R u108 Z2284 108),Z5772,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3207 126),Z6606,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4524,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1597,(R Z5176 u84 84),Z1597,Z1597⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6012 u68 68) u104 104),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3439,(R (R Z6769 u28 28) u68 68),Z3439,Z3439⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4809 u117 117),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u107 Z1808 107),(R Z5365 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6206 u75 75),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3647,Z6964,Z3647,Z3647⟩⟩,⟨⟨(R Z942 u23 23),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1996 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6400,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3866,(R (R Z7250 u28 28) u75 75),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u84 84),(R Z7624 u104 104),(R u65 Z69 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5046 u14 14) u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,(R Z5843 u117 117),Z2336,Z2336⟩,⟨Z3263,(R Z6656 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z398 1),Z4654,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R Z5227 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,(R Z6798 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u15 15),Z4854,(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z779 u8 8) u14 14) u15 15)⟩,⟨Z1885,(R Z5402 u90 90),Z1885,Z1885⟩,⟨(R u62 Z2777 62),Z6260,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3712,(R Z7063 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z1032,(R (R Z4959 u14 14) u78 78),Z1032,Z1032⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5583 u93 93) u117 117),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6446,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z3903 u84 84),(R Z7383 u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4308 u90 90),(R Z7735 u28 28),(R Z163 u8 8)⟩,⟨Z1369,(R (R Z5076 u84 84) u90 90),Z1369,Z1369⟩,⟨(R u126 Z2382 126),Z5942,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,(R (R Z6726 u68 68) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4736 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1713,Z5301,Z1713,Z1713⟩,⟨(R u116 Z2590 116),Z6114,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3564,(R Z6836 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z5435 u96 96),Z1925,Z1925⟩,⟨Z2839,(R Z6311 u28 28),Z2839,Z2839⟩,⟨Z3775,(R Z7129 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z1089,(R (R (R Z4978 u14 14) u78 78) u93 93),Z1089,Z1089⟩,⟨(R u121 Z2126 121),Z5658,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6496 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨Z4022,(R Z7446 u28 28),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4080 u14 14) u78 78),(R Z7523 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z1158 71),(R (R Z5004 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5730,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6566 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z296,(R Z4432 u96 96),(R Z7818 u104 104),Z296⟩,⟨(R Z1470 u30 30),(R Z5136 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2438 107),(R Z5988 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3388,(R (R Z6752 u68 68) u75 75),Z3388,Z3388⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4777,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1762,(R (R Z5341 u90 90) u96 96),Z1762,Z1762⟩,⟨(R u116 Z2649 116),(R Z6178 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3614,(R Z6871 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4926 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R (R Z5513 u93 93) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2940 57),Z6366,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3830,(R Z7203 u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4103 u14 14) u78 78),(R Z7588 u28 28),(R u1 Z37 1)⟩,⟨(R u120 Z1224 120),(R (R Z5031 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2297,Z5818,Z2297,Z2297⟩,⟨Z3211,(R Z6612 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z330 71),Z4548,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5188 u84 84) u117 117),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u108 Z2481 108),(R Z6028 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3446,(R Z6776 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4822 u93 93) u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1822,(R Z5371 u90 90),Z1822,Z1822⟩,⟨Z2722,(R (R Z6216 u75 75) u104 104),Z2722,Z2722⟩,⟨Z3663,(R Z6994 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5561 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z6408,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3875,(R Z7265 u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u84 84),(R Z7689 u28 28),Z88⟩,⟨Z1341,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1341,Z1341⟩,⟨Z2346,(R Z5858 u117 117),Z2346,Z2346⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6686 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4691,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1678 1),Z5247,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2556 u117 117),Z6074,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3522,(R (R Z6808 u28 28) u68 68),Z3522,Z3522⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4867,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1895,(R (R Z5413 u90 90) u117 117),Z1895,Z1895⟩,⟨(R u62 Z2790 62),(R Z6276 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3735,Z7076,Z3735,Z3735⟩⟩,⟨⟨(R Z1047 u23 23),(R (R Z4964 u14 14) u78 78),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u57 Z2091 57),(R Z5612 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),(R Z6456 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z3943,(R Z7406 u104 104),Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R (R Z7743 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1389,(R (R Z5086 u84 84) u90 90),Z1389,Z1389⟩,⟨(R Z2396 u78 78),(R Z5958 u68 68),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3351,(R Z6733 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4740 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1724,(R Z5308 u117 117),Z1724,Z1724⟩,⟨Z2613,(R Z6130 u28 28),Z2613,Z2613⟩,⟨Z3570,(R (R Z6842 u28 28) u68 68),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z5441 u96 96),Z1931,Z1931⟩,⟨(R (R Z2850 u23 23) u56 56),Z6322,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3782,Z7145,Z3782,Z3782⟩⟩,⟨⟨Z1104,(R (R (R Z4984 u14 14) u78 78) u96 96),Z1104,Z1104⟩,⟨(R Z2157 u44 44),Z5666,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6512,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨Z4042,(R Z7452 u28 28),Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4057 u14 14) u78 78) u90 90),(R Z7480 u104 104),(R u1 Z5 1)⟩,⟨Z1114,(R (R (R Z4990 u14 14) u78 78) u96 96),Z1114,Z1114⟩,⟨(R u108 Z2164 108),Z5691,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6534 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4392 u93 93),(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1430,(R (R (R Z5102 u84 84) u93 93) u96 96),Z1430,Z1430⟩,⟨Z2415,(R Z5966 u68 68),Z2415,Z2415⟩,⟨Z3359,(R Z6739 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4746 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1743,(R Z5321 u90 90),Z1743,Z1743⟩,⟨Z2633,Z6146,Z2633,Z2633⟩,⟨Z3578,(R Z6849 u68 68),Z3578,Z3578⟩⟩,⟨⟨Z866,(R (R (R Z4914 u14 14) u78 78) u84 84),Z866,Z866⟩,⟨Z1937,(R Z5484 u117 117),Z1937,Z1937⟩,⟨(R u120 Z2860 120),Z6340,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3789,(R Z7158 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4089 u14 14) u78 78),Z7532,(R u65 Z26 65)⟩,⟨(R u71 Z1169 71),(R (R Z5010 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5742,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3200 126),Z6580,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4466 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1554,(R Z5156 u84 84),Z1554,Z1554⟩,⟨(R u107 Z2444 107),(R Z5998 u68 68),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3422,(R (R Z6758 u68 68) u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u108 Z588 108),(R Z4792 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1768,(R (R Z5347 u90 90) u96 96),Z1768,Z1768⟩,⟨Z2665,(R Z6188 u75 75),Z2665,Z2665⟩,⟨Z3620,(R Z6896 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4932 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5525 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6378,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3858,(R Z7214 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4114 u14 14) u78 78),(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨(R u57 Z1244 57),(R (R Z5037 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2306,(R Z5828 u117 117),Z2306,Z2306⟩,⟨(R Z3233 u64 64),Z6630,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4622,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5201 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3475,(R (R Z6783 u28 28) u68 68),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4834 u96 96) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 Z1847 116),(R Z5381 u90 90),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2735,Z6238,Z2735,Z2735⟩,⟨Z3690,(R Z7017 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z973,(R (R (R Z4951 u14 14) u78 78) u90 90),Z973,Z973⟩,⟨(R Z2024 u104 104),(R (R Z5568 u93 93) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2962 121),Z6420,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3880,(R Z7280 u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4240 u117 117),Z7706,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1359,(R Z5063 u84 84),Z1359,Z1359⟩,⟨(R u62 Z2356 62),Z5890,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3321,(R Z6716 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R Z4716 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R Z5264 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u52 52),Z6090,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3531,(R Z6815 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),Z4888,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1918 u117 117),(R Z5423 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6296,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3756,(R Z7090 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z4969 u14 14) u78 78) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5636 u96 96),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),Z6468,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z3975 u14 14) u78 78),(R Z7418 u104 104),(R (R Z3975 u14 14) u78 78),(R (R Z3975 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4065 u14 14) u78 78) u93 93),(R Z7496 u104 104),(R u1 Z13 1)⟩,⟨Z1121,(R (R Z4995 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u108 Z2177 108),(R Z5703 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6542 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4406 u93 93) u117 117),(R Z7771 u104 104),(R Z270 u8 8)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5113 u84 84) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2428 107),(R Z5974 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3376,(R (R Z6743 u68 68) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R Z4751 u84 84),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1755,(R (R Z5332 u90 90) u93 93),Z1755,Z1755⟩,⟨(R Z2638 u52 52),(R Z6151 u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3593,(R (R Z6858 u68 68) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z878,(R (R (R Z4919 u14 14) u78 78) u84 84),Z878,Z878⟩,⟨Z1957,Z5493,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6352,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3806,(R (R Z7178 u28 28) u75 75),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4094 u14 14) u78 78),Z7549,(R u65 Z30 65)⟩,⟨(R u71 Z1175 71),(R (R Z5015 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5752,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3204 126),Z6600,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4506,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5171 u84 84),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2458,(R Z6006 u68 68),Z2458,Z2458⟩,⟨Z3428,(R Z6764 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z618,(R Z4798 u90 90),Z618,Z618⟩,⟨(R Z1790 u43 43),(R Z5361 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6200 u75 75),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3642,Z6952,Z3642,Z3642⟩⟩,⟨⟨Z932,(R (R (R Z4937 u14 14) u78 78) u90 90),Z932,Z932⟩,⟨(R u7 Z1992 7),(R Z5534 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6390,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3862,(R Z7241 u75 75),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4119 u14 14) u78 78),(R Z7607 u104 104),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R (R Z5042 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,(R Z5834 u117 117),Z2316,Z2316⟩,⟨Z3258,Z6644,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z389 1),Z4644,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R Z5207 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6050,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,(R (R Z6788 u68 68) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z754 u75 75),(R Z4845 u117 117),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1877,(R Z5396 u90 90),Z1877,Z1877⟩,⟨Z2744,Z6252,Z2744,Z2744⟩,⟨Z3703,(R Z7047 u75 75),Z3703,Z3703⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z4955 u14 14) u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2052 u8 8),(R (R Z5577 u93 93) u117 117),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6430 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z3885,(R Z7372 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z157,(R Z4286 u90 90),(R Z7724 u104 104),Z157⟩,⟨(R Z1364 u28 28),(R Z5072 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2370 u14 14),Z5922,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3326,(R Z6720 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z456,(R (R (R Z4733 u14 14) u78 78) u84 84),Z456,Z456⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,(R Z6104 u75 75),Z2585,Z2585⟩,⟨Z3548,(R Z6831 u68 68),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z828 1),(R Z4894 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1922 u117 117),(R (R Z5427 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2825,Z6304,Z2825,Z2825⟩,⟨Z3762,(R Z7102 u104 104),Z3762,Z3762⟩⟩,⟨⟨Z1079,(R (R (R Z4974 u14 14) u78 78) u93 93),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5649 u96 96) u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3055 121),Z6484,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4006,(R Z7439 u104 104),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4072 u14 14) u78 78) u96 96),Z7515,(R u1 Z17 1)⟩,⟨Z1126,(R (R Z5000 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5713 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 Z3181 62),(R (R Z6552 u28 28) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z292,(R Z4420 u93 93),Z7805,Z292⟩,⟨Z1461,(R (R Z5121 u84 84) u96 96),Z1461,Z1461⟩,⟨(R u107 Z2434 107),(R Z5982 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3384,(R (R Z6749 u68 68) u75 75),Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4762 u84 84),Z548,Z548⟩,⟨Z1759,(R (R Z5338 u90 90) u93 93),Z1759,Z1759⟩,⟨(R u116 Z2645 116),(R Z6172 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3609,(R (R Z6864 u68 68) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z887,(R (R (R Z4923 u14 14) u78 78) u93 93),Z887,Z887⟩,⟨(R Z1971 u104 104),(R Z5504 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2937 57),Z6360,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3823,(R Z7195 u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4099 u14 14) u78 78),(R Z7578 u28 28),(R u65 Z34 65)⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R Z5020 u14 14) u78 78),(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨(R u108 Z2287 108),(R Z5775 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3208 126),(R Z6609 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4528,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1598,(R Z5177 u84 84),Z1598,Z1598⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6018 u68 68),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3441,(R Z6771 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R Z625 u15 15),Z4812,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1814,(R Z5366 u90 90),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6208 u75 75),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3649,(R Z6966 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z943 u23 23),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1997 7),(R Z5550 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6402,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3868,(R (R (R Z7252 u28 28) u75 75) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4162 u84 84),(R (R Z7647 u28 28) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2342,Z5845,Z2342,Z2342⟩,⟨(R u126 Z3291 126),Z6664,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4666,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1674 1),(R (R Z5231 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),(R Z6062 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,(R (R Z6801 u68 68) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u15 15),(R Z4855 u117 117),(R (R (R Z780 u8 8) u14 14) u15 15),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z1888,(R Z5406 u90 90),Z1888,Z1888⟩,⟨(R u62 Z2780 62),Z6264,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3713,Z7071,Z3713,Z3713⟩⟩,⟨⟨Z1041,(R (R Z4960 u14 14) u78 78),Z1041,Z1041⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5586 u93 93),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6448,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3915,(R Z7401 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4319 u96 96),(R (R Z7736 u28 28) u104 104),(R Z164 u8 8)⟩,⟨Z1372,(R (R Z5077 u84 84) u90 90),Z1372,Z1372⟩,⟨(R u126 Z2386 126),(R Z5954 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,(R Z6730 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z463 u14 14),(R (R (R Z4737 u14 14) u78 78) u93 93),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1714,Z5302,Z1714,Z1714⟩,⟨(R u116 Z2598 116),Z6118,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3566,(R (R Z6839 u28 28) u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1926,(R Z5436 u96 96),Z1926,Z1926⟩,⟨Z2842,(R Z6312 u28 28),Z2842,Z2842⟩,⟨Z3776,(R Z7130 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R Z1097 u30 30),(R (R (R Z4980 u14 14) u78 78) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5659 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6500,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4026,(R Z7447 u28 28),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4081 u14 14) u78 78),(R Z7524 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z1161 71),(R (R Z5005 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5731,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3195 126),(R Z6568 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4452 u96 96),Z7820,(R Z297 u78 78)⟩,⟨(R Z1471 u30 30),(R (R Z5144 u84 84) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2439 107),(R (R Z5990 u28 28) u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3390,(R (R Z6753 u68 68) u75 75),Z3390,Z3390⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4778,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1763,(R (R Z5342 u90 90) u96 96),Z1763,Z1763⟩,⟨Z2651,(R Z6180 u75 75),Z2651,Z2651⟩,⟨Z3615,(R Z6873 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4927 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1975,(R (R Z5515 u93 93) u96 96),Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z6368,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3833,(R (R Z7205 u28 28) u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4104 u14 14) u78 78),(R Z7589 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5032 u14 14) u78 78) u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2299,Z5821,Z2299,Z2299⟩,⟨Z3228,Z6618,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5189 u84 84) u117 117),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u108 Z2487 108),Z6030,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3469,(R Z6778 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4825 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1825,(R Z5372 u90 90),Z1825,Z1825⟩,⟨Z2723,(R Z6224 u75 75),Z2723,Z2723⟩,⟨Z3668,(R Z6995 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R (R Z5562 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6410 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3876,(R Z7266 u75 75),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4184 u84 84),(R Z7690 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1352,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1352,Z1352⟩,⟨Z2347,(R Z5859 u117 117),Z2347,Z2347⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6688 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4694 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z5256,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6076,Z2560,Z2560⟩,⟨Z3524,(R Z6810 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4879 u117 117),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1897,(R (R Z5414 u90 90) u117 117),Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z6284,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3737,(R Z7077 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R Z1049 u23 23),(R (R Z4965 u14 14) u78 78),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2093 57),(R Z5627 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),Z6460,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z3947,Z7410,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4367,(R Z7748 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1390 u75 75),(R (R Z5087 u84 84) u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2401,(R Z5959 u68 68),Z2401,Z2401⟩,⟨Z3352,(R Z6734 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4741 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1726,(R Z5309 u117 117),Z1726,Z1726⟩,⟨Z2626,Z6136,Z2626,Z2626⟩,⟨Z3572,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1933,Z5452,Z1933,Z1933⟩,⟨(R u120 Z2856 120),Z6324,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3783,(R Z7147 u104 104),Z3783,Z3783⟩⟩,⟨⟨Z1105,(R (R (R Z4985 u14 14) u78 78) u96 96),Z1105,Z1105⟩,⟨(R Z2159 u44 44),Z5670,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6514 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨Z4044,Z7461,Z4044,Z4044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨Z1116,(R (R Z4991 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u108 Z2166 108),Z5696,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3124,(R Z6536 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4399 u93 93),(R (R Z7760 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5105 u84 84) u93 93),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z5968 u68 68),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3372,(R Z6740 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z496,(R (R (R Z4747 u14 14) u78 78) u117 117),Z496,Z496⟩,⟨Z1744,(R (R Z5323 u90 90) u117 117),Z1744,Z1744⟩,⟨(R Z2634 u52 52),Z6148,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3579,(R (R Z6851 u68 68) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z873,(R (R (R Z4915 u14 14) u78 78) u84 84),Z873,Z873⟩,⟨Z1945,Z5487,Z1945,Z1945⟩,⟨(R Z2877 u117 117),Z6346,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3801,Z7160,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4091 u14 14) u78 78),Z7539,(R u65 Z27 65)⟩,⟨(R u71 Z1171 71),(R (R Z5011 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5746,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3201 126),(R Z6582 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4467 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1557,(R Z5165 u84 84),Z1557,Z1557⟩,⟨(R u107 Z2446 107),(R Z6000 u68 68),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3424,(R (R (R Z6759 u68 68) u75 75) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u108 Z591 108),(R Z4793 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1771,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1771,Z1771⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6192 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3632,(R Z6936 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z917,(R (R (R Z4933 u14 14) u78 78) u117 117),Z917,Z917⟩,⟨(R u7 Z1986 7),(R (R Z5528 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6380,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3859,(R (R Z7217 u28 28) u75 75),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4115 u14 14) u78 78),(R Z7596 u28 28),(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z5830,Z2308,Z2308⟩,⟨(R Z3234 u64 64),Z6632,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4624,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5203 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6042,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,(R Z6785 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R Z4837 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5390 u90 90),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2738,Z6240,Z2738,Z2738⟩,⟨Z3691,(R Z7042 u75 75),Z3691,Z3691⟩⟩,⟨⟨Z976,(R (R (R Z4952 u14 14) u78 78) u93 93),Z976,Z976⟩,⟨Z2031,(R Z5571 u93 93),Z2031,Z2031⟩,⟨(R u121 Z2963 121),Z6422,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3881,(R (R Z7284 u75 75) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4248,(R Z7707 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1360,(R Z5066 u84 84),Z1360,Z1360⟩,⟨(R u62 Z2360 62),Z5898,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,(R Z6717 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z436 u75 75),(R Z4718 u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u65 Z1700 65),Z5266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u52 52),Z6092,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3545,(R (R Z6819 u28 28) u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R Z4890 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,(R Z5424 u93 93),Z1919,Z1919⟩,⟨(R u126 Z2815 126),Z6298,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3757,Z7096,Z3757,Z3757⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z4971 u14 14) u78 78) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z5637 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),Z6472,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z3976 u14 14) u78 78),(R Z7424 u28 28),(R (R Z3976 u14 14) u78 78),(R (R Z3976 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4067 u14 14) u78 78) u93 93),(R Z7502 u28 28),(R u1 Z14 1)⟩,⟨Z1123,(R (R Z4996 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2187,(R Z5704 u117 117),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6544 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z285,(R (R Z4407 u93 93) u117 117),(R Z7777 u104 104),Z285⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5114 u84 84) u93 93),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2430,(R Z5976 u68 68),Z2430,Z2430⟩,⟨Z3378,(R Z6745 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R Z4752 u84 84) u90 90),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1756,(R (R Z5333 u90 90) u93 93),Z1756,Z1756⟩,⟨(R u116 Z2640 116),(R Z6152 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3594,(R Z6860 u68 68),Z3594,Z3594⟩⟩,⟨⟨Z879,(R (R (R Z4920 u14 14) u78 78) u84 84),Z879,Z879⟩,⟨Z1959,(R Z5495 u117 117),Z1959,Z1959⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6354,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3813,(R (R Z7183 u75 75) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4095 u14 14) u78 78),Z7551,(R u65 Z31 65)⟩,⟨Z1182,(R (R Z5016 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u108 Z2281 108),Z5767,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3205 126),Z6602,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4508,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5172 u84 84),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2463,(R Z6008 u68 68),Z2463,Z2463⟩,⟨Z3430,(R Z6765 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4799 u93 93),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1791 u43 43),(R Z5362 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6202 u75 75),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3644,(R Z6954 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z938 u23 23),(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1993 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z6392,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3863,(R (R Z7248 u28 28) u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4146 u84 84),(R Z7613 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5043 u14 14) u78 78) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2318,(R Z5839 u117 117),Z2318,Z2318⟩,⟨Z3259,Z6652,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z392 1),Z4646,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z5216,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z6052,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3503,(R Z6792 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z758,Z4847,Z758,Z758⟩,⟨Z1879,(R Z5397 u90 90),Z1879,Z1879⟩,⟨Z2745,(R Z6254 u28 28),Z2745,Z2745⟩,⟨Z3708,(R (R Z7048 u75 75) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z4956 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5580 u93 93),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6432 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3886,Z7377,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z161,(R Z4291 u90 90),(R Z7733 u28 28),Z161⟩,⟨(R Z1365 u28 28),(R (R Z5073 u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z5926,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,(R (R Z6721 u28 28) u68 68),Z3327,Z3327⟩⟩,⟨⟨Z460,(R (R Z4734 u14 14) u78 78),Z460,Z460⟩,⟨Z1706,(R Z5294 u117 117),Z1706,Z1706⟩,⟨(R Z2586 u52 52),Z6110,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3550,(R Z6832 u68 68),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z4899 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),(R Z5429 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2836,Z6308,Z2836,Z2836⟩,⟨Z3763,(R Z7123 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z1080,(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),Z1080,Z1080⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5652 u96 96),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6492,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,⟨Z4010,(R Z7444 u28 28),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4074 u14 14) u78 78),(R Z7517 u104 104),(R u1 Z18 1)⟩,⟨Z1127,(R (R Z5001 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5715,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 Z3188 62),(R Z6558 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4422 u96 96),(R Z7809 u104 104),(R Z294 u78 78)⟩,⟨Z1464,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1464,Z1464⟩,⟨Z2435,(R Z5984 u68 68),Z2435,Z2435⟩,⟨Z3385,(R (R Z6750 u68 68) u75 75),Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R Z4764 u84 84) u117 117),Z551,Z551⟩,⟨Z1760,(R (R Z5339 u90 90) u93 93),Z1760,Z1760⟩,⟨(R u116 Z2646 116),(R Z6174 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3610,(R Z6866 u68 68),Z3610,Z3610⟩⟩,⟨⟨Z897,(R (R (R Z4924 u14 14) u78 78) u96 96),Z897,Z897⟩,⟨(R Z1972 u104 104),(R Z5505 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2938 57),(R Z6362 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3824,(R Z7196 u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4101 u14 14) u78 78),Z7581,Z35⟩,⟨(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R Z5029 u14 14) u78 78),(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,⟨(R u108 Z2294 108),Z5777,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 Z3209 126),(R Z6610 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4536,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5181 u84 84),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6020 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3443,(R Z6772 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z638,(R (R Z4813 u93 93) u96 96),Z638,Z638⟩,⟨Z1818,(R Z5367 u90 90),Z1818,Z1818⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6212 u75 75),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3651,(R Z6992 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z958,(R (R (R Z4942 u14 14) u78 78) u90 90),Z958,Z958⟩,⟨Z1998,(R Z5559 u93 93),Z1998,Z1998⟩,⟨(R u121 Z2954 121),Z6404,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3873,(R (R Z7254 u28 28) u75 75),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4170 u84 84),(R Z7668 u104 104),(R u65 Z71 65)⟩,⟨(R Z1312 u28 28),(R (R Z5049 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2344,(R Z5848 u117 117),Z2344,Z2344⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6672,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4668,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1675 1),(R Z5241 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),Z6068,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z6803 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4857,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1893,(R Z5407 u90 90),Z1893,Z1893⟩,⟨(R u62 Z2781 62),Z6268,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3715,(R Z7072 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z1044 u23 23),(R (R Z4961 u14 14) u78 78),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2083,(R Z5596 u96 96),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6452,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z3931,Z7403,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4350,(R Z7741 u28 28),(R Z166 u8 8)⟩,⟨Z1378,(R (R Z5078 u84 84) u90 90),Z1378,Z1378⟩,⟨(R u126 Z2388 126),(R Z5956 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,(R (R Z6731 u68 68) u75 75),Z3339,Z3339⟩⟩,⟨⟨Z470,(R (R (R Z4738 u14 14) u78 78) u96 96),Z470,Z470⟩,⟨Z1715,Z5305,Z1715,Z1715⟩,⟨(R u116 Z2602 116),Z6122,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3568,(R (R Z6840 u28 28) u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1927,(R Z5437 u96 96),Z1927,Z1927⟩,⟨(R (R Z2848 u23 23) u56 56),Z6316,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3778,(R (R Z7132 u28 28) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z4981 u14 14) u78 78) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6506,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨Z4030,(R (R Z7448 u28 28) u104 104),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4082 u14 14) u78 78),(R Z7525 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z1163 71),(R (R Z5006 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5736,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3197 126),Z6572,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4455 u96 96) u117 117),(R Z7824 u104 104),(R Z298 u78 78)⟩,⟨(R Z1472 u30 30),(R Z5146 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2440 107),(R (R Z5992 u28 28) u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3412,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3412,Z3412⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4780 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1764,(R (R Z5344 u90 90) u96 96),Z1764,Z1764⟩,⟨Z2655,(R Z6182 u75 75),Z2655,Z2655⟩,⟨Z3616,(R (R Z6875 u68 68) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4929 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1976 u104 104),(R (R (R Z5517 u93 93) u96 96) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2942 57),Z6370,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3835,(R Z7207 u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7590 u28 28),(R u1 Z39 1)⟩,⟨Z1235,(R (R Z5034 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2300,Z5822,Z2300,Z2300⟩,⟨Z3230,Z6620,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z332 71),Z4570,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1604 u96 96),(R Z5193 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u108 Z2493 108),(R Z6034 u75 75),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3470,(R Z6779 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),(R Z4826 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1831,(R Z5374 u90 90),Z1831,Z1831⟩,⟨Z2726,(R Z6230 u75 75),Z2726,Z2726⟩,⟨Z3675,(R (R Z6996 u28 28) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5564 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),(R Z6412 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3877,(R (R Z7267 u75 75) u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4212,(R (R Z7692 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1353,(R (R Z5056 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2348,(R Z5865 u117 117),Z2348,Z2348⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),Z4702,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),Z5257,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2567,Z6078,Z2567,Z2567⟩,⟨Z3525,(R Z6811 u68 68),Z3525,Z3525⟩⟩,⟨⟨(R Z809 u96 96),Z4881,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1898,(R Z5419 u93 93),Z1898,Z1898⟩,⟨(R Z2795 u56 56),Z6292,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3749,Z7082,Z3749,Z3749⟩⟩,⟨⟨Z1050,(R (R (R (R Z4966 u14 14) u78 78) u93 93) u96 96),Z1050,Z1050⟩,⟨(R u57 Z2100 57),(R (R Z5628 u96 96) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),Z6462,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z3955,(R Z7413 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4371 u93 93) u96 96),(R (R Z7749 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1391 u75 75),(R (R Z5088 u84 84) u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2403,(R Z5960 u68 68),Z2403,Z2403⟩,⟨Z3353,(R Z6735 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4743 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1729,Z5312,Z1729,Z1729⟩,⟨Z2629,Z6138,Z2629,Z2629⟩,⟨Z3574,(R (R Z6845 u28 28) u68 68),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1934,Z5462,Z1934,Z1934⟩,⟨(R u120 Z2857 120),Z6328,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3784,Z7152,Z3784,Z3784⟩⟩,⟨⟨Z1108,(R (R (R Z4986 u14 14) u78 78) u96 96),Z1108,Z1108⟩,⟨(R Z2160 u44 44),Z5685,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6516 u104 104),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨Z4046,(R Z7463 u104 104),Z4046,Z4046⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33595 ok33595)
