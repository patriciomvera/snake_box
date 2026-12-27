import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 589848) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 15704342614) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332377) (lf 666609714825691148) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114775774) (lf 127558248497246) (lf 17114775774) (lf 17114775774))) (node (node (lf 1400971) (lf 139648446742556) (lf 1400971) (lf 1400971)) (node (lf 1080969475564863632) (lf 954868679756546112) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1585320401457315920) (lf 828759098391920660) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440941)) (node (node (lf 116558702747794) (lf 1080983764853276712) (lf 116558702747794) (lf 116558702747794)) (node (lf 55531042021443) (lf 128649974693964) (lf 55531042021443) (lf 55531042021443)) (node (lf 58830516477995) (lf 7969732114849716273178) (lf 58830516477995) (lf 58830516477995)) (lf 3375461)) (node (node (lf 105563720745104) (lf 1080958476085919788) (lf 105563720745104) (lf 105563720745104)) (node (lf 53331750412365) (lf 1103463281961631756) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 7674737338654227218470) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 10469212171))) (node (node (node (lf 1204359) (lf 116553870278680) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 139653010145376) (lf 130303739076749) (lf 130303739076749)) (node (lf 16644833497) (lf 7231817308207136849932) (lf 16644833497) (lf 16644833497)) (node (lf 3211529) (lf 8191291225207982391364) (lf 3211529) (lf 3211529))) (node (node (lf 647199) (lf 589864) (lf 647199) (lf 647199)) (node (lf 1107986675685277862) (lf 9371900858127027437632) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6778806339) (lf 7674737328758622568468) (lf 6778806339) (lf 6778806339)) (lf 3227973)) (node (node (lf 1677910037) (lf 119858310889516) (lf 1677910037) (lf 1677910037)) (node (lf 12027664488512367419458) (lf 1117009263874195540) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1062978719843958954) (lf 8191102056431446442020) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3285391)) (node (node (lf 15235080355) (lf 136351656640566) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 134702523695130) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 7453367404769078444074) (lf 1859795) (lf 1859795)) (lf 12214255627))) (node (node (node (lf 2483134469) (lf 1008922871206674456) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 7822284278442500816950) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253801626) (lf 909828289194442764) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 1044949476315889738) (lf 3326223) (lf 3326223))) (node (node (lf 401425) (lf 1053942375476805672) (lf 401425) (lf 401425)) (node (lf 11946770586) (lf 116554004594760) (lf 11946770586) (lf 11946770586)) (node (lf 61029808136231) (lf 8191093041535610290198) (lf 61029808136231) (lf 61029808136231)) (lf 3391821)) (node (node (lf 15944730714125) (lf 864785692227010604) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 136347495727190) (lf 5973286981) (lf 5973286981)) (node (lf 110621361578709332299202606) (lf 127554355183652) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3424633)) (node (node (lf 10846928735012546469922) (lf 704584) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 119311307530437) (lf 1103500667773452336) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 7969930285327948841008) (lf 7986667575) (lf 7986667575)) (lf 16644137080))) (node (node (node (lf 4899151877) (lf 85766739132444) (lf 4899151877) (lf 4899151877)) (node (lf 91880723694654925561987088) (lf 100062269718582) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825364451359) (lf 7674521155976508391444) (lf 69825364451359) (lf 69825364451359)) (lf 3293467)) (node (node (lf 12013707411) (lf 126450682921000) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 1144037459110920264) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 972859988790198294) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539287)) (node (node (lf 4228112407) (lf 1053936877918847020) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 1053965465221365856) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7305703377987562766374) (lf 1974385) (lf 1974385)) (lf 94567060045848)) (node (node (lf 1333091880732508196) (lf 16107044940) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 52232641372183) (lf 1103496271203270726) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933496) (lf 1071964475802632260) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1008926169741606923)))) (node (node (node (node (lf 155659) (lf 14630469656) (lf 155659) (lf 155659)) (node (lf 3288702989) (lf 123159932829786) (lf 3288702989) (lf 3288702989)) (node (lf 66526963769417) (lf 7674512144379207122956) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 127556636950590) (lf 3187075) (lf 3187075))) (node (node (lf 80999653353768227677749252) (lf 11543085096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 1116998268757803072) (lf 12282388643) (lf 12282388643)) (node (lf 15101321437) (lf 882806691967041556) (lf 15101321437) (lf 15101321437)) (lf 3309873)) (node (node (lf 1237015) (lf 1117015860944044072) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 1053965465221333068) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 882806692369694746) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506533)) (node (node (lf 123158188507280) (lf 9372026947921477763116) (lf 123158188507280) (lf 123158188507280)) (node (lf 62128917192777) (lf 1103496267310956556) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 7969930279830390702118) (lf 974931) (lf 974931)) (lf 327691))) (node (node (node (lf 1335435) (lf 126450682888216) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 16643981412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224275530) (lf 828752500785184780) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 8781623064364780814404) (lf 3326217) (lf 3326217))) (node (node (lf 1302673) (lf 14630469672) (lf 1302673) (lf 1302673)) (node (lf 136902151184567) (lf 9150593972437638709312) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913024035) (lf 7674755343157132083220) (lf 6913024035) (lf 6913024035)) (lf 3227975)) (node (node (lf 1269787) (lf 128654404042796) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854511682) (lf 1117009263874310228) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177901) (lf 1044928583044513828) (lf 16175177901) (lf 16175177901)) (lf 3408241)) (node (node (lf 55528088969251) (lf 116561118134336) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295916739) (lf 1103503965503078436) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 882806693846089776) (lf 2040053) (lf 2040053)) (lf 589835))) (node (node (node (lf 10000375941) (lf 123151745466392) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 100060658991158) (lf 11745452199) (lf 11745452199)) (node (lf 14832853149) (lf 909804095509348364) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 1071984268622544976) (lf 3277077) (lf 3277077))) (node (node (lf 11879456909) (lf 105559827677224) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956087) (lf 1144030862041055304) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777123) (lf 7969741119849947774998) (lf 131407277777123) (lf 131407277777123)) (lf 3211601)) (node (node (lf 10537361557) (lf 9371810775139363586092) (lf 10537361557) (lf 10537361557)) (node (lf 58829979623499) (lf 1144040757645852758) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 7969885242734605287460) (lf 132507192090799) (lf 132507192090799)) (lf 3187075)) (node (node (lf 100617059360931) (lf 15435874376) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510599237829) (lf 134703731900490) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783975) (lf 1044957171152568368) (lf 17114783975) (lf 17114783975)) (lf 9060319304))) (node (node (node (lf 4899282969) (lf 105563585773596) (lf 4899282969) (lf 4899282969)) (node (lf 91882494649641645356941328) (lf 981884781036519478) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 140202833862815) (lf 6493992585651732906004) (lf 140202833862815) (lf 140202833862815)) (lf 3162407)) (node (node (lf 14161207443) (lf 116554004594728) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 1080990361923141704) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 7674728322658879438870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)) (node (node (lf 1302679) (lf 954857684774584364) (lf 1302679) (lf 1302679)) (node (lf 1495239061920055308) (lf 8855473106447699329120) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723467824) (lf 882806693175001126) (lf 202317723467824) (lf 202317723467824)) (lf 9060286488)) (node (node (lf 11745468587) (lf 119860995244116) (lf 11745468587) (lf 11745468587)) (node (lf 53332287348821) (lf 1103496271471706186) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007261) (lf 999907981276201030) (lf 2007261) (lf 2007261)) (lf 1144046255204073483)))) (node (node (node (node (lf 548883) (lf 15704342552) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 131956025983066) (lf 97318390292621) (lf 97318390292621)) (node (lf 103971162662587912732344344) (lf 8781316788803793485836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260675) (lf 7674737355146901635140) (lf 3260675) (lf 3260675))) (node (node (lf 95118293049477) (lf 1008900880973791272) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 1080969471202000960) (lf 1499191) (lf 1499191)) (node (lf 123709890961617) (lf 999900282278887444) (lf 123709890961617) (lf 123709890961617)) (lf 3244351)) (node (node (lf 47832446984211) (lf 1080992560946429992) (lf 47832446984211) (lf 47832446984211)) (node (lf 14228693186) (lf 139646433263692) (lf 14228693186) (lf 14228693186)) (node (lf 130307900137643) (lf 1044942876024799258) (lf 130307900137643) (lf 130307900137643)) (lf 3457383)) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353681) (lf 134700107022356) (lf 132506252353681) (lf 132506252353681)) (node (lf 1666396739890462770) (lf 1071984265803972646) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9328721960))) (node (node (node (lf 1597603) (lf 139646433034264) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 122610379350219) (lf 8191102043237306908684) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 7969930297422576746566) (lf 3260685) (lf 3260685))) (node (node (lf 1302663) (lf 15704342568) (lf 1302663) (lf 1302663)) (node (lf 16644513974) (lf 9372026958916594040896) (lf 16644513974) (lf 16644513974)) (node (lf 15772442819) (lf 693636810148102166) (lf 15772442819) (lf 15772442819)) (lf 3457353)) (node (node (lf 10671595675) (lf 819749695013699628) (lf 10671595675) (lf 10671595675)) (node (lf 126457193447558) (lf 1080983764853276758) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826572574827) (lf 1044931881579446308) (lf 69826572574827) (lf 69826572574827)) (lf 3506545)) (node (node (lf 11544076450) (lf 12885721152) (lf 11544076450) (lf 11544076450)) (node (lf 981901281160872082) (lf 1103490771497566246) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147495) (lf 972874282441359408) (lf 8121147495) (lf 8121147495)) (lf 14630469643))) (node (node (node (lf 13221666949) (lf 139646433148952) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1053942375476953142) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 7969885229540465754124) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 14027202705) (lf 5100863528) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719620923834398) (lf 128649974693960) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 131407277777095) (lf 101165136592918) (lf 131407277777095) (lf 131407277777095)) (lf 3375445)) (node (node (lf 10537312397) (lf 1008900880974020652) (lf 10537312397) (lf 10537312397)) (node (lf 129207314768067) (lf 1008926170010091610) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 7969930278730879074340) (lf 131407411994799) (lf 131407411994799)) (lf 3383707)) (node (node (lf 1035923583015338118) (lf 17046683720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834406084) (lf 16443572408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 118759604551742) (lf 206716307161176) (lf 206716307161176)) (lf 128652189450312))) (node (node (node (lf 1188989886728962052) (lf 10469687324) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 106114751766673) (lf 8855446061760190873654) (lf 106114751766673) (lf 106114751766673)) (node (lf 1144037465621479582) (lf 8781388850795878055956) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309863)) (node (node (lf 1220629) (lf 1053958868151468072) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 1144042956669141064) (lf 13624729795) (lf 13624729795)) (node (lf 136355549880550) (lf 7969885235038023893014) (lf 136355549880550) (lf 136355549880550)) (lf 3211615)) (node (node (lf 14966579351) (lf 1053936877918928940) (lf 14966579351) (lf 14966579351)) (node (lf 7449747535) (lf 9372063005305799114848) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 972878685722574886) (lf 132507192074417) (lf 132507192074417)) (lf 123154362794008)) (node (node (lf 15772016811) (lf 128657088397396) (lf 15772016811) (lf 15772016811)) (node (lf 53332287348809) (lf 134705745428568) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 972888582535184458) (lf 69826438225983) (lf 69826438225983)) (lf 864785690750451736)))) (node (node (node (node (lf 1138821) (lf 105558888153112) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 126458870415456) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007636) (lf 7231799293808627335180) (lf 136354476007636) (lf 136354476007636)) (node (lf 3482023) (lf 8781541999571487998020) (lf 3482023) (lf 3482023))) (node (node (lf 774704907479523466) (lf 1116987273641295912) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101717107957911) (lf 8486457142587358347328) (lf 101717107957911) (lf 101717107957911)) (node (lf 1013431976714764496) (lf 7674728321559367811092) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935)) (node (node (lf 819742003734659206) (lf 11543314476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14228693124) (lf 1144042956669141068) (lf 14228693124) (lf 14228693124)) (node (lf 129207851638955) (lf 1044949473094664218) (lf 129207851638955) (lf 129207851638955)) (lf 3457387)) (node (node (lf 12013838499) (lf 12214632502) (lf 12013838499) (lf 12013838499)) (node (lf 131956429430928) (lf 1103512760522489876) (lf 131956429430928) (lf 131956429430928)) (node (lf 2007219) (lf 882806693443436586) (lf 2007219) (lf 2007219)) (lf 136348502523944))) (node (node (node (lf 172037) (lf 6711509016) (lf 172037) (lf 172037)) (node (lf 4228243499) (lf 136355548954736) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 828759097855049740) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 8191327255104513048646) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 100060658843688) (lf 1187857) (lf 1187857)) (node (lf 1458346) (lf 123151745384520) (lf 1458346) (lf 1458346)) (node (lf 1603336999258325028) (lf 6272631657866327261206) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244363)) (node (node (lf 14698143899) (lf 8264961094718503436332) (lf 14698143899) (lf 14698143899)) (node (lf 48933703852103) (lf 1080987063388209238) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 936849888569327652) (lf 69826438324327) (lf 69826438324327)) (lf 3506547)) (node (node (lf 11544076420) (lf 136352327729216) (lf 11544076420) (lf 11544076420)) (node (lf 1531272257522515988) (lf 1103489672254357546) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 8191237171017337569328) (lf 8523800663) (lf 8523800663)) (lf 15704342539))) (node (node (node (lf 1368199) (lf 1144037459110920216) (lf 1368199) (lf 1368199)) (node (lf 62125695672361) (lf 1080963973643862070) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332690001951) (lf 6124994653782087483412) (lf 53332690001951) (lf 53332690001951)) (lf 3162395)) (node (node (lf 3422724115) (lf 128649974579240) (lf 3422724115) (lf 3422724115)) (node (lf 4362592305) (lf 1053962166686400584) (lf 4362592305) (lf 4362592305)) (node (lf 128108608413863) (lf 936849887629803542) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 1302559) (lf 954857684640301100) (lf 1302559) (lf 1302559)) (node (lf 1053962173196812426) (lf 9150621008329054142554) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080995317913796782) (lf 8781650068370359042084) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3506559)) (node (node (lf 26940786663461) (lf 15033172044) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834291348) (lf 1103496271069052996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775456441) (lf 936856486981271620) (lf 136905775456441) (lf 136905775456441)) (lf 123154362794070))) (node (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 9371981917422762115126) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690018385) (lf 7969741118750436147220) (lf 53332690018385) (lf 53332690018385)) (lf 3195179)) (node (node (lf 117108525670547) (lf 131948912230440) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 1080980466318344268) (lf 15235375299) (lf 15235375299)) (node (lf 16644964585) (lf 8191264178321450680342) (lf 16644964585) (lf 16644964585)) (lf 3440993)) (node (node (lf 12953297041) (lf 1008900881242652716) (lf 12953297041) (lf 12953297041)) (node (lf 6375989319) (lf 1144046255204073572) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 972868784883220518) (lf 132507057660081) (lf 132507057660081)) (lf 128651921014808)) (node (node (lf 26941055131685) (lf 14630469718) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106505241) (lf 6124985642184786214924) (lf 48934106505241) (lf 48934106505241)) (node (lf 1720444884026638398) (lf 1071971072872398928) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1080958476085461016))))) (node (node (node (node (node (lf 155653) (lf 622616) (lf 155653) (lf 155653)) (node (lf 3020251149) (lf 16107044950) (lf 3020251149) (lf 3020251149)) (node (lf 66526426865737) (lf 7231790286609372577804) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114710238) (lf 130857454469230) (lf 17114710238) (lf 17114710238))) (node (node (lf 1663115) (lf 864776895194464284) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 981890277923422272) (lf 1466419) (lf 1466419)) (node (lf 193520556769360) (lf 7305703368091958116372) (lf 193520556769360) (lf 193520556769360)) (lf 3178801)) (node (node (lf 116558232961156) (lf 1117012562409111592) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412161093) (lf 131948912230476) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 828753601236353050) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391845)) (node (node (lf 123155906789520) (lf 1116987273641754668) (lf 123155906789520) (lf 123155906789520)) (node (lf 53331750395977) (lf 1103472078054785036) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367650955440) (lf 7969885243834116915238) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 10470121500))) (node (node (node (lf 1335431) (lf 5771952152) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 15435874404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136354476007636) (lf 7305604284502109274124) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227913) (lf 1044949475913236548) (lf 3227913) (lf 3227913))) (node (node (lf 9961593105864873607178) (lf 622632) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1107986675685277846) (lf 105559827857472) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6778806307) (lf 7969885233938512265236) (lf 6778806307) (lf 6778806307)) (lf 3342661)) (node (node (lf 5972893719) (lf 123156845821996) (lf 5972893719) (lf 5972893719)) (node (lf 12027736546106405347394) (lf 9150566961834990714964) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1071985919098699946) (lf 1044926384021225508) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3309935)) (node (node (lf 12013887651) (lf 139650191573046) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 134702523777060) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7969876238833885413418) (lf 1859763) (lf 1859763)) (lf 12886007872))) (node (node (node (lf 4630618117) (lf 116554944118808) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 864791189785149494) (lf 11879702699) (lf 11879702699)) (node (lf 990912328639266970) (lf 936849886958714892) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178773) (lf 8191327260602071187536) (lf 3178773) (lf 3178773))) (node (node (lf 663569) (lf 1144014369366392872) (lf 663569) (lf 663569)) (node (lf 532525) (lf 1008922871206674504) (lf 532525) (lf 532525)) (node (lf 13208400242012121219142) (lf 1044925283570057238) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457357)) (node (node (lf 1946378253) (lf 8043645201829859950636) (lf 1946378253) (lf 1946378253)) (node (lf 5973352521) (lf 139646433263702) (lf 5973352521) (lf 5973352521)) (node (lf 110621361574202983892762670) (lf 7305793448880598712356) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3449251)) (node (node (lf 10847144907794660253730) (lf 14630469704) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 119311307530389) (lf 16443179070) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114800375) (lf 8191291214212866113584) (lf 17114800375) (lf 17114800375)) (lf 100064618414134))) (node (node (node (lf 2751668241) (lf 1116978477548240924) (lf 2751668241) (lf 2751668241)) (node (lf 91882494582086001678942224) (lf 1035927976699150390) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 105784551419033653416149022) (lf 7969669061156398088212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326235)) (node (node (lf 14161191059) (lf 128649974612008) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 136347495727176) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 999881586957074454) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841)) (node (node (lf 6375596055) (lf 1080958476085723180) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104516) (lf 1080987063388242016) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 7969786164642314584102) (lf 62129856716849) (lf 62129856716849)) (lf 1138712)) (node (node (lf 1400875) (lf 16643981388) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 1103500669249847366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 909835988728627270) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1144034160575987723)))) (node (node (node (node (lf 286731) (lf 15033171992) (lf 286731) (lf 286731)) (node (lf 3020201997) (lf 14630551642) (lf 3020201997) (lf 3020201997)) (node (lf 53332287234073) (lf 7969660049559096819724) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 127557308121150) (lf 3195139) (lf 3195139))) (node (node (lf 81000833945388945089052676) (lf 94562832187432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 954868679756578880) (lf 12282388627) (lf 12282388627)) (node (lf 123710025179345) (lf 891813891221798932) (lf 123710025179345) (lf 123710025179345)) (lf 3359031)) (node (node (lf 30238650343447) (lf 128649974808616) (lf 30238650343447) (lf 30238650343447)) (node (lf 55531042021381) (lf 1080987063388209228) (lf 55531042021381) (lf 55531042021381)) (node (lf 13355938164155175485482) (lf 891813891624452122) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359079)) (node (node (lf 123158188490896) (lf 105565330604086) (lf 123158188490896) (lf 123158188490896)) (node (lf 101553310987325458780586000) (lf 134705744805900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 8191291208715307974694) (lf 811091) (lf 811091)) (lf 100064618266664))) (node (node (node (lf 1597579) (lf 128649974579224) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 17046683748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558297154224275482) (lf 7969732107153134878732) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 1044957172494745668) (lf 3178765) (lf 3178765))) (node (node (lf 1433745) (lf 15033172008) (lf 1433745) (lf 1433745)) (node (lf 12886417590) (lf 1053947873035321408) (lf 12886417590) (lf 12886417590)) (node (lf 15772475619) (lf 7969930269934786052116) (lf 15772475619) (lf 15772475619)) (lf 3260743)) (node (node (lf 10404098780955983101962) (lf 131952938975276) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13356253318) (lf 9371999948313946046548) (lf 13356253318) (lf 13356253318)) (node (lf 131957302050988) (lf 828759099465662500) (lf 131957302050988) (lf 131957302050988)) (lf 3441009)) (node (node (lf 55528357437477) (lf 12885606464) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295916691) (lf 134705745002532) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 936849889374634032) (lf 2007253) (lf 2007253)) (lf 622603))) (node (node (node (lf 11074117765) (lf 6711590936) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 981884780365283382) (lf 16040452267) (lf 16040452267)) (node (lf 15101305045) (lf 972854491232059404) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 1071984269562069086) (lf 3162391) (lf 3162391))) (node (node (lf 14026940557) (lf 1035933474257109032) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956063) (lf 119852807929928) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608643271) (lf 6494019608349008805910) (lf 128108608643271) (lf 128108608643271)) (lf 3244369)) (node (node (lf 10537361549) (lf 94563100852268) (lf 10537361549) (lf 10537361549)) (node (lf 99739700883462732043010058) (lf 1080992560946430038) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 8191246171619522560036) (lf 140203907735783) (lf 140203907735783)) (lf 3219847)) (node (node (lf 127005338427555) (lf 15704342600) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510599237781) (lf 134704134553680) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783927) (lf 1071984266475061296) (lf 17114783927) (lf 17114783927)) (lf 9060401224))) (node (node (node (lf 1188972293469110276) (lf 10469572636) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 106114751783085) (lf 8634058111277509328950) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202699612319) (lf 828752501322055700) (lf 140202699612319) (lf 140202699612319)) (lf 3211559)) (node (node (lf 12013756563) (lf 981901273039798312) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 1144040757645852744) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7969876227838769135638) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 1826975) (lf 8634031084182186917932) (lf 1826975) (lf 1826975)) (node (lf 5436465227) (lf 9150621011627589025888) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107241) (lf 891813892429758502) (lf 132507192107241) (lf 132507192107241)) (lf 9060319256)) (node (node (lf 129204361732267) (lf 123159530176596) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106603593) (lf 1103500669920936016) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941725) (lf 127556637884486) (lf 1941725) (lf 1941725)) (lf 10469212184)))) (node (node (node (node (lf 548899) (lf 16107044888) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 136354072559706) (lf 130304007577771) (lf 130304007577771)) (node (lf 103972048106303450790821912) (lf 6051207673089068548108) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3318163) (lf 7969885260326791331908) (lf 3318163) (lf 3318163))) (node (node (lf 6346382602072256233604) (lf 1035922479140667432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 1144019866924712000) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305049) (lf 127555698065428) (lf 15101305049) (lf 15101305049)) (lf 3277119)) (node (node (lf 10256632915856673923090) (lf 1144046255204073512) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 116561454579844) (lf 1080990361923141708) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411962059) (lf 7674737332057157451802) (lf 131407411962059) (lf 131407411962059)) (lf 3359083)) (node (node (lf 2886000675) (lf 12214517814) (lf 2886000675) (lf 2886000675)) (node (lf 16107962577) (lf 1103490770289606676) (lf 16107962577) (lf 16107962577)) (node (lf 2023669) (lf 828759099868315690) (lf 2023669) (lf 2023669)) (lf 9060401192))) (node (node (node (lf 7158066364012550996100) (lf 116553870311448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 139653412798566) (lf 4228259887) (lf 4228259887)) (node (lf 121510733373595) (lf 828755799320117260) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 8191291226307494019142) (lf 3293453) (lf 3293453))) (node (node (lf 1433735) (lf 16107044904) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 116553870311496) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772442787) (lf 7969687076654419230742) (lf 15772442787) (lf 15772442787)) (lf 3490121)) (node (node (lf 10537361555) (lf 819749695282135084) (lf 10537361555) (lf 10537361555)) (node (lf 44535120453701) (lf 1117012562409111638) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 101166076117028) (lf 69826572574823) (lf 69826572574823)) (lf 3359091)) (node (node (lf 94569074278532) (lf 126456722931776) (lf 94569074278532) (lf 94569074278532)) (node (lf 1744981) (lf 1103496269055787046) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 127555160490032) (lf 8121147479) (lf 8121147479)) (lf 819211))) (node (node (node (lf 13221798021) (lf 123152013983768) (lf 13221798021) (lf 13221798021)) (node (lf 26941189365801) (lf 1080963973643829302) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690034775) (lf 8191264172823892541452) (lf 53332690034775) (lf 53332690034775)) (lf 3293463)) (node (node (lf 1204243) (lf 116553870278696) (lf 1204243) (lf 1204243)) (node (lf 96114251527134608588390430) (lf 136347495612488) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407277777063) (lf 882806692101259286) (lf 131407277777063) (lf 131407277777063)) (lf 3391829)) (node (node (lf 14832345237) (lf 94564711465004) (lf 14832345237) (lf 14832345237)) (node (lf 119860392116362) (lf 8486511200076538052698) (lf 119860392116362) (lf 119860392116362)) (node (lf 140203773485231) (lf 1044949473765752868) (lf 140203773485231) (lf 140203773485231)) (lf 3408255)) (node (node (lf 1035927981061849222) (lf 14227767372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9003002018649834406036) (lf 134706147819630) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25233924214) (lf 15570763838) (lf 25233924214) (lf 25233924214)) (lf 131950455947336))) (node (node (node (lf 1188989886728962064) (lf 119857237147676) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 132504104607917) (lf 9150593966940080570422) (lf 132504104607917) (lf 132504104607917)) (node (lf 139653010940062) (lf 828753600833699860) (lf 139653010940062) (lf 139653010940062)) (lf 3326247)) (node (node (lf 46731190542357) (lf 1080980466318344232) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161600707) (lf 1117024657037197384) (lf 14161600707) (lf 14161600707)) (node (lf 16108036326) (lf 1044943975268007958) (lf 16108036326) (lf 16108036326)) (lf 3318163)) (node (node (lf 12953313437) (lf 1080958476085805100) (lf 12953313437) (lf 12953313437)) (node (lf 5302214727) (lf 1117019159478976612) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 999900283486847014) (lf 132507191877809) (lf 132507191877809)) (lf 123151744958475)) (node (node (lf 15771984035) (lf 131955623329876) (lf 15771984035) (lf 15771984035)) (node (lf 66526963769431) (lf 5534689831825006821388) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 972891881070067792) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 94562832187416)))) (node (node (node (node (lf 1204357) (lf 105559827677208) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 128657893703776) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034163412) (lf 7453160222693544607756) (lf 15034163412) (lf 15034163412)) (node (lf 3514795) (lf 7969903274725300846660) (lf 3514795) (lf 3514795))) (node (node (lf 774704907278172292) (lf 1144008871808172072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 8634031095177303195712) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859683) (lf 7969876226739257507860) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 86871553228934) (lf 11543347244) (lf 86871553228934) (lf 86871553228934)) (node (lf 1630279) (lf 1117024657037197388) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690250) (lf 828753601907441700) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3506539)) (node (node (lf 15235063971) (lf 126456051843126) (lf 15235063971) (lf 15235063971)) (node (lf 131956429430928) (lf 134702523662358) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023651) (lf 972878685991010346) (lf 2023651) (lf 2023651)) (lf 11543085067))) (node (node (node (lf 303109) (lf 131948912148504) (lf 303109) (lf 303109)) (node (lf 7449468971) (lf 139654083887216) (lf 7449468971) (lf 7449468971)) (node (lf 120410684874907) (lf 8191147079233580695564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 1044953874094030918) (lf 3244303) (lf 3244303))) (node (node (lf 139277) (lf 100061329932328) (lf 139277) (lf 139277)) (node (lf 1458330) (lf 128649974612040) (lf 1458330) (lf 1458330)) (node (lf 1603336999258325028) (lf 6493992586751244533782) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293515)) (node (node (lf 14698111123) (lf 9371765739143089799212) (lf 14698111123) (lf 14698111123)) (node (lf 5436416071) (lf 1117015860944044118) (lf 5436416071) (lf 5436416071)) (node (lf 61030076833839) (lf 972878685588357156) (lf 61030076833839) (lf 61030076833839)) (lf 3252619)) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 1531270608053633044) (lf 1103496269324222506) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 7674737344151785357360) (lf 8523800631) (lf 8523800631)) (lf 16107044875))) (node (node (node (lf 1630343) (lf 1144040757645852696) (lf 1630343) (lf 1630343)) (node (lf 62126769446957) (lf 8634031089679745056822) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825498701903) (lf 828744804740546580) (lf 69825498701903) (lf 69825498701903)) (lf 3195163)) (node (node (lf 1812127763) (lf 139646433034280) (lf 1812127763) (lf 1812127763)) (node (lf 12953526449) (lf 1144034160575987784) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526567) (lf 972878684648833046) (lf 131407143526567) (lf 131407143526567)) (lf 3359063)) (node (node (lf 2080595991) (lf 94563771973676) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 9371981937213971415130) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788374702) (lf 1071984265669754916) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9060024331)) (node (node (lf 2751782949) (lf 819276) (lf 2751782949) (lf 2751782949)) (node (lf 52232775721031) (lf 1103500669115629636) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775325369) (lf 972885284000301124) (lf 136905775325369) (lf 136905775325369)) (lf 123151745466379))) (node (node (node (lf 614411) (lf 128653330300956) (lf 614411) (lf 614411)) (node (lf 1080969475564880044) (lf 9371999931821271629878) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1585320401457315920) (lf 1044926382947483668) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244331)) (node (node (lf 117108525670533) (lf 136347495612456) (lf 117108525670533) (lf 117108525670533)) (node (lf 8338874188302428700867) (lf 1117009263874179148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1925227) (lf 7969930271034297679894) (lf 1925227) (lf 1925227)) (lf 3473761)) (node (node (lf 15100780689) (lf 8486511174787770613804) (lf 15100780689) (lf 15100780689)) (node (lf 7449731143) (lf 1144050653250650212) (lf 7449731143) (lf 7449731143)) (node (lf 132506789224625) (lf 7305793449980110340134) (lf 132506789224625) (lf 132506789224625)) (lf 131950455947288)) (node (node (lf 3288703019) (lf 15033172054) (lf 3288703019) (lf 3288703019)) (node (lf 66526426882073) (lf 6272559594774731063308) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204310388959) (lf 999917876880851032) (lf 140204310388959) (lf 140204310388959)) (lf 1144008871808172056))))) (node (node (node (node (node (lf 286725) (lf 14227767320) (lf 286725) (lf 286725)) (node (lf 3288703013) (lf 16643981398) (lf 3288703013) (lf 3288703013)) (node (lf 48933972287513) (lf 7305577262904345001996) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204243271902) (lf 972885277557686334) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1155085) (lf 1035913683047907356) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 1008911876090298432) (lf 3691405347) (lf 3691405347)) (node (lf 123710025212121) (lf 7969786154746709934100) (lf 123710025212121) (lf 123710025212121)) (lf 3211569)) (node (node (lf 954848892909928580) (lf 123152013983784) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505183301) (lf 123152013983820) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 7453250302382673575962) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424613)) (node (node (lf 123158188507292) (lf 8855473077860397006892) (lf 123158188507292) (lf 123158188507292)) (node (lf 62127843418185) (lf 134702523580428) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085497268139327664) (lf 1044943976341749798) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 954848888546885643))) (node (node (node (lf 1597575) (lf 123151745351704) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 15704342628) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1794139) (lf 7453178237092054122508) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 8191327254005001420868) (lf 3260681) (lf 3260681))) (node (node (lf 1187979) (lf 14227767336) (lf 1187979) (lf 1187979)) (node (lf 1107986675685179542) (lf 1053947873035206720) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7181492323) (lf 8191246162823429537812) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 5972893717) (lf 11543543852) (lf 5972893717) (lf 5972893717)) (node (lf 12027736550504451858498) (lf 1008922871475208276) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175177963) (lf 828755800930730020) (lf 16175177963) (lf 16175177963)) (lf 3342703)) (node (node (lf 15235113123) (lf 12885491776) (lf 15235113123) (lf 15235113123)) (node (lf 6107586579) (lf 1103489671851704356) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 7674737340853250474026) (lf 1728691) (lf 1728691)) (lf 12885426187))) (node (node (node (lf 4630683653) (lf 1053958868151468056) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 864791190724673590) (lf 11879702695) (lf 11879702695)) (node (lf 15101305051) (lf 999900281742016524) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 1044953874765119568) (lf 3195157) (lf 3195157))) (node (node (lf 5436219409) (lf 105558888153128) (lf 5436219409) (lf 5436219409)) (node (lf 532509) (lf 1080980466318344264) (lf 532509) (lf 532509)) (node (lf 13208400242012121219110) (lf 6494001593950499291158) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490125)) (node (node (lf 1946329101) (lf 8265006130714777223212) (lf 1946329101) (lf 1946329101)) (node (lf 12101460473106039095364) (lf 1080990361923141718) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192090855) (lf 1044942876695887908) (lf 132507192090855) (lf 132507192090855)) (lf 3473785)) (node (node (lf 10847144912193109426215) (lf 15033172040) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 121510330785941) (lf 134703329247300) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 1044949474571059248) (lf 16712130791) (lf 16712130791)) (lf 100060390408203))) (node (node (node (lf 4899151889) (lf 94568469331996) (lf 4899151889) (lf 4899151889)) (node (lf 91882494649641645491191824) (lf 1080963973643943990) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 140202833862875) (lf 1044917586854330388) (lf 140202833862875) (lf 140202833862875)) (lf 3440925)) (node (node (lf 10403111059) (lf 131948912148520) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 139646433263688) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 7305793441184017317910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277145)) (node (node (lf 6375858207) (lf 1116987273641558060) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920104460) (lf 1117015860944076896) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723713616) (lf 1044931881713664038) (lf 202317723713616) (lf 202317723713616)) (lf 100064618266648)) (node (node (lf 10994466657705893576714) (lf 17046683724) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 103367511432038939215151126) (lf 1103503967784779846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121530463204868280) (lf 936857586492899398) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1117015860944044043)))) (node (node (node (node (lf 548875) (lf 819224) (lf 548875) (lf 548875)) (node (lf 11068262641749675245580) (lf 126458467762266) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526963769369) (lf 8191020978444014092300) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 127558247759934) (lf 3227907) (lf 3227907))) (node (node (lf 81000834017446539126980612) (lf 94563100622888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 1008911876090331200) (lf 1466531) (lf 1466531)) (node (lf 15101321433) (lf 936849887495585812) (lf 15101321433) (lf 15101321433)) (lf 3424567)) (node (node (lf 47830836387863) (lf 136347495727144) (lf 47830836387863) (lf 47830836387863)) (node (lf 97926090784102505085681668) (lf 1117015860944044108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407546245323) (lf 936849887898239002) (lf 131407546245323) (lf 131407546245323)) (lf 3408231)) (node (node (lf 1335331) (lf 12214403126) (lf 1335331) (lf 1335331)) (node (lf 101553901283135817486237712) (lf 1103472078591655956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 1044949473899970598) (lf 811059) (lf 811059)) (lf 100059182333963))) (node (node (node (lf 1335443) (lf 131948912115736) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 128658296356966) (lf 1433647) (lf 1433647)) (node (lf 1558297154224209946) (lf 1044925282898968588) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 7674755370644922777670) (lf 3195149) (lf 3195149))) (node (node (lf 1302667) (lf 819240) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 1080969471202197568) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 1044949472692011028) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 85232590831888008332066826) (lf 136350985551916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 126457193447558) (lf 119853479051350) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 10773096719422698307588) (lf 119859653066816) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698569923) (lf 134702523793446) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 972878686393663536) (lf 2023543) (lf 2023543)) (lf 14227767307))) (node (node (node (lf 13221601413) (lf 128649974693912) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 1008906378532159542) (lf 16040452263) (lf 16040452263)) (node (lf 15101304989) (lf 7305793435686459179020) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 1450129) (lf 1053947873035026472) (lf 1450129) (lf 1450129)) (node (lf 69823216672799) (lf 123151745466440) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108608643239) (lf 7969759134248457289750) (lf 128108608643239) (lf 128108608643239)) (lf 3293521)) (node (node (lf 14832345243) (lf 94563771940908) (lf 14832345243) (lf 14832345243)) (node (lf 99740291179273090748661770) (lf 1117021358502264918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735727) (lf 1044943976207532068) (lf 140203907735727) (lf 140203907735727)) (lf 3416479)) (node (node (lf 127005875298467) (lf 16107044936) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307415701) (lf 134704671424600) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 107764488110142) (lf 16577781943) (lf 16577781943)) (lf 123154362794056))) (node (node (node (lf 1188989885655154692) (lf 10469605404) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 132503030849709) (lf 9150566945342316298294) (lf 132503030849709) (lf 132503030849709)) (node (lf 139653010940122) (lf 7674584206371291693076) (lf 139653010940122) (lf 139653010940122)) (lf 3227943)) (node (node (lf 14161240211) (lf 1008922871206674472) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 1080992560946430024) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803303) (lf 1044942875756363798) (lf 136905372803303) (lf 136905372803303)) (lf 3473755)) (node (node (lf 10671579287) (lf 9371900847131911159852) (lf 10671579287) (lf 10671579287)) (node (lf 5436465223) (lf 9371981940512506298464) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 909828290939273254) (lf 132507192107185) (lf 132507192107185)) (lf 116557292929048)) (node (node (lf 11611234467) (lf 14227898452) (lf 11611234467) (lf 11611234467)) (node (lf 66526426882133) (lf 134705745363024) (lf 66526426882133) (lf 66526426882133)) (node (lf 16376496348) (lf 1071965575314260038) (lf 16376496348) (lf 16376496348)) (lf 327704)))) (node (node (node (node (lf 9518817198302440800260) (lf 16643981336) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 95119232770189) (lf 139652607492186) (lf 95119232770189) (lf 95119232770189)) (node (lf 103972048137830297584074776) (lf 6272568601973985820684) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326211) (lf 8191246189211708604484) (lf 3326211) (lf 3326211))) (node (node (lf 702640716170477700) (lf 1053936877918584872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578662) (lf 954868679890862144) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305041) (lf 7305793440084505690132) (lf 15101305041) (lf 15101305041)) (lf 3309887)) (node (node (lf 10256777031044749778962) (lf 100067101294636) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 13222035588) (lf 1080992560946430028) (lf 13222035588) (lf 13222035588)) (node (lf 131407411962027) (lf 7969885237237047148570) (lf 131407411962027) (lf 131407411962027)) (lf 3391851)) (node (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (node (lf 15034097808) (lf 1103503964429336596) (lf 15034097808) (lf 15034097808)) (node (lf 2007267) (lf 7969786166841337839658) (lf 2007267) (lf 2007267)) (lf 123154362794024))) (node (node (node (lf 1089541) (lf 5771984920) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066955) (lf 7453250294686092181516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 1044949476047454278) (lf 3326221) (lf 3326221))) (node (node (lf 1433759) (lf 16643981352) (lf 1433759) (lf 1433759)) (node (lf 16644571321) (lf 5771984968) (lf 16644571321) (lf 16644571321)) (node (lf 195719848542276) (lf 8191048005539336503318) (lf 195719848542276) (lf 195719848542276)) (lf 3162443)) (node (node (lf 120407060603027) (lf 7822239236948668891180) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933166964805) (lf 123152013983830) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574799) (lf 882806693040783396) (lf 69826572574799) (lf 69826572574799)) (lf 3391859)) (node (node (lf 11074289796) (lf 128655746220096) (lf 11074289796) (lf 11074289796)) (node (lf 48933972254741) (lf 1103500667102363686) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 7305793455477668479024) (lf 8121147447) (lf 8121147447)) (lf 1138788))) (node (node (node (lf 882795696851353733) (lf 1035951066443415576) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 62125695688745) (lf 1144014369366540342) (lf 62125695688745) (lf 62125695688745)) (node (lf 69825498701915) (lf 8781559983183671934988) (lf 69825498701915) (lf 69825498701915)) (lf 3326231)) (node (node (lf 1543675923) (lf 119852807815208) (lf 1543675923) (lf 1543675923)) (node (lf 11732696719070564040734) (lf 139646433149000) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 135805324288199) (lf 891813891356016662) (lf 135805324288199) (lf 135805324288199)) (lf 3424597)) (node (node (lf 14832345229) (lf 1080958476085690412) (lf 14832345229) (lf 14832345229)) (node (lf 128656485138570) (lf 9150593986731289870426) (lf 128656485138570) (lf 128656485138570)) (node (lf 140203773452463) (lf 8191327236412815376420) (lf 140203773452463) (lf 140203773452463)) (lf 3441023)) (node (node (lf 1035927981531652230) (lf 704588) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9002984002601856041108) (lf 1103490773510832196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161176) (lf 891820490707484740) (lf 206716307161176) (lf 206716307161176)) (lf 128649974611979))) (node (node (node (lf 106507) (lf 123155772080156) (lf 106507) (lf 106507)) (node (lf 132503030833297) (lf 1144014369366769718) (lf 132503030833297) (lf 132503030833297)) (node (lf 139652943790238) (lf 7305658332095684329492) (lf 139652943790238) (lf 139652943790238)) (lf 3457321)) (node (node (lf 10182728842672787832836) (lf 123151745466408) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15235342531) (lf 1144046255204073544) (lf 15235342531) (lf 15235342531)) (node (lf 16644907238) (lf 7674755344256643710998) (lf 16644907238) (lf 16644907238)) (lf 3375457)) (node (node (lf 15100797085) (lf 1144008871808516140) (lf 15100797085) (lf 15100797085)) (node (lf 6375989323) (lf 1117021358502264932) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856721) (lf 127555698212902) (lf 132507057856721) (lf 132507057856721)) (lf 9060515864)) (node (node (lf 8633859947400709554314) (lf 136353669906516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287348761) (lf 5682263784414951669772) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640382) (lf 999913478834339920) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 94563771711512)))) (node (node (node (node (lf 1335429) (lf 1080969471201902616) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 131956428636256) (lf 130304007577765) (lf 130304007577765)) (node (lf 136354476007636) (lf 7674521151578461880332) (lf 136354476007636) (lf 136354476007636)) (node (lf 3383707) (lf 1044946177378304068) (lf 3383707) (lf 3383707))) (node (node (lf 253969) (lf 12214255656) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 8855392024062220468288) (lf 135802102669479) (lf 135802102669479)) (node (lf 6913040483) (lf 8191237155624174780436) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 100066162565254) (lf 116559775957036) (lf 100066162565254) (lf 100066162565254)) (node (lf 56630687899719) (lf 1008922871206690900) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458690218) (lf 7305658340891777351716) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3162479)) (node (node (lf 11476983971) (lf 128655075131446) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 1103489670912180246) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 127555698245674) (lf 2023635) (lf 2023635)) (lf 954857684640038923))) (node (node (node (lf 565253) (lf 139646433067032) (lf 565253) (lf 565253)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867210) (lf 1044931879968833548) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 1044957172628963398) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 1008906378532012072) (lf 3288473613) (lf 3288473613)) (node (lf 1392794) (lf 136347495530568) (lf 1392794) (lf 1392794)) (node (lf 195719848296484) (lf 828752501456273430) (lf 195719848296484) (lf 195719848296484)) (lf 3342667)) (node (node (lf 8043492070650799079562) (lf 864785691287486508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5973286983) (lf 1144037459110920278) (lf 5973286983) (lf 5973286983)) (node (lf 110620845065368920025317422) (lf 127555698196516) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375481)) (node (node (lf 56627600613411) (lf 622664) (lf 56627600613411) (lf 56627600613411)) (node (lf 1531272257522401300) (lf 134705745051690) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 7969885249331675054128) (lf 7986798679) (lf 7986798679)) (lf 16644104312))) (node (node (node (lf 2751602693) (lf 1117021358502264856) (lf 2751602693) (lf 2751602693)) (node (lf 62126769446953) (lf 981884780365398070) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825498701855) (lf 7231799298206673846292) (lf 69825498701855) (lf 69825498701855)) (lf 3244315)) (node (node (lf 10134659219) (lf 116553870311464) (lf 10134659219) (lf 10134659219)) (node (lf 12953518256) (lf 1053965465221333064) (lf 12953518256) (lf 12953518256)) (node (lf 135805726941351) (lf 999900282413105174) (lf 135805726941351) (lf 135805726941351)) (lf 3408215)) (node (node (lf 4228112411) (lf 1008900880974053420) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 9150639022727563657306) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788341934) (lf 828755801064947750) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 9060401163)) (node (node (lf 3288670247) (lf 15435874380) (lf 3288670247) (lf 3288670247)) (node (lf 52232775720983) (lf 134705745264708) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 999906881764573252) (lf 136904835801273) (lf 136904835801273)) (lf 6711590923))) (node (node (node (lf 1155211) (lf 131951865233436) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328720) (lf 9372026953419035902006) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 193520556818520) (lf 6494019607249497178132) (lf 193520556818520) (lf 193520556818520)) (lf 3309867)) (node (node (lf 85771907383428) (lf 119853479051304) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 1144030862041055308) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 1044949472826228758) (lf 61030076801099) (lf 61030076801099)) (lf 3490145)) (node (node (lf 15101075613) (lf 8855446056262632734764) (lf 15101075613) (lf 15101075613)) (node (lf 7449862223) (lf 9372026982006338224234) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919587536) (lf 7969876236634862157862) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 136348502523928)) (node (node (lf 26941055131661) (lf 819286) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287332425) (lf 6493920523659648335884) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243271902) (lf 127557845844056) (lf 140204243271902) (lf 140204243271902)) (lf 12214255640))))) (node (node (node (node (node (lf 548869) (lf 704536) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 17046683734) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865689) (lf 7453151215494289850380) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 972886377069330494) (lf 3162371) (lf 3162371))) (node (node (lf 42334217805837) (lf 9150539909450900865052) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499315) (lf 1053947873035092032) (lf 1499315) (lf 1499315)) (node (lf 123710025212113) (lf 101165002375188) (lf 123710025212113) (lf 123710025212113)) (lf 3244337)) (node (node (lf 116558702747780) (lf 1080987063388209192) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042054213) (lf 1035951066443415628) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545428901930) (lf 7969786158045244817434) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457381)) (node (node (lf 1008911880251736208) (lf 9150666019036560490540) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 62128917192781) (lf 1103489670241091596) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 8191264187117543702566) (lf 974947) (lf 974947)) (lf 94567328481320))) (node (node (node (lf 1204363) (lf 6711476248) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 16107044964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232909840411) (lf 7674539165976971395084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 1044953873959813188) (lf 3293449) (lf 3293449))) (node (node (lf 1187975) (lf 704552) (lf 1187975) (lf 1187975)) (node (lf 1107986125593821334) (lf 1080969471202082880) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6913024067) (lf 1044943975133790228) (lf 6913024067) (lf 6913024067)) (lf 3211591)) (node (node (lf 1261056275853262868) (lf 126455380754476) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12027736550504854519879) (lf 9150593983432754987092) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15906726061) (lf 7969759141945038684196) (lf 15906726061) (lf 15906726061)) (lf 3375473)) (node (node (lf 1351717) (lf 12885524544) (lf 1351717) (lf 1351717)) (node (lf 14698586323) (lf 1103496268921569316) (lf 14698586323) (lf 14698586323)) (node (lf 1108019663920054450) (lf 1044943976610185258) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1105992))) (node (node (node (lf 4630814725) (lf 1117009263874179096) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 9371810780636921724982) (lf 16040468655) (lf 16040468655)) (node (lf 14832853205) (lf 127555697999884) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 1044957173300052048) (lf 3227925) (lf 3227925))) (node (node (lf 1187981) (lf 1008911876090232872) (lf 1187981) (lf 1187981)) (node (lf 368669) (lf 1117009263874179144) (lf 368669) (lf 368669)) (node (lf 13208400238163494748198) (lf 828753600967917590) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3178833)) (node (node (lf 1279038238836817932) (lf 8486367059599694495788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663051) (lf 1117019159478976598) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 7674737337554715590692) (lf 140203907735787) (lf 140203907735787)) (lf 3506553)) (node (node (lf 10847144912193109418018) (lf 819272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117112149942421) (lf 134703463465030) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 8191327243009885143088) (lf 16712130743) (lf 16712130743)) (lf 1008906378532012043))) (node (node (node (lf 4899282961) (lf 100066027552796) (lf 4899282961) (lf 4899282961)) (node (lf 91882494649641645491159056) (lf 1116992771199778870) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123710025195679) (lf 6272631656766815633428) (lf 123710025195679) (lf 123710025195679)) (lf 3195173)) (node (node (lf 12013723795) (lf 136347495530536) (lf 12013723795) (lf 12013723795)) (node (lf 6644359235) (lf 1053968763756265544) (lf 6644359235) (lf 6644359235)) (node (lf 9076843046387410583718) (lf 7453367393773962166294) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067)) (node (node (lf 1302683) (lf 1144008871808434220) (lf 1302683) (lf 1302683)) (node (lf 1495237412451287052) (lf 1144037459110953056) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723713584) (lf 101166210334758) (lf 202317723713584) (lf 202317723713584)) (lf 105562176487448)) (node (node (lf 90068884478223274941366282) (lf 14227783764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777753) (lf 134705745281094) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 972886383511928902) (lf 2007277) (lf 2007277)) (lf 1144037459110920203)))) (node (node (node (node (lf 286739) (lf 15435874328) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 128657491050586) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426767385) (lf 1044916486805815308) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 7453376426261984362564) (lf 3252619) (lf 3252619))) (node (node (lf 95118293082253) (lf 94563771711528) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 1053947873035124800) (lf 1466515) (lf 1466515)) (node (lf 15101321425) (lf 972878684514615316) (lf 15101321425) (lf 15101321425)) (lf 3162431)) (node (node (lf 47832447000599) (lf 1053968763756265512) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681079912863791333380) (lf 136347495727180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407546245291) (lf 999883785980330010) (lf 131407546245291) (lf 131407546245291)) (lf 3424615)) (node (node (lf 2617548835) (lf 12214435894) (lf 2617548835) (lf 2617548835)) (node (lf 101553901350691461298454544) (lf 134702523645972) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 1044957170481479718) (lf 679987) (lf 679987)) (lf 9060286504))) (node (node (node (lf 1597587) (lf 136347495497752) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 131956831289446) (lf 3288719403) (lf 3288719403)) (node (lf 1558295504352788506) (lf 828753600296828940) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 8191264204709729747014) (lf 3244301) (lf 3244301))) (node (node (lf 1433739) (lf 15435874344) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 8855473088855513284672) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 1044957169273520148) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 10404368998033136959498) (lf 139649520484396) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15436669062) (lf 1035947767908483158) (lf 15436669062) (lf 15436669062)) (node (lf 62129856929895) (lf 7969786163542802956324) (lf 62129856929895) (lf 62129856929895)) (lf 3482023)) (node (node (lf 94569074278532) (lf 123158187999296) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 1103489671985922086) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 127555698294832) (lf 8523817079) (lf 8523817079)) (lf 704523))) (node (node (node (lf 11074183301) (lf 136347495612440) (lf 11074183301) (lf 11074183301)) (node (lf 1071953480082866342) (lf 1035927976699035702) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832803997) (lf 7674737324360576057356) (lf 14832803997) (lf 14832803997)) (lf 3227927)) (node (node (lf 1712273) (lf 1144019866924613672) (lf 1712273) (lf 1712273)) (node (lf 11732417495893667069982) (lf 6711590984) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805726957799) (lf 7969786155846221561878) (lf 135805726957799) (lf 135805726957799)) (lf 3342673)) (node (node (lf 121506572230797) (lf 981879282807144492) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385788735498) (lf 1144050653250650198) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485287) (lf 8191264186018032074788) (lf 140203773485287) (lf 140203773485287)) (lf 3359103)) (node (node (lf 819750800901554310) (lf 16643981384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510330671253) (lf 134705074077790) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 108863999754302) (lf 2039929) (lf 2039929)) (lf 128649974579211))) (node (node (node (lf 1188989886728896516) (lf 116558702215196) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 132504104607919) (lf 8486511180285328752694) (lf 132504104607919) (lf 132504104607919)) (node (lf 123160269373598) (lf 1044925283435839508) (lf 123160269373598) (lf 123160269373598)) (lf 3260711)) (node (node (lf 7748434236364146507923) (lf 116554944118824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235326147) (lf 1117021358502264904) (lf 15235326147) (lf 15235326147)) (node (lf 136355549880550) (lf 7674737329858134196246) (lf 136355549880550) (lf 136355549880550)) (lf 3490139)) (node (node (lf 14966579355) (lf 94564711579692) (lf 14966579355) (lf 14966579355)) (node (lf 6376005711) (lf 9150666047623862812768) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 936849888703545382) (lf 132507192074449) (lf 132507192074449)) (lf 9060401176)) (node (node (lf 15772000427) (lf 126458065109076) (lf 15772000427) (lf 15772000427)) (node (lf 48934106603545) (lf 1103512764549021776) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 936859785516154954) (lf 2089087) (lf 2089087)) (lf 11543085080)))) (node (node (node (node (lf 1106053) (lf 17046683672) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 15033204832) (lf 130303739125925) (lf 130303739125925)) (node (lf 136904298930389) (lf 6493929530858903093260) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 1044943978355015748) (lf 3350935) (lf 3350935))) (node (node (lf 774698310208405636) (lf 1080958476085461032) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957927) (lf 8265096213702441074752) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272273) (lf 7453367392674450538516) (lf 15101272273) (lf 15101272273)) (lf 3326271)) (node (node (lf 10256777044239291965458) (lf 105564659515436) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 116561454579844) (lf 1117021358502264908) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411765419) (lf 7969930273233320935450) (lf 131407411765419) (lf 131407411765419)) (lf 3441003)) (node (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (node (lf 16107839632) (lf 134705744871444) (lf 16107839632) (lf 16107839632)) (node (lf 2007251) (lf 1044931881982099498) (lf 2007251) (lf 2007251)) (lf 128652189450280))) (node (node (node (lf 106501) (lf 123151745384472) (lf 106501) (lf 106501)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 1044928581433901068) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 8781587036667273412678) (lf 3162383) (lf 3162383))) (node (node (lf 783713206245867654) (lf 17046683688) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12013887643) (lf 119852807848008) (lf 12013887643) (lf 12013887643)) (node (lf 195719848542244) (lf 6125057705276382412822) (lf 195719848542244) (lf 195719848542244)) (lf 3195211)) (node (node (lf 14698127515) (lf 819749695953223724) (lf 14698127515) (lf 14698127515)) (node (lf 4899528773) (lf 1035951066443415638) (lf 4899528773) (lf 4899528773)) (node (lf 69826572574767) (lf 891813892295540772) (lf 69826572574767) (lf 69826572574767)) (lf 3424627)) (node (node (lf 94569074278532) (lf 131954281152576) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522516036) (lf 134702523826218) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 7969876242132420296752) (lf 8523800679) (lf 8523800679)) (lf 15435874315))) (node (node (node (lf 1237127) (lf 1080987063388209176) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 1008906378532192310) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701911) (lf 7969930265536739541004) (lf 69825498701911) (lf 69825498701911)) (lf 3522841)) (node (node (lf 1812111379) (lf 6711476264) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1008926169741606984) (lf 1581121) (lf 1581121)) (node (lf 135805324288167) (lf 909828289865531414) (lf 135805324288167) (lf 135805324288167)) (lf 3473749)) (node (node (lf 990878240020267148) (lf 1144008871808401452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128657491845258) (lf 1144034160576069722) (lf 128657491845258) (lf 128657491845258)) (node (lf 1144046262788374758) (lf 1044957170347261988) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3473791)) (node (node (lf 8486322024707295297670) (lf 14630469708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002017000365523092) (lf 1103492972534120516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25233924184) (lf 909834889216999492) (lf 25233924184) (lf 25233924184)) (lf 139646433067019))) (node (node (node (lf 221195) (lf 10469802012) (lf 221195) (lf 221195)) (node (lf 132504104607889) (lf 9150620988537844842550) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843297) (lf 7674593213570546450452) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 83418980732527781374738436) (lf 128649974693928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161633475) (lf 1053958868151468108) (lf 14161633475) (lf 14161633475)) (node (lf 136355549880550) (lf 7969903249436533407766) (lf 136355549880550) (lf 136355549880550)) (lf 3408225)) (node (node (lf 15101075615) (lf 981879283478380588) (lf 15101075615) (lf 15101075615)) (node (lf 7449731147) (lf 1117024657037197412) (lf 7449731147) (lf 7449731147)) (node (lf 132507057856689) (lf 1071957877524906022) (lf 132507057856689) (lf 132507057856689)) (lf 126452897726488)) (node (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563509310) (lf 127557308973136) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 981879282806915096)))) (node (node (node (node (lf 1597573) (lf 5100863512) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 16644776148) (lf 7969669056758351577100) (lf 16644776148) (lf 16644776148)) (node (lf 3178761) (lf 7969930296323065118788) (lf 3178761) (lf 3178761))) (node (node (lf 385055) (lf 12885426216) (lf 385055) (lf 385055)) (node (lf 828762948696850582) (lf 9150539929242110165056) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7181475939) (lf 1044942875622146068) (lf 7181475939) (lf 7181475939)) (lf 3195205)) (node (node (lf 819742003734659206) (lf 11543429164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 56630687883331) (lf 1053958868151484500) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071986469458493610) (lf 7969741127546529169444) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3244399)) (node (node (lf 12013854883) (lf 131953610063926) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 1103490770423824406) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 7305793452179133595690) (lf 2023603) (lf 2023603)) (lf 94563771711499))) (node (node (node (lf 1409392645) (lf 116554004594712) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 864791188845625398) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253867162) (lf 882806691430170636) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 8191291228506517274698) (lf 3293455) (lf 3293455))) (node (node (lf 5435957261) (lf 1035927976698888232) (lf 5435957261) (lf 5435957261)) (node (lf 11946770586) (lf 139646433067080) (lf 11946770586) (lf 11946770586)) (node (lf 1892455) (lf 7969732112650693017622) (lf 1892455) (lf 1892455)) (lf 3375437)) (node (node (lf 1286173) (lf 7822284272944942678060) (lf 1286173) (lf 1286173)) (node (lf 5436416069) (lf 128649974808662) (lf 5436416069) (lf 5436416069)) (node (lf 110621361578709332567638062) (lf 972867685371592740) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3408249)) (node (node (lf 56628540153895) (lf 14227767368) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510599237843) (lf 1103489672657010736) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798647) (lf 8191264192615101841456) (lf 7986798647) (lf 7986798647)) (lf 16643981323))) (node (node (node (lf 2751668229) (lf 10469310492) (lf 2751668229) (lf 2751668229)) (node (lf 62125695639569) (lf 1008906378532274230) (lf 62125695639569) (lf 62125695639569)) (node (lf 69825364451415) (lf 7305586274501646270484) (lf 69825364451415) (lf 69825364451415)) (lf 3277083)) (node (node (lf 10403094675) (lf 123151745384488) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 1117015860944044104) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 127555698081814) (lf 131407143297191) (lf 131407143297191)) (lf 3424599)) (node (node (lf 6375596059) (lf 94564711497772) (lf 6375596059) (lf 6375596059)) (node (lf 42336231399437) (lf 9372063002007264231514) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 828759099599880230) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 9060024344)) (node (node (lf 3288670245) (lf 15704342604) (lf 3288670245) (lf 3288670245)) (node (lf 48934106488855) (lf 1103512763743715396) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521933528) (lf 127556503666756) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 139646433148939))) (node (node (node (lf 1269899) (lf 136349911810076) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880016) (lf 105558217130048) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 193520556818512) (lf 7969759133148945661972) (lf 193520556818512) (lf 193520556818512)) (lf 3326251)) (node (node (lf 954848892909928580) (lf 1035947767908483112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505150531) (lf 6711590988) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076604459) (lf 1044953870872805398) (lf 61030076604459) (lf 61030076604459)) (lf 3514795)) (node (node (lf 15101075601) (lf 9150593961442522431532) (lf 15101075601) (lf 15101075601)) (node (lf 1712209) (lf 9372063010803357253738) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 8191237165519779430438) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 10470088732)) (node (node (lf 3020251173) (lf 15435874390) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769429) (lf 828743704692031500) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114775790) (lf 1071975470918910040) (lf 17114775790) (lf 17114775790)) (lf 12885426200))))))
set_option maxRecDepth 524288 in
private def p29512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4a08ec0570239047e02b811e813301f404c411b80ae046a1ecc5ab07b10f562d583d487a316ac1e843d78b560f5a2f0c5a90bc1178e2d485e29caf01fc72b413d80fe04f2197c05b065d3a962e28ea49f230bc419541d780b2075a337c0570cdd3e3e25880329e0f03047834f718a4a161233ec0c7012b01f404a411980ae05a408c467983ce19e433e874b0de61a14319826101120b5c7b84ef59dea19e27c6c48f1ced3e2e2b78f89892e0e6a7c3c16b091a060a7c2c48d03090cc602d83309f07149c1134ecf8a8e180a34ac0cf072d1a4637986948cdb08f40ae82cf1d9e19b439d86908d7b1a6435e4f818c5619663a486589eff01d405e8207008202227a1c07f02de3d0a7bec169016d18f6125855e814718f40514f7b85b60aaa7a1c0d1016d193e30b808c8c931c84324463b814618ec39d864f1e86044a7bcc33b1eef158c1c64f7580f23c2a7b9c6a50c3d184e03d86131eb13dc609f81809edf016426c832e9e8b0b947a246698cd2028a7b6c2371d9d3dae35386b78e961ada7b4c081048602da1abc08306ad18de05186370e92187c03780051e793d9e13a80b69ecb03340c14eef81463bbc08a435981060d627b1c059048a02da7b0c33f07153d7e0ae80771ebd19c614986709ebf036c1498f0a9ea73d4c1ac4f5d806e02327adc6230cf53d661b582e51eaf0cec1914f4f9e9e028a7aac6c707193d4e01280b69ea315bc2734f4f8c763d36311806e8c8319040514f4b8be20b527a4c3cd08353d1e1e684229e8b13fc1a74f438522073a7a0c6230d953cfe31b80a29e7b06e40e14f3b8bba0aba39ac74d0e6a164279cc57b04fd3be60ed803b00d53b6e311868685a7056405480b50be21504169856105ae09fa338cef90de619c40e0800f000a3b6a77cc6270ca63be2334c66903891a4e39086929e6f15ec13e4f358de619f2799c05702e2046a350c73b0d413cc62b88e708d5f1a643574f2f82a239f230bc6170145085602582151e5b065c0d746398c72028a770c0a31dc204aa795c2470af93ca605d808900da3c9e311862e9e4b0e8c229842a9e47114c5b3467587420eda0f2c07903c9078678a81e10cea1d12790c273035d3c7e36786990c693c7633e86f30c65024e03e80c90436024a78dc81113e203cc43d4f19848a073a33ac72f0ce9186e30d86d89e2f3a3c23e4f158b5e174a789c7530dd31d3437444e38a5a138a788c47d1d1e17523a0c7430e8118fe31f80a28da71d3436945f78b72115c2fb4ec7818e3b1a3a7c7510e9e3af2322c6450e96188276fc1e701463b7c33c46778e9219da787c1930982071a786c73b0cd9188e39d86229e0f07747834f0b81463bbc08b4f09819e125c0c44f07807201aa316c74b0c593b2e76582629e0b396c3804ed58b223b5438040938096024a776c66b1dd31d2c33c46699dda19b230bc6370e9218aa309c6af0146185c32046098cd219c430486130c3e1ab477446a98c76028a307c0a30c6e18ec304860f0c3e1aa4774cee900dd3c0e17080a3064618ec780c73b0d513bfe33886f30d593bf60c981c29df70b941f083289df301ac00181129def0224130862d1deb1d2c3424ef3810602da775ceeb01453bc639d864e9ddf193c776c73b0c753bae31e84d502251a2630986889dd3001c1914ee78a72249a763c07d02a23b1a325c7490c953b2603580a31d92187a32fc7210cbd3b6676c86689dcb056c0894ee38e9219a232dc74b0cb51a963a486a49dc3196c76fc74b0c713b7605482788cdf037408c46518ca21c843374edb822601ac3258ed98e92187a76bc74b0c893b563a887329da7184c3384ed18ea61c563a68714837319c405186130c7d06c60d8801d03713b3e0c981c09d9b0984765c0a30d063b263a486369d8f0124049472d8eae159c30cc6190e59397e2d78e5e9d8b152c2ff4ec388120e2474941a1833e06842d34ec187721b642ea861b8c361d1a30ec61d0e9d3afe2d885d09d7b16bc2fb461d8c3a1cf42ea4ebb8b7a0c741f14eb98b8e16a415485e29d4b16a47524eb78b5e175275ac25d0acd3ace0cd80329d631b541dc4eaf8b7617da345c7510d153ab61d1842a9d570e841dc47378e6e164236ac7430da93aa62e185fe9d4f1b44373c7510dcd3a9627685de9d470f8c750c6d10db71d4436d4e9f85760af414681f49d3b09dc13780b6834b069412581f49d3717041fa8e99821e0f9274bc24903e93a562f985650e9e1d443934e938ba23a4623d8e8f8e821d0c37c4e8d8b760b2414a4e8b87d63a261cf83b69d0f006c01783129d0b06640cb82be9d07112c16e81849d03038407e4e7f85e20d4a73ec0dd01f939ee07e802d03691a3e3a4868e89ab1c8432844cb899613542d3419b8332066c2d3432b80b60caa73cc5dd084539de0b5846e8317115423f4185831602a40c245e58b52179273ac5a90b86178a739c48f073539c606682db04fd39be123855c86a7020c1a94e6d892a17b2735c16b030612242f64e6981060bac1a9432d80b60ba41964e678b6a10342ea45078692141a732c5d3096e398e39f87038e9a1c0a730c349085d397e2e985f51cbb1cf472dc7510e9d39662d983fb0ba9395e076813c9cab16d42ea4e5387520eac0194e5184b615a20ebc19d0492075a727c453074610a2726c3f107063932586c38507122c32726c31d0689) (ReplayFast.packedGroup 6 0x115421550cd806e01b47938722a19702bc052827ca19309240ce81d0a18f091486050c5809a025a861c079045e18fa860c19503a142fe23980a907310d3e1b982e506523dac1a750bd891a11ca85dc0d1073142e606682db04f142de27d81f4a16b16dc2fa50b3819a42c60b580b6a15f15ec1cb4da39b46090c6db474f8e9e1cf2856c49f1cc942ae1d0842aa153398c2e944bb893e12ea853c35d06b6300a852d0190a09428e2b390a18c321d1284fcc0b02462fca789cf13085542761a98522a1370aac2f15099819e031c6045097806e0d740454f1d83fa3c7284ac343067e33aa849c04f02053c760448f1d03c942460ad80db0255423e79380889f3f01147cf508d89fe14fa322c341076a1914036508b81aa036c5fa46458c8a03da844c48902aa061a7adcf5b03c9421e02981b4a10b014c0195083895a17342d34ef5845e098477a81e4a10308bc0c881f903cd41fe0b680e5023d41f6282907b83c60ae283cc6ef0eb21bb438c85310a0641de2c385f28503087c064809684f70a04055827aa0eb054c2f65073850e0ae2838ce5b0be541be24e84b6a0db0e7c1f483b8a0d71c2c38050698e0612da833c6fd0eb1419636a8754a0c7112c2f6506188960f42080c1070036040282fc5310be941761d383d0a0b7105c82650598a4a17b282bc2f10661415625a90538e0a1c5a828c5270bd940ee0288314863340ec1b343118622007c18c504f80a60c62826c447074e0f4a825c6d30e0612d42c583b6a0930c241b35047874e0f5a822c13702ad410e36a83b6a0831c64284503f83de0afa81ec5990bd940ee38986bea0731b4c22b90378dee11ea81ac45508593ac603b807b201e0e8475886eaa0671cfc2ea5031889240be09b843ea05b0e9c21e4f6784da3d9a815c5930bd940a62a68174a04f153405b417582f605d405b502583de1472811c1ef0571408636186eca03f09cc2c0501d832e07d280dc07b00f2404280cc7410e2d0d961c38364a02f3c9480ac6eb20271d042ea5011893e1422807c3a1085d40363568f011da61aa400581c2a01701ec1bb86fe9a1f01f406380b699c7013404a4cb5809e06d2658ccb102b6338a658ccb51962058c6874cb582c205740b28cb499c7057c0ae8ce2a01318b4353500786463dcc037500582d6400e06780b6a00312ac28d4fff8c7e3ff634882ce9ff700f419b83231ee601b27fccff71b7a0d046da4ff7866e0cf46db4ff5803602527f9c4371cad3e3e255855a9c7f02fc0218361011912ce2598f8e9c5f38bc1b783791c5938be71f836d1c5d3fc62f784749fdf03340a88fed809202527f5c5ab0bd93fa603e81569fcf113c2f64fe585ea0bcc2d34ee180f208e47704fe382aa02527f0c49707253f7e14980d51eda19440894fdd843e025a7eac0c91fa93b6676c81c09e73034479c4fdb85d20caa7ecc48f03113f5e01b833f06c201b4793808a9fab086c02580969fa705c408f4fd18a4a151c28f4fcf848e15c413e4f7d80ae3df22bcc5790bd93f3610e85ec9cdb03341ca83970af239b273cc4971cf13f2e0ae812a9f930a1c15f4fc78aba156c25585209f8b0b841904fc380a60c4a7e0c11b1f7f00bc1954fbd8956139a7ddc5250a413ee632c812c9eaf00dc05d8f569f6f15842794fb586c2022a7d9c03103693ec608a84d50c213ebe7d58fad818e0e5a7d5c5750bd93ea601883149f4f1bfc320861f0d5e01bc00383209f4b16a42f64fa38c96190a7d0c3e1022d3d5637f8f549f3f0ed407b4f9d827e04127cdc6f30a7d19263248610835f008c0d74679818208bc03c81fd006e19e27ccc2210bd93e5e0cd81b69dff03041a18efe9f2b0b841914f798dce10a27b0c2e906293d7e06580969ebb0ba418b4f5781123c740f34f45819e060a177c1550bd90bb617782ed0b4d3cfe0258221012d3ca60af86fe9dff158c1b8838c9df71bf423d4ef784620764741c0bd0082081c3a64e7b819e0e5233ec3a106060eda152c04902a219f214fc29f0b3e0a923a8ceff064518ee02c863a85a70df4169474d80ea3bda327c0750c9d1d2e0628f788c270dcc309474981863d823a1c07b1e891cee11e8f5e8e730dd477d473780ea3ca2399c44f1d051cbe0278e7a8e4b0db47ab472380ea3d72390c04f035d04ae03b812a811b01d404641e780f2079a096c077025904be03b812e811301d4044434d80f60d321a5c07b0695022e03a808a869f01ec1a7471d8e861cda387c7430e1d1b7e3a186de8d1b1d0c34647058e861c12360c74d0d81183639d860c8c8f1cec32346ff8e923cfa303c7490c0d1ad63a4871c8d371d2435a46578d36195a37ec6ff0df91bbe37f86ee8db31bfc36c46c58dfe1b12359c6ff0d651c6639787188e231cbc38846c38e5e1b0a358c72f0d611c1e39787068c2b1d4430a47138ea21c4a385c7510e151a6634c87248d9f1a6436746a38d321a8a379c6f30e451b9639086e48c171d2c305469f8e961a7a333c74b0ccd164639c85908c2b1ccc2c840158c2a0052308c6110029183630680148c17182c00a46078c0e00527c9c15d04720b3a772c0db1dc93c6602c8f18834b02040d24e9781023a5a740c04f1d0139ce0678e72813701f404d409780fa025a0e7c059039d0d56041835483a701640e941d180b207420eac05903a907d604081f48bbf16a42ef43d38b56)) (q (ReplayFast.packedGroup 6 0x31b48b1805b00b231d4053839b0af61e54641516380b6329a63bc48b072931b6274916322a631b23cac1dd0f2931b619d8c6c8ee31dc4034879498db31b402c8c7703b61e528b1c337067a0cec8b1848f091a32aa8bec0a722f73eac1cb51638f9a3272274c47709d13d1e3558f0109aa1aa400481149d231acc3a34e078aee13e2274ce0722c63d1c19e8e9109d145e635b866a8f3308f433844e99e8e0cf48bd91630eca029c02c802309d20e6c6c48cb51aa2076c3cc515580b2362411881db0162029c0c18189027e054416b8e8318ad13a67a3833d09d245ec8b1876500b2008c65a879922aa076c0ef8d890af6358a8aacd1f1aa207742bd8d2e9e8f1d948aa84e922c61d94053805b00b238c46c1839b0af645e46de44e9a2c613a402d91531c6913a68b180a7066e13a41ca8e2289d30cf43b2917b1e8e029c8b183951c891396274859b09c945ee8b180a700b645ec1ca8ca0a2f307748bc517ba2c60cf48a9917b18db4454636517b80b231dc0ed876522f31e64748ce910bad45de6ef83371bd545ce6f29171866e37628b3c025002e0c5a8b2c5d70c363a2a8b1c33f06860cec3b2805b08421f3470951618b5e17ca8acc1db0ebd4556204840b0ef913de25f84f69ff70f0420c4e078eca108266ec0250eed1f66172834a8fa7111c2f647cd804a005c18a47cb8dfa11f23bbc52506a91dae0098005200d1d96058876522c11da62e185e08ecb1d943b487650ee21dac3bb47c3893a12d23bdc33f19c91dae1c1876a8ecb1d9402c80570ef6177414f87c28f93016c19d833f19291f0e3b2877b0bba1ddc3ec87c306760cfc02d805719aa375409083cd19151f0e3b287d90ef617743bb85a90162015c00b80230f9a1f0c3e5810f19ba11bc22385ed0f920e1c3e98577036a45523ecc41b0ec91e3e19d833f1ba91e2e2e382a90bc11dee3bb87a70ef60cec02d805700d24594679477b8eee17848b8833b22cd1d963b287690ef6458c3ec8059002e008c8b981b50f16347c16d81df1ac51e2e0ed81dd05b634ba3bdc78f0ecb1f643bb91631d72016c02c8057067633c46c187651c0e01a4149878a8ecb1dec75287648ef71dc41c4877a996f0f7c65b4d6185c23fea68ecd1d03be35827e6cedb04c51dde3bb91629b5707740928c688eef36ac7e6805900ae005c01182a90eee1f6466481b51a3e0b6c6b181df22b11dde3bb87d9a2ee45e43ec840b0f9545e61fa83f90f9945de3b8876907e21dba8b8c0b122e11dde6d58fcd22a6015c67d82a9002e008c8ac81db036a354234fc69f06191d963af87770ec93e3e2738f8f09d145d6091876ea2e702c402b9175024645cc66e5175816237ec8b9c5e322e3170c239516f838e194408b516d8042005c081516b824233628b4c3cb0bd9324666e8121192141c683886f4a2cf016c6f44fcd9b56177402b916305523f348a9915919f9459615491589f9b36ac2ee80170046454c0da8fcc8eef06fc3bb5163816245860538188a2bf15cc754515d841e09e28adc4490bd9455e14382a69f9b01646c681db1aa536ae8ab85a9014e3f341ca8daaa2ab1e3c8a5d15122a936ae05880a71b560622790c7770ed20c743b74dab80b235bc02b8cd9002e008c8a5915903ba076c6d58f211a713f3605980b1014e016402b839b1bea33646b7846f2296111c8ac81dd03b636ac69c8fcd04f945663af8793021e1e2a8abc05b00b2009400b8023062e06d48a98de51ade376469c833703b61e3a8aac0591abe077c68d5153814e0e528a8c1dd03b634aa8a7c1dd0ebd445600b8023036940de88a9036a29b1b6c37a50f5814e43d28a5c05900ae0a7a8a4c43306a5182630481c2a28f0a1c15d514582da046a8a1c2e1066a0c828a0c23f038544fe22783d09e9b0e2c7a686caa27b007c012802b0062394c1ea513b86d60d6c1a5830d0d421ae289cc4d9218144de2e585fea26b06840e75133869a14f437986ba9e3b07f4899812b0006003c78e51338cc2197c79a863103ca00140445131884e04ba7a5c16504823d2a78ec22f1e392d2e0ad80db022d2d160b1863e966308dc0e345138a260be617c83548a0f16cc2d685071662299623286008a0f16cc2c485ad0b6a16c45a28a650bfe14b42a7828716960ae415d81e302522c0c7308507225f1c64376512d82360a9a895c80d10ee03cc4f6512980b2074401480b6a24f1cfc38184b4a24b170c754856b0bbd448e2e485fca2430c1c88fc49f096944762e58600a2370c1425a511788aa445c2c585892233140c76885f2a22f115483c910ca22b0ff4889c307209544463628708a21f127c82ad0550a05443622a8428a21714bc2528502a213013404d510784a2159a6f6cde1066e37b2882cd69066e35aa881cd5d1ada13fc6bb51018e0a1caa87fc1bf1ae943f6228847ea1f71b6c1f24ec58b923b12619c207186543e60d584bc983b0e142b24c19a1f230741ad8c18a1f30d741af8ce8a1ef17142f050f58ade0e6a879c3090b231644878c6d9076d43be03e8027003201fc876c10302ad43ae03e8019010200a486a50e980fa020413990d2a1cf1504379863ea1cb06ac871c49f096d43861a48428a1bf020c03f844721b143762e0810f07de03cc1f28ea10771436e1a48508a1b30e9c22150d78992169a86ac1b50451434e2948226a1a3006401481b4a19f) (ReplayFast.packedGroup 6 0x35bc77c91151a711db61e78039004601ac3b68775222a452a3bac0a7215d1db601183e3079e029c02d80591aea3c1c6d783970ae61394790402380b6008c3e6917680471f34011476787c21dba3b0c16307c20452011c3e306760cdc19e8ddb1bb2125c1f1833700b235a419d8dd90c4e1a2430f86b51dc602cc053805b00460e6c87a85610af637b46d4837b098208d40ee82631dfa14f40fb90b71b310f8e053805b07c61d843e6878f190637923b0c3cf00ae016c1f18cd5024245646f39153091e46746f443e38f9a016c1f18e3b19fe31d21f1c05b194a31342ee842100b632946268be5092617b402d83cf194a313424985dd01e20f8c0be841f016200841eb85a5074e04f415d43e380b60f3c6528c4d092617743bd81210efa03541f3803901e202c40538181027e1d9c2eb873d0ec21b6c3b680f707ae190c1ce876f0c9616cc1f1816302260a4479d47618bae1cfc381877505861d823bac5270eea44843bc477b80b6015c3bd8cee994b029c8b19153092a016c2f685ab1cf23bda63ace17067e38d2626cc4d06860d047084c4d9c260cfc71841af83b634b200bc017035d2ec603c81930c152e4e01f814101ed1c86012801708960c4a27bc5771ce113a68508564879f13a402d8059194a0f3c19f84f71ad631d46c08bb11b0a1774626917c89ef329427484f70e423394248805b230a2e4c2f64ce5a2a61c8627b83cf067e32943e684e900b632845f28720989b008400b83cb01fe113421147218042005c8b4810289ef0f3c19f8ca500b6008c6268ce509ee064c0c78d4d230236943908d469a9b016c00b80231b4e353410b81b699cb016c6509181194d31361e7833f0f9a029c02d917322c645da27bc3cf067e3294274805b09ee33fc71a44f789d20f3c19f8ca500b6177470391811b76077427b84f88cf3081c04644f7816602c4053805b002e008c2ba85250a5215ac66e81f5012e38b471b8da50cf2313a1e7cca50f9a13a41e7805b00ae375464a8bd519ca058c7488e1101860dbc70b85dd22aa124c2f68d9f00b601646bd8e071b6a07741188c4d1c1e13dc0e14d9f80b601646bd80230326063c6cf8d430e43085c3904c4d80b601646bd82311e1a3b4c35490c300ea367c62682191d8d383e02d80591af602cc05880a7002e008c2bb85250a5215ac66e8db503ea025c70c8e0f1b3e31340c9867989fe19e28aac05b1c2e17742104e91a2a6125c2744e398e8a175a652c33b066e1f3427483cf014e015c6528e3923063a442ee841f079645543b783e122e9455627487cd066e0cec6528e391d22177420f83cb2306029c02b915522eb45ec674515580d2464c1e74e9186761f3427480a700b6320c8b94e39993233fe24b9152994b0cec19b87cd09d2029c7118c83892e0e5262fc14b01291f2629984c28f2714cc16490b48ebb3a441a244e989d2009401080170eba113422583130f9204143c94b9f8b6617523e4c021002e041402d833d068232523aed1530eb91e4e02d8ca3066e326a3aec4e923321d7405880a702a6060a3aec021002e113422580fe89d30f3c274875d2332016c02b8b9f19061f241a18cef1b760f743c947c980b6320c22880231b7a32d43e4849919492e7e2288023067a0cec6e08cb51aa212648aa475d814e015c3ae8337067a46545cf917b19fd2e7e1e7875d09d20cdc19e8b9f07c21f343c98ff6973f01643e68d7c8ebb016c02c875d1b060d043e68d7a8ebb029c02d80570eba2e7c8bd8cf28ebb13a402d875d0f9a3fe23aec1dd079e317c02d8be30bda1f3471c85751c75000e1bc816307c21d7406081dd04621bfc777861f000601aa3c9c1dd0f25317e1ee879289d313a462f8337067a1f3464d4c5f879e016c02b8c5f22ea328a8cec3dd0edd466e16d8f38a333016c8cc8ca3068632828ccc33d232f0cec655519387c21e4a274c3cf09d2016c02b91931bce33548bac3dd22e9464e19b833d0f9a376a8acd159067a0cec6f951599bce0d0c6f244e989d20f3a71dce17068238ea274d18309d13bde5f1834117a939b619b833d1c4d2f965f0833f17a913a622884e88ee31dc43cac33d06763912274c0b1014e0b6c0c48e6d09310f3e3ca84e91dee2f9419d8337067a0f3c8ac4487814e42bc71343cf879e38942438e1ea2b32f9477b8337067a46548c99158a32b46245ed5193867a0cdc05387cd22f6389a8acc33d066e0cec0128017062a387a5f2c7951dee016c02b802317ca320c8c9834319de32d409191591a8d464e02d8025002e38c419f83151c252f9677b84e90f2a123c5f24e39814e0e5a5f2c0a700b638e45f283410686385471e8e33079e45ea3a7c74f1e2946461038ecaa31f14a42f6518d8b86177a8c5c54f0bfd462601280170b560c5a1e7c025002e0f3c18951878166029c13f51838042005c8c151858042005c7f58102a30716ac081516d826e451a77bc4e90f2a016c77b833f066e45b42d5844b23061234719518380b6122c8be8e3ca303029c8b1c575072d3bde3ca84e9091a458c19d8ef722ff125c710516380b6385477bc3cd22cd329605880a700b6060c0c4813f02a20b5c77b8c509907016c02c8d8318db0d0c6c047c99a920d0c6a347719c6a0d0c71d44e989d21dc23cacc6d00b61e5465087cd0f911e5602d8c6d1726329405391630f2a121c8bd479589d2))) (q (q (ReplayFast.packedGroup 6 0x456480887170daa47e48d49168a3f347e416289a723ee26aa8fcc86d10e247de1848e88a0870d1c8c281e322a6470c8a791f7058a269c4d89043135547de436887710e2410e1849011073e0fb482151f590da21dc8d2c309234947ce1de814506cd47c61439082a3df0bc41aa51ed8b4a0aea8c2c449026e461270cce190c0147ae2d785b716e547a62e284eaa3cf020c72983d107a60bac07c8032a3cb205c73389a2a3c7102420688269d87114c7614b2d88ae2cb28eec01f05d647728f0c5af2025477e38b8705223d47761eb91db81be03f2200c40107d221328ecc2b517451c9e3898726a3af16ec16485f4a3ab16d42e95041945228f48208a1ea3a700bc00f8102a3a3161c2e851cf8b9618128e6c6d90e11472e2e484eaa02b40548d551c990f20b144d94b95972a1d528e3c16d01ca04f28e2c0cf0735470e43f82c5137147060949146a08341048d551bf8e7e175a8dec129057546ee38a91b98e5215928dbc3890ac946d62db85330be546c63c591b0a36741bc2b381d9098946c60e784e4a35f17142704ae98a6214e457451ad8a6214e451751ab874244328d4d14b234f0fac4fd5053893e414c8904ea78742403c75383b6a34b127c82984b4966f117c59b51a3860e4686825873e8deb03147aa448189021b9c37a519f803e06d2820c49f20821bb28cec0b503113a3e74785d6a0a7414c28444c3863a130a285c4a50a72142a7a8c45708f918f67a8863ca3333adc8cac5d1232716cc5035189860e3a2a573cae715d9461621f85970bd9460e43e82c5136d2e6644082c513752e563a08f1497232e545c885f11731460638e8716a16b14cc85a517f82ce06028bec167016d45ee8158600a2eb1cfc75b47a780061e9a8b9d053096d45ae2d78e64a2d321ac16289a4a2cf090c13f5163a0661b4c38a83b70b1614228acc9b122ab0b1443b515390de0b144d4514f90f60b144da514b87fa0fa44e051458c0618042e4876aa283170c3005043a0861c5a89dc24b0ab544ce2d785b5134544c675b8e551345406680c85088f470ffc20088148eff1dfc16287a29e9b030c7a6512786ee44ca78ec2331e39445e02983149dc30574770474d817a1d3288ac5e721a91f262db87c89fbf0b8c89d42d584720b52736c1611fbd1d2e1b8874a8c27030c3094187819a061a63ac37f18e91dd629387749727035c5c94679808219e271dce6d1c7543d62989116a1bb057c8984fb5817e3ed285ec0d1215d42260b59088a16f0e7c86e508f82d642f279bc0d11e6d3f5e05f8fd6a05f08e40f2474386e61d0a787c23b1e1d1cde01b87369d2311247484e11888e38426d4c19f1b5133961b58ce48efb05bc3be40b382de02ca798c2471e613fde0b4811a9fc703948a24fdd85923aba79dc0cb1fb93c860638fe28e4702ec391476d899a1db228ac16f1fe5069628a81a49e0f144410c8efd9c623b1c04b4ef986ae0d541d382eb07ad3bde1aa82f7205d3b1e00f83549d2f13043044e91826e110273cc5eb1c6f04dc21f85a5057d38c605581f500620d52716c24b016d38961c3847a9c33167c15c4e11826e34723c4c195039d0c6614382a0841b38443dd820d0f121ea403d80750a4e1ecc3dc87ab060a0c6480d47898f3609643c44e13a02a393a708c07b00ea14943dc87ab0f66406c38d86c51c220d9a707c6c50e611a062ce85de841b1e2470787b90a4e08343cd87b30f561a040d587051c2212f2707ce0f0e2e1c143d987ab093e12d4708c3050f51083603a80790a4e1e6c3d981ab0419383e80d87b29c0f06ac8374ded848a07526ddc02d003606d26dac01b005e0c526d4c29703a5061e16d81869b4f06540e94da58ad242842eb432585c20c926cfc0cb01311dae12585170ab118263b586089663064c5984d99809e04126c2c30909753606163892c9af7112c1e94c75867631d2575cae715d614bc5784ae78a6614c45734795806e1e526a6c18f047a070268ec3a7087d33b62d382ed19d312bc019461d8b5e1872672c2e306b60d2a652c4d106612e7628b83548f9b067474b47958176423c03541af9a3a07740d7477d887211c23bdc85f10ca06ac43b4779889a463a3bac1ef04491dbe29985f50eaa1a3438782950b1a13123b6c59b0b2a16840d08767848a07423b2c3ef07ea0fec593475f85c20db41b080431c7e193c317810d1e020c821f1c5b1093a449c2e943cf89824502001c3cf00060f8c02b833d066e1f3467543cf80061d7c1f19153079d1d7e00183e30ebe0cdc3b2849100ae029c2f687cd22c633b23b2c05723122e723afc3e300060f3e3e68057066e0cec674400387c6000c3e6833706760f3c246876522fd0f3e00183e3079e04843af4765879e04843b383e28ebf10843b387648c3b18742f947218bba13e227bc48b090f109423740b3887204f2058c1e51e6a430a011c57b09f1000e05883e306760cf419b80031c3e1c843ca9195079e008c059848709ee3702243c0591b1204848a740038f9a02c424783cf02420f8c19b833d00b235f4712848700063fda058c0a7072a0f8c19d833d066e387c1e780f101621d7c1f08e4308de41348b3475f879e04843b744f789ee17b2033c59d0b4a0a9a011c3cf0046048403383e300ae0cf466d4067879e008c1f18057067633fc8b540238046019c3af402387c60cec02c80230eda) (ReplayFast.packedGroup 6 0x4a2648f82c313554a1e507845314014a169418a1508a6281a941c45708aa27e2274c38509d1404e1a49012a503227c1618888a4ff49d4935527d92560b0c4db527b85760af40409266a4f311442854ec38b663b0a93bc07f01020af267bc10f19ed49d6206927387e610244115271814a02b40c4526fa4ce00cc936c133057549a68a3813324d149ae93583fb081e2b32935c82507ee2122934d14724ae04c408d5267851a0a3c0194fe980fe3fa2521c5b50b66290a74fc2bd057602042cf8e9e8a17142c3005265821e498e1a48cf89ca30e24728526182ae031c0c4525f848607d292ec16f248d3a7e74f82bd24b7092c2ff52598b6616d452f5257850e172c91a82a6a4ab0ae40d285a6a4a70bac1aa52518a62458287ac34921e9120622984811c9d2bb61c3838315d925561c18954a0fb129429c907ca49f1034204882aa49b14cc74a512d850e44b2925c1291cc1428e8518f14a4930cac2735247816a3a7a922c5c7050e490e15c82bb0f9a04c4099912ca48300cc1468ceca47f0c743e4523d8dd61b7c74d51dd8dbe1baa8a2d1451c3129ee2d785b514f5404e8099034804b00941ab4b2d88aa2cb2012c025088e38441d3843f23ba0d5291dc2c90bed46c674d8814937346c44dc523988be115459d5237a422249a91ac7cd057148ce1c1847a966b117c59a52318b460ae26c0cd8110fd48be17e921aa45b06ac45b522b9cc61742914c447074e0f4482682eb2075489e0d588aaa44b16ac29487d2a447111c1d3922180a6013c1eb50358dd646f481a521f8b520a1c2e385a6a43b0e8c4b4501f8a52407a90dd0a9223d384e1f98e12a35346a47689216a3ff47fc4945219860e4484878d0f10e113bf61cf8b328c7b3bf431e4025804a0d5a4d9c9b30586249a55dc309060e2aea8d2c759242d26be8d289aea42f14e42db85f2a42b0c248255213893e3adc39f87030e2a12dc0ff9010a41b06ac732520b86121c6e38d86d7076d46c6161892ca34b0b0c4915175935a41561618920a02b24bc16189ba9cf3101c4054e3187fe16bc80a8a0a840703cc40b4025804a14a473c820319bb2474163886e8407009410185eb2416337429480830c0638642a68e31016d21ee0f19010840700942948e79040621ec29491b09dcf078c83946d98db21c2217cc28720e6171c15487cd0541080e01285291cf20d1c17c920f1dce0c241059011040607fc8ba420b8612082a773c2c710d912be16189a685f300942948e7923de0d1c492891b125e0be4432849f06120a44773920d20aa24b475283e70fde03cc1de86d70d861c641b1850306fe14b48d2858309ca12bc78c5055804a14a4492849f0a52249448d830920a93b1e22b85f29cf317ac7638e78a4230b1c43c520f858e21da17cc5290bce0d1c492891b125e245424f8309050e3b9c2e6920d05f2144c1aa82f70b4d483618484ed125a415648c840322f50be62e691ef05f21382773c529124a127c7739054a41704e421f859d0c014826385873ca40f12742d88e64a40b0ffc50c44c3894a14e4261520383562292795cf2b0b09480621d85a684f3033413c80b5030147fe16189b4a3fb0b0c48c51f5858624928f9c24b05713b9e773892ea1ab170c2fe463d90ca0b0c43440258c7a009238dc707223d1b162d885d2804b1b1471b90d510de4354012871aa1ab1b1471b802521aa21941a3887b10da21dc184849f23ea444625a8203222138de2248e36a1ab009486a91b0a353129429c8502a1ab1b1486a84330579469629685392352249a86ad0d5004a3e946c050ed81a209e286ac02521da111486a849f1f660c24163892f12460ffc8bd50ed8d8a17b42cc82b8a1ab0b1c4924fb3858e246a77ec2c521a93b1e7d98ec71dfa43b2362c6c5234a00947d98ec71dfa21bc22490ed826e43b28d2c0250d8a1c6e163891c8d8b00940f18347234a461443d918510da219443b83092022082e38b871b0e0a1b146c2820b06cd469601281e3068e46948d8c2c7125146961638925234a246a86ac2c7122d3ece01783548803012c04a4025810646142008fb31f4a10cc15f828d21aa0d54012801f1ece06d411250d581520d5400f809521a93ece8d8918508023ecc8a951b1880238648d8918508023ecc8a751b1a30a47cc43f91b107da21c28f9c4011f660b144dc91f307da26aa7d9c273044a089c1aa804b1f6546c643b8881236221b28f9c9bb1362269c8d8c49f061245ee25a8e631d6d1b6636c83bca2eb3614888d11106cd458e8259174a0a721b416289a6a08711142f64401880218f68bd86010866142e2cf82ba8803410c2858401068e078c4f890110e2e1c1424f89d3223626fa200d1850c7a21ec51b89df0612458c51a8fa5088a286c2008a1b13be28dc43d834720a61bdc23e84571401458e18485af22c60fb45005163868e40cc829c6c10da647ca31ec27303c60d1c80887170e361c14362863d061236141b381a7010a08aa31ec1e3068e414c4de450b868e410c13981ed03d247bc4ed89ed1456458c5148fa5088a285c2858a2309da17148d8878b0b0a144c0e7863c8a1728940f185390a1616dc38c87570be6115c4fe5163945628940f183470b5e271c201830322c547ee88f8309134d46be18483e2a35313b48d7504383c646141a3915320863e9422291a8a3f30e0c1b151a9a29e)) (q (ReplayFast.packedGroup 6 0x495c53492ed14c1495e2da8a0b202e27f2913c01513d9477e00a91818d3a28a28b9c34913c538e63838e38a22307e498a420b8612082c8888508a0db45cc39487030e2a438c765c1ff2629398e8ef93148f47398c2eb464988a214b430240b1845e02c2088c0c50ac608d47654015802a27ec0889269002a0a141f692591436248c180d22725e50a1634e8a1e822327ac00ad25702220ffc9348e9f026e04a49468015140227e424f83a120661ba438a873508560a0c22882b90c0603660f1852d0a0900561ff9017141e265424f839f07fe1ec472a873f0da61c5439a906d076e0a0c14280d906120c0418582b9002a078c35e85050a120ddc1a54111a4ae49a474f813702521a7409f8a0514261efc51a89a10f460e7c2298f25093e1704977930323021bac180830b02221b5438e864920d9495e74f813702524c644f489e70746114c2d983f31e4a460437581090e82495c95b53198d3a27d2989c5c10b214c160d592f38ba2398e73190e29d373a6c36d873ca5df170408792eea4c7170493152ef88a64602962c30507c54a4e2e284ed0bc1498e0879180a4bb15348eec179016d36168e68d84a3530c6c2704ab986122ae28c0d1dd08552ae61838ab89ef33de43804cf98b824bba34ec69d142e1a7467c8a1aa06f117c2154ed1850e48d418c4cf9a3021a7481b925d08da28845048ed1004a0be44ec8349263e33e2768c2f91412248c4fd8a1d2352117c29881ff1da2498a8d4c9fb143a4c5c22f91a8a4cb11bc8a04f5381063d4a931c99714424ae450e5181826e3a7c9624ed19da24c5281bc69d135d29761fe90368d671acc384469d8d3a4c1452e8a2b26262cb450582f913fa28944cc880d07463a6c36e86e9221a0d244ed4d4f826e0aea52ec69d05f24c14989846d14ba4bcc6a782f9263e11545008929133a204408781b1116206ac6604d4f85f24bcc17c931f08aa353c9498025230206ac48f891b122a49943f75181914646049314d4f85f24c7c22a9319004a06c46a7932106922752990ccc11a9e0d244c7810f10054c7e83f8119051e0aea979ca37140e27941d1834925ba4bca949d2930a624c7649581ab11654a4e98b84550be61d4c3aa87150dbe4c540ff891f122a4a4c3f7531988aa0be498b81b1198246a4501899f021e204a8d4c5310be63c1487151818fda227408788a6a0ab48b44974a5da60a4c4c2368a152506283c52e8a111242415450692170ea61c0c83bce071151415649084ed036222a40d58d5694bb2854941853114ba1d5c30c91b71385297695c8a5c9377460498a49b5a0ee141234ed301260a1a744da89bb095e4c6422a82c323fe4a2493e83492352393c49386e91d4a1bdc1f3847c937726ec4d391ff2512127c1a485b90746393c37586ed0e3a1c64141907b0a1126d698991748d3b4c1498989b50d3a415298dc58908551a76161869d12514156982931320aa26d64d6869d136917e639487530ace0b642fc5173893e159c0fd820522e64c52535c121199d2976535924514b929ae2dc85f30a6249145355319858624ba838c5b90a6241c423e53178b7216ec4c95315893e1412989d305258b4b1459dc13720622cec239531183561fb2987d1010ad140de1c49036a5ef0a3497b530d894a16fc297930b837e13128eed1dd07c94c268978502a60f00c41d853059d3e04dc92e5303a59642aa86cc44f026e4362980d1f513614bfe1cf871a9d4f0c1c4de487b86920c2433a8ea70dae04a438c887b057d2a6e2e1909a92d72a6c161896aa47b0e8c229923d1e494bf67f28330a5f70c2433a92f9a39a12f297bcea9049607d267cca21132e27ec405810f08be33e297ac38506c54bce503881713464a1474d52f1849a44d2977c39f0b210fc61f88ac107ea20828d3d1a7159a0fbc41252ed8b66405a975c52d08a24352974c24b25c9369612e8da4a5cf04c423752e588de180a971c0e902314b26964847aa5c325841618a8ea5bf17242ff52dda3ba393a96dc40d25ad40e62b390390e514b6612c8566a5af0e1c96ac2591b494b4e29890a2a5a33b5c35350398e2a41f21f8c3f1081620fa745c3fd20723a2a967c41b0bc94b3600e802d020525561c38954a5971bac36a8674a5931bf439852c788364632962c13723d92b161c3838315894ad695a92c3809a055a960c3a308a63a6a95fc53123ad4af61aa801f02064ad28d2c6ef23494aee1008366918f096c12c88c6a57314c42dd85f2a4f30c0c7454649850a192407a469da02a43d425741e58322183433d81e48c0f181c34e830e885f10a493c842ea56f39544c8529186924a4473046118256197c30852b582ae031c04b52b387423982958c387255f14c42b252ad8742433a73cc3ff1cf1429685285d2a557096485152a9851a0ae23b7c5bb0edd491e9238a96a54f2474952c2c313514a8e4e78a1f07fa27d2923c40915012cee0569246964f499c15c4765964e1e8c93a88470eca2c82593cb271cf22cea593cb1d164e0fdc56152a180fe0aea59dcadf07d62cea94fc5af0b6a16c453c529d82360a7a94dc387071226f294cca3708aa283a94bca1307e627e292ec5c30c0211bc056925ca52b0b0c48a5287940220444ce928725270e8c74d44af895e246a948c42924f304a493c528fa4fe287c50283f510294a362da85b313254a2e48c82c31349) (ReplayFast.packedGroup 6 0x12ec42285a50b3e0a3414383d301f6426c0db82af1a761ef421591e71be2213451a83491425213609b8442908b26e400a84bb041621146bd859d248a426a422c149057520ae1aa844285f70bec933442b885625922c8c49f0a0512ee00a820b082e26e2105c2f90415102e22f840a85f305f400a420ba3fe4a9c105828705060be425d849f105612bc18482c3124224541d085b50b2120ae4d6898b134e0e842da90f28e6b043c66d420ba3fe4a9c6a7820b124221ec48d420b85860be410590150b5e1754896873e8e3b172c921471ba0f64c52205c3a31d310be600a82f9081605f44dc46ef86121cd236ecf812121140615585e0881700540be91ff002a11347d2852b0622102c25d82870506127c95391750742140498b85910c2b0c24753450193ca281c4d18309262512ee14785a5002a113409b92bd0885102e14382830b4a005497b84bb06ae102c4ef8a0113e22674184839f0b82164424e8ec51459102e2d284bb050e0a0c24f840b0a020e849058ea70e3514064fc89950a0233e2205c49f13a6279c4c8891d13d226fc2e0834907460c1430a8da10e021afc20544bb88ca40c2215c1ab11cd102e95d84ba876f1c0c8dc42f988160be42158d4f0dba2d3458b8b7f16ba0e7c184845f076e1b443738e9a8dbb278c43d8a128857102c4fa82f98dde0be415d8129026e211438e83a10dba2aec51b882b0cea1b44373842b08be213403488f68dbb21ec4f289d50742117c36e471d8e3a279c4fb845f074625a421586eb0e0a12ec901891c92d3274c18289be908b27a44228a0e926b17746a2484593f2140497f46ef857604a409b86ef141e25ac51b8845154a0b0c4b848458742117c21586eb0daa19d418492e08e3b211459546ef857604dc8ba86ef126a2a5416189688ddf0aec094871d0dde24d643d84ae8ddf491422f83a3135210ac37787591fba0b0c49a471d8e3a21ec54982c312cd26d635b86c890572b445288a1b1055211658f8a5b136a211250dc45f24c526d622f89298746498a466c5b908be0e8c78985f290bb04c415d4735860e2af236ec42b0dd61b5433a83071492498c40f469d860a43e2280c3090a0118462a685fe881700540be820b84161844494840b123a21ec90c894a8c23184434e83a107462c7a34ec9f115760edc16186d7119a1c1c87c46118c220e841d182c315291846952887b0586486453f420b841645d2280c307156d13f681485fc88170e8490e43b987420e8c590430ba4b60ae2180c44d08ca3bdc7484285889e0f4a00ac015142e005451283010b3e0a0c2d28285002a2cec75f91e3141628ac4fe85af165a17541d1873f0e7a1ba438a87351cb6393c28084fd13690c066a78285002a478c5058e6713f90a168c08015802a286c1808285002a49aa180c30b050a0054491830114410a1634e8a1f002b1a7436e8015249e21742058aee802b1b7434e8a35061628dc00a929923c1005614286dd061628dc34e8a35002a113c2d2813708860d1c75b873f0d82272c4ef830523f10c2e142859f1d7e082e09b8e9e802b1b74105801507fe27c200ac285050e082c36e801514f60a0c09f87b9146e27c48d88a0f25320e84898873f0e7a1b4c37487352096396c1dc92ad0942128c1858ebd01ae057430851b1850a1b741058015146e1694818845123c146964e8911b13c91b7614285a51676167c75f9285050e1b7494692751e2141b6281912f08591b7634e828505060a1c24f85a516761b7275fce9f25ce180236ec9a1140a1704509845307461cd436e91b0967704dc74f8b3a99d312b467443018b5e0c024b6c45f1d7d0a16142869d251d0a164b68285143540662288602850b0a144b6892313f616cc180428592da0a1280bcb9524a128f620683f30fe925b651e927512d9404e298906c9df70e8475fc73f0dd23a6e8de842a92db28f477d896d140216cc2ea8a01084a1cfc39e86e90db63c948e0928692db25b477d8a3d123e399e2d98e6692db3bec51e896d0b5e4c1480988a292db3bec51e896d228e04a49349173140d25b677d8a3d251a25b44c98e67a34a0aea4b6ca3d251a127c77d8e671d360aec4b6812905723b1480b81e313aa27fc1a490191d7d3a6e503881723ca0e8c74d496d92da113c2d5852b0bd9399e212845108a64a144038e670c060ae439f852d03c61c5498a496d9df628f44b6845523c316bc78851df893e48328d2c129202d45ee16187fea25b26a438191faa0ef04a48b94e399c7212da77dca3d0d3a353c94b9077250a2854507849f1242275c9098eb722f61d1c1ad8efaa0ef283c4909269057226540f18e550e7e1c0c38a93150a5a17fc2e49077141917de2fb91e10ea943ee87d873c947b477c34e926d244e49a483991470f9a04a4098912d0b9a28f422a8a35140a28c48d28f24a44f477c34e82bb02522684502923d1029477e34e8d4f14253b462e58ed0a2e70fcc976504180a63e5a550c349206925b6105801512da28dc49783ff245a1e8a4b6c01513ed1c7655082c312d9082e8c0869d143e1a744969319002a410414382830b4a1a7451e869d146a268424f85bb0416284c1d084550e3a1bac8b9842884171a7451a849f026e112422183470416278a820d3190d3a00546a78a350d3a284c15c81e322e6410200ac015142e477c00a8e9f025204dc913926907fe)))) (q (q (q (ReplayFast.packedGroup 6 0x4d869b08beca6c716a42d5841ea6c30cec5f3535f887239da9aec8ab142e06ac4914e0f9c1e0da29adc6a50dc5213e2d589ea907f04942d4883f109d37864028403100120fe2d58de1107d4d66296902490670c1441953579ee6489a76aced50969070e11881c280d7187c035535588ee0e629a9c0c321e53d762d58f5ca6a31734153506d869241b29a7c52709561472985c5bf26154d362a38ea8a69735d466f82931ba54296252852f21494d260b38f64a68f05ac0b3850a9d7b450475e8ea8a4d30adc28a9254a21714bc934910aa68b09448ce4fe78b563f9a4cac9951c3d3ea682590329a8f0cf46a344e3803a3ea20ddc1bb09c54d0e2a79136a61f4c3c25e51638606458a9a0c16f057535966b281dd03b634c26b2cd2303be359299fc19519691f4e2d587d2a67b11548b04e7d80a239f27bcc3a1093e0c2425a83491ef14cee890840324554ce602883d09d473a241cf8ea2a1c30e8c8705201a4020afa692c52703de0af415c85a301d602cc2904667895634920d6c66b0cce06b299bc0df01c610fa99ac44f07ad4cce2a29000a663020412590029d2f0dec74b532f817601ba98dc4551cb61b9c98d85f2a65b033c24c532b882e177a7dec55b1f7a1572994c1ab145142868508568a64f26640d589148fa313fc3e8532583aa074414e81a0a64700b407e532180560c5298cc0db02294c5e2258feaa627036c096417182e24c1606e811a994f32bc1f08ca6a607109409e4edb9db6098297fc5cf09f14bf6068839688230f7c20852f7806e01b2979c0e9023d4bbe0b8811c9deb06440fc8ef4a5db01e411781f91d991a8e3518634a5cf149c50052e19016201c22b881685f70bec15c52cb833a09240e752bd8b8a075405a811ca57705a493050b5801a004c79e472d8a6642d412e872ca56f0df41b8847aa55b14a411245358a6a116c2f952a581ba046294cc24d03a93f360608fcd00dd4a5e229847c8c37186c5cf528786d60e322fbc3f30bed0ef607983bc8de311247d2446388c604b432d86f0a4db0e141828565220212d28c0d181214549ae298921b0b2249a61ad85649fff05941b78ffea4c71c443ab475d8eba174292dc2bd02ce400a8cec49f0e0e1c648ce84b6a37746ec281525980a62d3292bc4c11bd5493e0b3807f20053dde0628f76a48f06840e94787810201f41118786a48b136419652439b520cc497e8031053a074a8a1c379228548e61b683df228548b60408249016d489e1b982e50641487607280b28c8b00e43224fa182c63e82909c517227548360658095003e0d4a901c5470afd47ee2a3851c9a3b111c68e51f99ae20a4c6e851e7818201ba8f2c4ab2049478e2cf8d4ea3c30d1c28d51bda31e005287dd0fb173d46e619b8e22a367172c1584f1187fe3c4277dc4551df546c62b390a1a142174a8d5c28720454696381871520de467698a81a703c608928ccc52904e615fa8c0c25105b91d4e24e87530eaa1d5c381870f0c3246ca8a8d025226307bc91850258a4e4092896c0c50161449e26f8a9e85ab057416a4d258a4a3492426c449109919e605e8678a113031c8444135889204d282ec44720b936ae06e8ff685a70904169475183b636aa1e7c4c10ea20f3a879c33f007a01b2814c27104d602da7dac41f17993e067438a0e9e3b1c0c25e4f138b9215542ff4efd834e078c1114ef780a20c4a76ec5ff04960c2c15e80eb02793afe2ff86011d7b0b7474dc2472165323e647812119b53a6622a8eae9d2b02ac2ad4e8d80fe020c22140ef8b3a167c0774e67817a3c726f0c4070806208a26ec4dd0b4d2d56055919c951348e45448b548b0702ac1ca85829b434b2c8d54d9391520d244514d45914a228418188a29a4b151428e4c339b2630cc6924cf99b9a37742f88de0969b020c5a6479583be1e521d7cf9109c904d609a83ae972b090c123851c96ff02a41ca4b6b816a3b725aec0431f6929ee0558a7a969b0bac0194b3b8a7e1a6434b4b3381aa0452591c27304552c8627f81e685ef0bdc1a942fb8b4a168c17d4b179b5a07746b84aef815211d21dcc3b91dfa2c8a569c3950b090a262e682890b4d2b4627f91269437286c8a88d1a955303a42d3428985122aa255dc04d1ebd2ade055855e9437077c50d4aa9851600ca552c55f0b052a7e12681d0952b2a54410840d15852a5620383ff10492a4e1c184829513115c5994a7b872a160252dcdaf146f07746ba4a35889e394c01980f907a528b65168a89153e0ff45544a2da48e100c1ff8a8487e3452c1f84a2588a6214250dd1511abd283e0288102940311347d249f981c2038c2d349f18a4e3e924efc28b054126e60b58472935b0ad4150499d837e3a324cac5dd1bb1242648481bf16d50ebe1d7843e92e3091c13f496b93c20e0c4e64969972a45824a6c527116311342f6487b811e09c411348478a623a5238ec45f202d12ee16c8e5e880b1c7425d840507de2b4a422c2c91cbd1fd620789be8fe7100c207883e8f7b1ef44a6840f0fe91ef61fb83fb0fe51c76590884707f22b1a25dc82f07d6213a17cc811139601a4458420b8f4e02da0dbc2f909760a1c10581b6897706dc25d928b23fe466439f8703093e469488d85af12364c1445144bb8e3a082a215c9a5051b127c88d420ba3fe4a342e8873f0e06127c257911b251506de1058015089a) (ReplayFast.packedGroup 6 0x190434986991f12150425f81d521920a4416a8bfa9f1302a405a85611ce22ff42b18f89181100360068bfb065212fc8645127a59601e45fd463b81b601dc0ac80b50c75445614881cea1af030c7a750cd839e00b408c50c3848a431c0ea8bdf17ed42361b582e30699421625f9085181209245fd824517fa0934608822d0156430c379908d0a8215841cb508d816a17bc2f88c0d091e11ca842c24917f601e41228bfd049a304411680b5018a0dc42b186410c721a6432d853d0a8213fc2f785f1180e303423a842508722fd4845812e801f05841498fb50d523c2c786800f038d3ed6004800b22dd39e6116824517f230040c982931697071c3288b4a8deb158c37a488b844607e40ef888a9553039c5544ca989a6303a60bc33b067a30242458c0a982701e411c86a897df0db41b58371180a301c608867120ad2fa67f2832a97bf076c5ff829b17f12f4e1769084979f05845ff829b17e52f2e072811a83f707ec1c74bc9a1320cec0ef803b17892f1e08f8bf2978b030c037471f8496145c3b5835506ae00c4219918f03e91ad65db8bf9032a031435a86c70e3e3c04379837b06760e3c0fd84bf21922fec8618c0102c22fcc0e9829b17fd07ee19d837b0e4a3d6419381fb180e116416f8c0c859713fc1178079210207e433f8ee90d321a1431c908d059609925dbc0c5047e07745d8c33b1d2d1afe0b2815d181a10e45fa46a79f223012338c4d1181d0f3e7c88c0685cf2fcc84f867085bf0db416f871f1e020c8c17083cf18050b7e11a8563018a0db429e854109f617bc16f83231e021b2c1c784770efa0b9a16fc2df06a90f3e734843905cf2fd40ae8c0083f70b84601800d05be08d42b180c506da190431f8f550d323cd40fd853d097e13045fc911717ee42048648bfa83f70b9417082e7002603141b683670d7e1c4c28481fb016101761bd84c1032601e411f83cf06461a9c3568f011da63c3c148805d175e1aa202ec05d1762034c08c4baf82b204725d0c4cf21ad2e6e19b833b1c3d2a5654a8e79081e10244204b25880e10345924a759caa29d25c1cba7174a0d845c14b8f971e08040fc8c16971f304c0fe8cba90cb1fbc43280f312392e161d19308943f429c64c484f909e32a41af8c08909f0d841ad8c06907f00c419845958b5209cc15a8b85042201f42ca93930b5216ac13682731742287c5db8ff7173620fc2b0938f08ee048401d85e91796030c5c78bcd0932213c859836d00b62f1a5c7c48d179e0dbc5d7861f171d2ebe5e7816300f21bfc11c8bc2974305445ef483f907e108c5e64b8f8b5643cc1888bc4970b09cc5c28baf171e09d413981f70e6e04fc2d485ab056a04045d08a1e971f2f24061837f175e14a42ca81a7045200ec2d485ab04ea09cc0fb82b5170a2fa4044862f1e02188c03781db17a22eb42b89387033a449c5e984bf178e0dc45c7832707f63ed25f4c5a9056a16ac09f81810202287c090816917352f262d48273056a4e3c5e54bbb86fa1bfa5d0c14122fe2e825d7c5a904e64e142bd8be90b5216ac1398343056a3ed22cac5a90a524a1c8ec859506fe2eec9c2833f0ae22ebc27a4bbba50e09cc5c28595250e4764107911521a24e4c13a826d04e607dc9cb8bbb06c216a49be4bbb818616a42d590cd056a424c9c88a1e8b2b4a1c8ec820f0a524e242ca4ad1817643322cac59523b2083c94385a90a5215849c284f50af615c425f8667175e2e245dd8bef066e08ec5688be08b2b4a1c2ca8b890af62e2a2cac273272647645e481f7017616548664bc98b5216ac15a9093143e2f2c0928121179a4e345cd4595a50e09cc2ca8b858b520ad45c24595a50e476410791150b5209cc2ca835517920d7c9bec2b517892f262d482b517912fa615a8bca8b2b083c2ca85290a3a15c42b98bec97bf01240824bd786b62fa427f86c90d6e0d325d7c59503ee083c9bf851d17b22ee45ef833b04762f549be84d923de18ac5d78bd70cee064c59053978b563f0a9cac2911e1d476613991d8a50f09cc10d91d98b5247625f4c35b250d2b468f78be905c60d7c56853938b5209cc15a8dbb174600ec9c980dd173600b42c985990b5609b40fb8101027e05441518bc3170a073c05d8089175a18bc0ed82931e1a35329c9c02d0b2616642d4826d04e60ad49c9939517360a8c5e181cf0ffa0a4c5d6539582d200840138f66a72709cc2d482b5143e009c13a826d272304847be8b9aa71f15ec5e8538d82d23c22893d12709b215f25c7c5a9139d287e2d482b5171d213e0618343071e3d04036483f907e16a42d5884f07d20fcc4fa484f8b52213c1f68a1ea7173c7c1c653898b5608a488a8fc2a70f43248638228a70b16a413982b517a14e0e1568bd0a22b00c400f9114a7033d7420f8bda970f0c445c34f5d809a3d729bfc5ab06214df65c38bd523de1c8c1ae8bd6a11b08ec8464f479dde3d1c9bdc01106414de669e81db1ae9080e1018880a6ef069c3ba4e6d824239b29bad34108e541968328674886310c473450eb8a5243aa9b9c38709054c261a49309085131a610081fd18d14dc62cf85a309c13f1e7e3851e990f0484643474d806e1d327e4c08100fe3f229b7c5291f4948ae2d9922b223d4db69b681ed164d4db6019813b24f54dae0f787750452032404a5369856e169a9b3c5c308a218029b2c309223d)) (q (ReplayFast.packedGroup 6 0x5b43548f0d0ca230441258bfb03ba3db2328cfbf180a05b426081dd038906e60768bf91f7e30140b68247048630445fd84c100f206e459840ed8ca232a45f980ed048a2ff40608c0102c24212330c0ef17ea3efc602842508721d0c603465181da09245fd807902da09145fe80c119522fcc60081610c821af41268c11001a30340778bf51f7e301432883df181612349af8e77180e10943a1465181da09145fe80c119522fcc600816104922fec03c816d01a600b47aa40ed81de2fd4076802f00360084013802d1702073c0e88289099a303a27bc43906a500366008fbf180a034c6548bf30ca23e8432a86af1de213dc5fc816307c205b43308f0b18260032330c0c117fa0914781465189ee2fe47c48bfd01820a446548bf302c600b40e99085039d13de6548bf31e6e19845fe8fbf180a13dc60884c10ca232a45f9816307c205b40698f031f6a3c2a328cfbf180a32a45f980d304862fec60082930ca23e8227bc66117fa32a45f981631f7e30141f0816d01a6091c78184f70ecf03bc5fa802f0ecd04be26081dd025d19860608ca917e6058c7df8c0507c203bc5fa816d005e077409784c1182219843b3c07900f62fec603851702760d62330cca917e605b40b18fbf180a0f8406984f79e6e3c2a097d00d216a0ca2077cc0109ee2ff40778bf919522fcc149812e89ef13dc6088021004e002412380cd016d04be09780c11f0a3efc6028021004e00241b69099016d04be06084f7182203bc5fc8ca917e6056c7df8c0502da034c0178009049630045fd82930cc23e4c097837906e610946068c0706b2154c23a44f781de2fe46548bf309ee2ff40608fca89ef35347df8c0501de2fe42608ca917e6056c069800904862fec60081931cf20a4c59083df1e1e1d9c6068c0b0cd6030c32d8c0909ee04ba6a6c021004e00246a68ca917e603bc5fc8fcb8ece3cde1498c008ecf3efc602837b19522fcc0ad816d00ee1904357863f1da603bc5fc84c101a63bac26ec669038e004c034832281df00b407784dd01821d9c5fe44dd81de3f2c01684dd04922fec6008f371f25137607784dc9f973efc6028021004e00241bd836d18223024126900281df32a409480ef005a303c7e580c3018230245fe8f19048a3ce414582db05453f2e25f8c01181e134c60884cd1fe23efc602837b1f0b3efc6028ca917e601dc0ad80d302da3c2c1ef8c0b07c2303431f86910c72196c1678f8502553e4e7df8c0519522fcc03b815b01a605b478583df18160f84606863f0d2218e432d8fcb1f263e1609f82d71f093fc67df8c0518220dec6548bf302b601dc0b680d3005e00241488f8917fa030496586390c7e2fec32d86f3025e109484e8359180e13fc86e85431fe23032861cca917e6009c00480d118023d8c1498bf8a14f4914607502fa05e01ba845c1dd0c6e40be00281c08ca319445984f89848a00b488a4f559e163cde14881d28cc319843488f350cba3c340c98293205e070412b8f929e6307745fe4f038042009c0048d4d817202da654c0e501ce0aea0b6cf89182205b4654816d045a137601681d089b7136c26e4bdf8012046a5a5c11b17e52c8611f83e109822d2a46dcc0f09b20cc2390cbff0c7730040b08bf3175e0a6415c463783ba479a173c2e7079f059460042e78676030c1bd823b00f2028c37f864109aa187c35782e7079e13045fc90c71bda2fdc148803b00de430c5f983e126f63e821e7c07904760dec17380c30c7e3b4c32086af06760024307916f17e6430c5fc939502390b9e06186410d5e0cec00484bf0c1e45bc5f9811b023a2f7c6dd8bf685a70ccc78142c184762c820cfd0c917f101967698b30801300240cf8c0905ce301419f82d28013067c604800906d6301c17386a680c71b3c1c54009833e3024061800900ca2fe40ac816902ce2fcc5fa908b180201dc11e82930c6e3bac0ee8bff00c62ff46078f311821002625f82e7180a067c604815905820cc482b82e9180e300c03d90a700123d542b08720858301940b6cbf9022708f46004009879e067c604806517f2056401e90f30582187c0df864b0dfe01dc0048bf5022605b45f942e78c760b9a390cbff0e42303a39dc3331f8918ee0cf8c0906da01945fc816702d62fd46068c0101860f8439d419f9802067c173c16917e5067e60780a9033e018c1e78f8b1821067e0328bf90526067c0328bf9181e02d43298ed305ce07745fe919b17fd0b9e0328bf90526303c0ac80b50f3235347b680c117ee2fec5fe820f1e6d0b4e7ed8c0285830f3c0328bf902b23b2403b8bf502da0b9c600419f82d2059c5f98ee517e9019603280b505a62ffa0cec4d903a101960ce8c1117e6018c032419d833a236a032cc0102d630340b38bf5016a06740e881cf11b612fc1488c111dca0df412086530c761a4437980c100c906760b3819f033a0b027c4c2411801236e05a8ca903a10c961928c0280c7018c1e7c169213d018e0848c0f016a05a40b3816b17e62fd46068c0100c62ffc5fc8f89079e03040618bfd233630221e7c2410be201dc0ac86410e761a641f0854105ab301425f832e85a70a6c866410986f60ddc1e78c0480cb0b4c5fe4063980205ac60685f117fe042484f852d05aa0194301806311b545be1f0832685ab3004120816b181a17c41be816717ea01dc0ac80b50146) (ReplayFast.packedGroup 6 0x369c4458bf68043300c19b803d00b601641268c1106f609245fd8079180208b400b80ed03be2fdc5ff8c83004103b60608bcf1e9d016e02c824d18220dec1248bfb00f230041168017018212fc26681cb01da301c0898c03007a0b8419b805b200d044e1cb866724a503b66088bfb00f209441a384ff05ca148c02d88d9066e300c8438bf7044607e444a405b897e0dec060800d0012077c5fb908718060cdc1918f0102361aa40b08bf280b3016400b80c100122e0402d8c091de6301c03d8113180a03b41b982e503be303c0018bf717fe3044860878905360a5c14e8235097e13346008bf30b4e05843548f0106461ce419e8337181a302c6018c170bba3fea089c059001202dc01588da81db016c604805900120d1c0768c0d245a02dc5fd8003182213fc089839b182e1e42089c003181e15d428f879681db016c604801701da0cf40018c0b18220f3c11a80c120161a0c0048235092e3c2416b82670ac20e4a076c37300f6016c60480170182000c6088235079e183c7a784bf007643045fb405b981e005c0048b8100b630141b680ed097e134c26b84cd182208d42b18113033a077c5fb8bff0d6a1e2414d85410a7a300414b8bf309f617c42d38161181a184c60384351ea50676060831f006a001c01d872517ee1ab40ca8689036607dc13141138ac60db419d80c10c3e18a435286cf03f503b6004912880b713640ce401797fa303c00b805b17f2091426c81b880b7044c6048bfd002e016c00480ed06e20dac6088c07048e3bca076cbfd033e0b9c5fd82370226302406184dd00f21aa47868b310522003407644dd8e420b9e5fe801700b600247b4411397fa42f46074017981e42bc00b405d867a0e6c24b8c0a802f30140cf80091812005c603805d17f602047b48f6317f2015c5f9805f0226184a032c291175e2fca02ec1e3002e301c6028c090676303c004805d17f21db40328f630a461f44608405d83c6067c11b87210c25005e6028c0906da030c607800d0012020c7b18bf9002e01741738bfb09ba2ffc6088c010c76304c7868f0f090b0a441498bc685cf00248c38f6880bb0b6c5ff40178012020c7b18bf9181230146078571182208fc28c81db17ee017413980171d3901766078571182230242bb8b810bda08fc28c81db17ee182c5fd82e7181a0db419d80c3033e00242188c0305c2358402e909f090a0622305c24322b914660618bb0864b1bcc2a0431f86762f120cfcc0f0a32303c19284dd18220c7c5fc84c1180a016c0048f690186303c19284dd18220c7c5fc84c1180a12fc82b8c0717f6067c1bbc377067e0b8c7db8bd689bb15c44b84325863e2fe425f8c0f09ba15c41378c110982301400483248a3342f460444dd897e13cc607432580b602dc0158330863f12fc0048245225106860d081d0837b0db41998f9483730674607419f865a300a0cec83f033905b67b78c0480430dec605823501820cf40108bfb00f2042c5fc81dd1d2d042e605833d1b4e300414d8bf3213e0f7c0b08f46804308d40608021219207745fc40ef807608d40608e9700de2fe430f80590cee002411a90811d2e2fec9168bf880430cf474b819e800700845fe8c0f0012033c00181dd17f2019612684d32251000e08b8c0b019e03042b7800302162fec30f867701de2fe41268064822f033c7c5410b801a00241f3810b00e6046c84f410b86820cf46018027180903be0068ee31eda0a44076c1191e6e2fca001c0cf0ade0024040824b26623df402d800317e6301467f8c0b213e0f7c0398f73244e301c3b58517097e494c192406580120164269922d218215645fd8bf709f64202013c2e919490086607856f25f9004e0068bde801f149c115400d805e3efc60280ef17ea00341bc837303723032006c021004e002400780b72132045c007806518221d9c0068c0d1e06004c0768bf91f7e30146548bf302da00840138e9b06762ff47d381bd0d5a1abc76986292116042c03941bd9f7e301419d800d181a004c0778bf5005e489c0dcc4f7180d045e0328c1101da2fe40068c0d0042009c74d8f3080cb003c0068c0d004201945fe8027216501967df8c0501da2fe40068c0d001e00840139005176e3022007c01301da2fe47df8c0519522fcc0b680650372003c6084065802603b45fc8fbf180a32a45f980d3013a030c0608c0917fa430c1238243022e30445fd8653098201920dcc01301da2fe46548bf302da034c1258c0117f605841498f74801f13040078c00802703b45fc800d181a3efc6028ca917e600241ef8c0b0026030c0608f0318122ff424590c3048e090c2378c1117f6130459891790cc1004e6548bf30026017e0b08c00802730047df8c0519522fcc0768bf902da034c149801318221d9c35486391dd6188c78681b9063a0c7c81780ed17f2034c0de805f0c1506e66548bf302da034c77586a91e1a3c040768bf91f7e13746024013837203b45fc800d181a03bc5fa8fbf180a05b401084c10a321aa43348f011e1a07740e38bfd00263d0c191833b181114667df8c0501da2fe4260852d001a30340778bf5005e0084013800900f201ec3db8bfb180e10e41ac80b715de14648e541b981da2fe40068c0d01de2fd47df8c05005e00240dc807900f62fec603824b08720d6460884750a3213048e587b6837306e45fe80ed17f2))) (q (q (ReplayFast.packedGroup 6 0xc241ff8fa88e731034747847c8df3102491986f70df21c0c3a091d122351cd68d085d68d671acc726472d8f2a15a2392c44923791c862948fe68c0f170418e849d037e131a21bc5a50b3a180421b82ba8953127425486068e1f152c89b46f39e2e2e7a330c6611d111b862d98f108d7f14cc3a991b48d7b105c1e946b5882e046c06e80e91af519be979866f07a51ab608e8fe3228d1a9e08783ef18c51a8e07783148cfb03cc7604673880619f2338c49d261519a61fd87348caf195c37046538ca6272a331c30923ee19868e684b48ca7103c40846518806458a322c3a724463e5a26bd32d072e12620d6c4d7114101060ec818f040e01040d6463b894a14e42624613893a46d493187c8876f14c41db911e8a43148428d824b0ab9183e30783f70fe5183e30783fb080e2b02307c82107da208a305c3f1234e2b0c42083f91639182603c8ede8c0b125c73d437786ee2e3c60a4189819a06222b6d2cb057115062a78ea8862f01441e6831680bb0aa4143805d228d146620b85e489bb127408544d785921cb2259c52d0ac643f430244858e561c3c985443b80860c34351808a885b12cc7dd43cf8ada17b21d7c4d325310e6e60c8ce6862f474c18b4377810a2e3c65c820719950b9e04281fd18650b7e4e382d5937a0b4e18489be859721e44f780f3101d0a8e0638098853b4ae4782911e853714c498a42678a8e44da131c5c90c01092606b864483f7037c09e41cb81be059c09e41c595122dc20e0c5b91d8e1f2c3ac41bd8a4e07bc11441b9870e15920d9ca0b115224847038a0c833f151c2ff419da28e41cc07290c9054d065614382a282db15148f2412f8a5209cc2c241138a9202da085c309096904263e6935081df00bc00f80fc81db27cc079887c814f261c4bf838712c9028604190b08007000c61e8c2d03f230da039c183019a0b72037ccd902423232035ce470ac63722032cb2f08ae2d4a030cc8f0246049462d405f84e60b7202ec5c700b73f8c15140598a520e5a010c34920f210b200bc3a312d9004e96583ae801b149c9a782250a5a441a005d3752061002629381ef0a41001e1b781650dfd00161b780bf06ba109c09686630cbe1af4318834b000e022a001c0031b2e08046984003840e07f469440018002000c0668bfd04663002000c00300022fbc84c4001800600040668bfc8003000400281df03ba016c5fb819517f1001600180b900262fcc600816100161aa478686ff0c3e0014601800d17f20a4c3cc86692116016425f8061063e0022006c00100262fcc6008161000602e400586ff0c3e001460180ab0f1200845fb400b800230040098bf3000602ac053800d00f201ec0058bfb180e005c5fb819724b2300c02d80050c3e3b8c02e878917f1017614981c080b7000c05581dd039e2fe2002c003000a426200bc00100262fcc60081df002e2fe4149878c802f449c000cc010002005c5fc4057891a4d7a010c0570005005e00b807717ea01ec603807917f62e0460790c917fe13342e682970b4e10ec17b401780262fcc0b08003017202ac37f86a90c3e3c0402c801700422ff4601800503be303c5fb91392182301425f81bc80b34264001402180262fcc0b0800301721bfc30f80a7014a00345c0801717fa2ffc14b829d00422fdc02bcbc9214e3012010c19517a5005e066800280130cb460240018522004c5f98c0102c2000c05c9099019a2ff40ee800918063f6c602833b00ba00040058ed90c6d002601e8005067e3d3c30f800b1dc60702001c0030026017c5f94005807a0cfc5e2400380ae301c03d8003000a3002001c00305a90016002801700422fe411881dd0182003400484850cd1015e00186a6800b04246088003180a19c41974003801a002400180a10009000e032800300b23002001c02117f2015c604805b002e077411881c50ce61a6403280c100063044304833d18160034004811b17e6058c6068e73211e15842f7854080cb003400480058236001202dc4c100b5001602b8c09000a016e0018c10800b001400b802117f22fcc02b8c090462077406080091d2e0dec097833d07c2302c606848b07363b14239400597e6005c0108bf904620774060805b182213041bd812f0f6e3cf433486ff000a043c035405b80ae000c6044057802e00845fc823103ba03040048bb706760db4608805b17f6020412580b700ae2fcc02f875b00bb1bfc3548f4f1f4e187c786800500e6043c0e0405b980200845fc819300f20db400b823103ba0304006800900b61aa478684850381016e006800902c22d2a02cc16100c9008600b80c100b208b4126824918222fec6008079004230241b8856300ba301419d805b17ee065435a806f097e150429e85f109fe3034603908705be0b4c601406f802e030402c822d049a30441248bfb0042302402e8c050676016c5fb8c0f06e201e45ff810b0bba13d202ec021181201641248bfb049a304400b80c1181e491426c8c0320ae0ddc603405b8076077c0fc81911eb601ba010cc0f02da01641248bfb00f230041268c11045a005c060837b0042016c603925305d639a427d83150d7e014c31f8bf71e6a420202dc05904922fec1268c1109fe00841bd8c01002e0304076805b17ee0b2c077856100b903b60ef8bf700b70654843402198060cdc02d805904922fec00b82510042) (ReplayFast.packedGroup 6 0x1e9c9274f558f4e409a74dc7a71d353d4e3d3925a9e8f1e9c9374b4d8f4e2d3251ac7a7146913f63d384fc9e871e9c92e4f3d8f4e499a79bc7a724f53cc63d3924099db1e9c6764f298f4e3da278fc7a721653c5e3d38f669a1f1e9c6874f118f4e3d0a74ec7a71d3900ce3d380329ca71e9c7294c9d939e1cc44e389c5096a26f2420c1ef108132562a3902503de168c2cd8fd1057e4d7c2fe47318e622692417cc95193a0f8462e47318c361cc44178f029e1f1c34985482f8b5222c4417882907ce4492417c5a90ef20b0c4a947318e622692414c44d0ef241640db47319e06186c4e3844d21de1cc4787882f103e46bc4144f0f938e273c20389c90b623be44de47318b9218440ba447f870e09742b487310dfa4d9c23f461b937e269430d8f029e0b03cc400461b939a186c78289c7137a3c3c8a589c49e1f16244e24f059e0a186a71bc4651c6d3c36839850f1d513c2e184881e9e0b271c4de91fd25ce0be4769830113851bce22986f29e070b1443541758f4e05d230dc9c1138e10144de89cf0c3647da330c3090cc1329e7ef856498cb329c63245898612412c37b87291c4a4bac0dc44b586121d0c2c3858921e212d277cd21520653bd62038e2a9de31e2c15491370ae20b72775c34710213b8e30c93450acd21067e884b110813b7e1a4910e9db314942a3851b0b36067a562cac515853b4e18483491ef24bac8874ec9805a4c1a715d215237d38762e4918a9a2338ac70e84271a213b1e0f792310011026e04d910900920f5a760c5ab026e43648ad8511057921362d2884c9d6712348264ac7826e0af2377cac70dde2b8a747c4450a8e14948158e8e9c6f3a448c285111c6d29962e18a649d2f153c8f24e8f88ca17f2744c309150139e69af851a896312c41a9471f8a4a480a285c6010b26167413186031c32142c222871f0879399e2a791229cbb13cc8c64e4d82ce05240c04bff87c22ffa716c0cd22cd13a627485d095532aa408d430d85c20c326cbcde71ae213046ff476f837e1dba6b0d05900291b6620380f30db135362da90a09a63111482c4d29888e411a67fca6b190933160ed8cc499eb10941a94ce78b6214bc8d84ccb87e61bca65cc09d00d932a68fc8cda991f0e8c1f24c83879a283a63ac5c50bc512a62258498894f129c2544c6980a24b0a62fc527207a40fa626d20f124930f61d38e56986f49dc75f4c2598ea46e471a4c1b8b46167c2d284e725e24dc260cc3471c9d0c6686483188973127425c4c17889e0f6260ac52f17e72fcc2b24c138b96067c00a4c119246303e1ff891c981b0d74391407f80fe45f2504c2df13da0c0c4ed49fba50a27ec5044c0b8bd212620fcc1f918512ac603a807b184910d621a82f69313262412b8ab0981313fc4b84b4b86d60d741c58f1f0119267603c807500f630d243bc44b07b11e0e6ff85631b590e6e60c839b18360d8467a44758bfe11d23aac3710ac60e3a346c16b093112e638387110972076c26340d9a0e603642ff45f58b62429205bc63d03de48c42fa863d03de4094420854f016d17d631e886903de2e643bf8867059216ec3c190250a5a17d43aa868d05720a0c43b816d10f2267442f48778c7a1e0c812887723062d2c2ae48778aa2152405bc0b723051e0e898863c8eff46ac31e472b809606d205bc63d03de158491880b6851f481c064c25126ed02de434863d00124094296887903de149c8c187830efe21dc60485670e521cac381874120de069c3ba81bd172a032405b82b90d8a0af48e18139051d302631e80090efe094460087750096069c90391c3204630241a89266969721a431e91e50a9e2e642968c0b050e219c8eb87570c3221a45a585669817408c31e4c098c7a408c812852d001207bc14782bc919b0d4c004428f858a21cc1478129016645045cc88cd10e1301e1c88580980b0f340804c03832608dc0f34c0183de3e0a5ffc73b201238fa5fec0811c592fee03b8f2897f30f743ca4bf7818208d41bd8ec893f7288422f89fa966b2cd45b34bf588aa114c56a4bf386b6140a5f7ce551cba475a5efcf33054d2f5e0d5892e979f380c92b8d7481db03b440946f586e21bd25e4cc6900012f1e2ff8e9b0c012ede03c822f0d512ec63ec8f6b244d1b6618486d902152ebe0778ef8973f127488d4b9b8b962992275cbe909d52e3e1c385689703114439c4b7180324c82590c0bf16412d7e0ee8d4496a701f41114203840627da5a5c25d10bd2cbe017801f02092c8e0608ef496430d741b5864e963b031c0c0487f902a21fc07989f495b714cc0dc423d9b6a0f5a11cc23d0472357231dca8916bd0a2e2db863a833b0a2c0ce4acb8b8e4af2560c16b1fb1272e1b88f76930f02d4974497f82ba399a3ecc3730fb125c61ad908c8d7b112c35e473b86da1cea4b6c0bb25ed236e13992ac912b00dc997488b87b6450a420c52523f520fe2948b229047111c81641cb8292072a408c52526651fce0658ce28ebf0ccc3af411186e20442205c5b90815101630784048fa30ba417983d68f972b2c56d845715ad1f260638ce28f33031c62f4797809e3aca07ec0fd0202014482e479582b64c623c8c04d05d60c5205ec0bd23211db6125851720391dae0b285f121cd1d9e626833d17351d6e3c78de48eb3112c20b84988ea703ec07c8ce88cc312741f686608e87)) (q (ReplayFast.packedGroup 6 0x21bc1ff8874966b037c07e4b2d965a2cd259bc5991835298e2d88a6280cb019422a8b369d6748144f74b2590be0b1c4444853964a214a3b5c37d0ed5298e2d985b514c5089675982249fff463c0644ffb818e089a7f8c5c91fd70ac461b4fdf8692270a7ecc44b0a523faa7e8c92b058e21f27e5cfe322ad3efe2a691369f770a1c83e4fb593c20be41a48a109de3038c5074ee3816a02a413e4eb38802089a749c45316d9091612293249cbf172c83987cd0aa92d462e588d490a7214c1ff8842966b2cd45a84e2b815211c2700c0a908e52ebe0658ad28213451c83991c702112b562d583a70b4d2b362d58e5305112b1629285450af9016e143805a8e570894395822695674ce41e94a558b5e11547494a53881e2b52370c19720e515ae22b86e080b7016c15d4555850e451c7f182a689771554105418b8466001a064c9cd08ca28fc2b587470dfa1cfc36080c9138e12ec5298f790b5e24644de817d138a0e1c850820906ca0d1c86c818b1385253e22a8e11129d294e7bc817d152a26f471589be8f071e0c6f947c5958a2aca064c9cd019212ec16b8a3f138e11942b587450c321f1439e8e5b0e7e1c5438181f705f216bc298901721c60a6c82f85670aca0dbc0c882cd22590326232856b0e8a18645298a3f138e11942b580c91391294e0f791e5001a14b42b3825118020af4025879881931d1430c873f0e0614cc83780c90acd293e2108dfc8f8b294c3e28a4f0ace397c4b48565046603147ff467d880e19f23c9c5271fcd12ee51f84bb134a273478a873d1cb6475c29682c90b6a1e4c82f91fd1392479417c4a3f88ca2742498ceb31c2112ee529846514aa16bc51f82c31262293c25d91b0949f14b42998531149e47945284883a5de336a322c7cb08aa117c566461b8a623b8a2b5c5d31e2a16d452a446588ca38044418ef10ad518465d783548ad7186c2328e010b8616ac3088ea91d8a07547da8447244a19143e983cf0ad635944504fb58b8623442258417224a3e927c9c28726813dde2e5911d1eee44da73cc5470a4a067c767859f0b3639e415d4e019c02273a7bbd26920e5380644184650c3638047bb8b851ef13dde2d5844b0a16416474f934702fa08f672b813d03f608f2700c4650c3648944e1861b08ca14a498b89c50de627025c2c7211709358676284f4970b16ac2278d608de70fcc3794883934a0b144414a658a8e15f2441c8830c361194390928a91073c0c4414465939a20045c284651d5214b42e1860108a227044e283f508fa1bec30c929b0ac911967008b8508ca299493b914108d2170c7c94b859f6a20044e389cf1eee3eec2e482631d2e17fc22882f90a5a1ce424f89c50a1627044e18b8513793eee700846509de3eec2e5911d050e0c2c6928fb69f7722844e4898d05620b746f690fe9f6f15642ff4fb588ca21aa7d4c7010e264c527d3ce5307a53e862f5822a9cb34cdc07e4e01934a11947814c15a63e337a5ffcdeb188e38046fb8cdf17fe377a232c61b08ca396460a8f0d889e05f40bc81731e1a052415d82bd0b3e1e9c2ff4f0d87a616747c14e5988ca186c72c8ea92282105c5634ebd82623d9a563c17902e639dc3d38ac681b3172c06c4e5988ca05f42104c7b82f205cc620cf13041530fe0d589c69763109c5d848d991b231041ae835b187d31066eb8361188123666218def06be376246bc4690ab2180a46ac4690c01234673b860089af235c46888d91dbe2352232c465134911fe143885d1a9e4992232c9cd09ae119423f89bc982b48a486c447f938a11fc45044d788ca186c20b8e751fce135c60a852b1e1a0aaa60ac4510c3629947f38527138e26f44e089c305f20e8c24f93090a5a3aa2232c9a508ca47f2571c80107f62702567cae3104e0fec567446588ca273255ac3fb1569119630d89c708ca273c40089c5081a175c3a386fd26e626f2232c44f0b5617b429389cf100227044de82f90b66396424f921b0e7e1d1437487150c3230544e4826308a2119487089c289af105c22784d697fb48a44114bdf9fc64aea275c5a10b4a13aa30dc9bf0c3649dc5ef8ea922822ff47d08f431d7a0aa4762929902022284305886b100226344e480f3037e31ec2ee8c789f4311a47cac17f1ea93d0e93b81731e852ff64df8bdf17fa271c4e289cd0c1616244de4bfd8c362f7c8a085c324ee142c2348bfd1f273b747c5c17f04152ff60be861a97bf4d1c30d8bfd1d8a49dc5ef8e9d05b92f7e15885cb050e41cc88e819d21922f7a13bc27704de05dc1054f898a16172c8a3911d033a11a409e4f85a4ee05e47c2817323c63d542ff4f85a4ee05e40b98f5525c93e0e23786009efb10dc8a2843c97fb10145fe4f7990d63dde16389189eeb107c5f84bfd89f20c4420f82df1c4d142e232850a8c3726fc30d89a48e63005431e461b9e062ff42d487310c363dd437885250e493dd630d873117fa271c8fe8c95137a270c76982f8993b043c6754bfd8e621d9464e47a78f4e2ff203fc7a700fd30de3d38c368f2f1e9c3cb4bc78f4e2f1a75ec7a71d791d4e3d387529d7f1e9c75f442d8f4e10b2050c7a7014133a63d38ce882271e9c0894ef38f4e3bca5e9c7a717a53dce3d392589edb1e9c8ee4f6b8f4e4db2144c7a705113da63d39330964f1e9c59342fb8f4e0bea7b3c7a720513d8e3d390029eb7) (ReplayFast.packedGroup 6 0x1faa5b6c9d9081226f25adc6e91422280c7da83a3085d2d5e7d9886c968f402402681bc95f705bc1054ae1a1920ae253bc4071df11b6636c84070b0e3be239cc4550e71243e1fa8f50906f4de441b490b984a11923c3c0ad0102029405791290f0d23f671d856f0ecd23de603820a91e316cc87d478780fa000c6b2878691df2b8423248e7815211ba44cceed1805218e43188e7010e2262475c88d112e06e444848e991de19d447e47199f52438a376c5530415142624f86eb0dda1c1438c90e31dfa142246ec8e911e2237487088ea91c70d248dd466191e2242c471890f0cc223da482d1d524124c322e0c49f234a3c3a2dfc5bf14ce16f453b45bf8b7e17045a348eda03211f246bc90511be3be447648379b3a324c66f8d751cda374a377c0b511ad1876225861d0951147e57d86ee89631474258851e903f402402481bc863f20dc40f403b80760c7a577cbc918cd2b3e71d84648d1b173c4258ace8c3b2bbc34644c5893a131222dd2b708b618721cdc84f02420e6a594c49f24d90dde09083769043208478588268d1b1a340c04061823201821d6c13708920eb41a88442896f41ac25b4a8981561572032c06515112c36705833b1c112bee57d8b2906060c1c5874afb860a0c1c57d4825961a20925a7cf2316ad2d2628882be95bf11cc21f406580ca2d6c2298b48951301945b6463b9c96071654481c50c76114c5a74771865a1dc2561cc8719a12ae655c8ac2943f108c802483b9076315a427c84f143e325a416c82d06820d0c7114907920e0e0c1c488e4920f241c1c288de957b425467d48579b820cec6de482d9c4e0cfc722482595e62af41c38ade8ccf113c18840138a8a20440098666903f20b440f8387104920ee1a1833b18a120de41d8857070a20da574c12119a92b9e5748ae690770e0c1c4883a9aa335c40918cc69887435c7a780bb188535266b5833b1add347e68f81db03ba34ba68fcd6303be347a67fcd5106763522664cd5503be371a63ccc7903ba33fa63ccc79024233226c4c3110ecd31b619e8c6c9b07360c19d8d889bd702ac05a818295c30cac3b347cb830602d413e46458c8a1f2c5fa8ae095d700e401b800095d32bac5744d4387ce0d0419e8ff903be350a3c7cdf7067e377a3adc75b0f1e45c26f0cdf7067637aa57ac70b0da12ba65748af496370e0c58d4da5a59215a2674c2470ab1335e8a692c08d7f115c35f4af1860e4be48c44ae795ce2bc2242c4850371212e20783f710950abe1d382af05d6110a54bd08319d20a22546ca8d06122a5a53dc991132e12d44c743ed87da3be24c5c4031df125ce040807d045121f62528539261508ee1828e8883cb406c2c890110476079241ac531183920ae24f8ed4855f0e9c415426385f2098c15787fc84c7098c157840f13190abe41a82af0f6a1ffa41ac263081e2b8a3fac83507ee207a157c7f5055e23223fac263081e45a4157c2630b9e0abc3fa8de10b6a21f440685d30e7e1ba41f3921b05fa305c830905d254a201c1d4880906b2200c870834907ba335a43ed27310151fd6131887d080e1fd243ec263089e16ac2078ffe84c70be443e826312834a544c5487d90fa2504131903c9283098c4a085d70e7e40ac064494184c61c844cc85d70e7e264490a898e90fb098c4c547b585861fba27ec25712e510ae1c489be85bf09644a0426384c6232413182df085616d42e887b50e8a186438885cf056613f412e930d058a159c43c887d10e214b4891810f25de227e27c8cde8f6b1ed444f442b84c60b7c8c1426384c6203416f82630b9e0acc27c931f19be043c4fe42638b6a174439f870305be098c6d2880284c729ec2da85d10e8a1c4416f842b0e7e1c0c817930d0e7a1b6c064828d04c62772817c5b50ba21cfc3818e9193c2369614680c894f716d42e8873f0e06411a464cc1b0ffd10ae16f842b14f6032403488c894f71fb4409880b1b4a0e1c40148c98b6a17443a386fd115622cc9b988a288570b7c21587ff0f6b01a4064442b8b6a174439f87030856232227ec2c510bd0f966f681d5253229ea16fc2df22b20b7c822907923ea27b42da85d10e7a1b6c4fe85290f6a20341cf810f07ca11440128e911416102c9608a2b142e22c42c984fc85bf411416f85b50ba240bc39f50798e420c02823c8a3051a228260dc2c50fd50b7e2da90470ba21cfc381911f18360b7a823c721036d41162da85d10e7e1c0c4d8842b8856269a48bc89f0356245a81ec2c510cd40ce1c4895c8a5f14bc0dc502f8e063c0c146905295931194564502da63e19a2815c70313320a344c7502985e60f4225ac3ff09691d5606287548d7f16dc35f4ef1878e3bc2813c44920892b060678ac095cb11945724ab180ee2ac2806c153079604027a9d2771ea51bd611a86f485f749dc17d4edd816a3b72231c15f08c51d7e05f875e85cf09441734249824a0922002c15f00094026293936a9ed70fdc9154c8fa4ee3daa593d277164d306e146933b13a50c060db930084c74a3480489d50602098c08789d708a2323a43ec86910fa306c440500ba15a0be2804c9e1134e263c60d89e49033103c40c44eb8b3a13aa803ce1f1b6e158c71450058eca37f2419c307106520661fb8818817b01d405e48ff825204dc95988fea00714b48d44c1b8a622fba608c8ab07fe2292437cc11058e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c543a286190b5e0b4c8d8800d171e128e2998a1885a7287425a89f283c33c5439f871503c20b4c2d581b305f213a425145378a622fca274c5ab03660be483981e3053640441a38fb511e6123441144a39e2a1cfc3818e0b1d210b4e0f08f150e7e1c5438182d320e646ac0f182f90536128a169c1e11e2a1cfc38182d305f2382c251c9e126ca27ca169c1e11e2a1d1430c85af0eea07bc5a3825105a612864f0834f801a46c429989dc85a71dd412881ef1e2a1d1430c85af0b9e0ac4169800d236213c4299886f1bbd0b4e4f98a7710250786294931711b609cc2948f150e8a07843ba82f9233a14b4603914703d201fa0f0c8db04e63c5439f87030b9e4b2c0e382f9223e37046a241c784e61dd20ddc8ad138e01a440641b38a4e418a01ec03d069e205c0d987070e8a27442079194836722dc4f2892f0d3a274201ec2d30b560ecc0d98f150e7e1c0c2d7834f05221ce42748743089e06ec45181ab21f243947038e6505f21284251905913c20964955853703c242840e3833f007a1a7c33541bb8e863c543a386fd037622ac8b68b85115222cc22a87ed081a38920ddc743089e06ea3a1cf150e7e1c0c2d78b251aaa0b1c0d58e071cca21e414391470936173456a812910e645cc43844e9869e06cc16984e91146200c03489bc89d3112c2d58f150e7e1c0c2d787430fda173c4508b9f060a446c146840f115e126c17c85cd20b222cc27c838509d2400c3ae474388961ce40ddc5ab1e2a1cfc38185af03564394703869d1cca0be424d90590b9e27244e684f90b9a096495581bb03c10d165cf83448e7322243f7806912310b4e0d9834f0e723c5439f87030b5e2214169889711461d0c45248979e2a1cfc37487030b5e06ac87c8e650b16225c18489d9050e45b477d89d6912f27ac8a3916d0252433c4f442d3910a3c5439f82d311d121be4ee830913dd1ce65928f150e7e1ce4388c7030e211ce62d7891b10de24721a7ca2b0366313478a828722da282c00b89fc83671ce444b81b3097e235c1a788b71e2a1cfc3a287470e061b0435886fd114622ac1a288a0869f225c39c88d70b560d3c5eb893b1442249c3a2913313ca0b1c30c91df1102288c17c844f20b228ea49dc93b12ce16d42e9873f1e3a0c144ab434f912e1ce446b85ab0b5e0d3c8ef82f912a62764163886d089e2db471d905913c1254e46b8f150e7e1c0c3a286190d3a27145118f79170a27321a7c95312350d16204923307060c14146845508ae0d8c1a7834492a7225c39c88d712a6173c4bb8b85056213e41c989551bed25de4a98f150e8e1bf4601840d15263de24a9cf150e7e1c0c9ae84bd060a254246bc8ad1456276c78a87450c32235c6268a1714462e1451348d79e2a1d1c37e8979189a25dc46b895292ef114422a8e1112ed1ce644b8739115a228c45584b511491ce644b873914562b264fb89e5096a288239cc89703663c5439f8739110a0b4e0d582d2944709645c748859e2a221439f47438e860c249ae84bc8e731ce4429892513b6005450b89ed25ae289c4088525068e391471847398e72249244bc89711d1249e89985d291d70c241828ac885a71c0c16984bc912f05f460180691ef10b4e1698ea713a50b4e34e82d2910b2474442894b0806444a442c651123121be6288ef88e733c5439f8703189a1c4687c82c719ba0c2443641b390de22140d985ab116e3c544568b250e8a113c30c8711115e228c4559207002a08145c7905911651c465c2889683672d5c442886f253e3c543a287110b56173c1588a2303661ce48ef81ab05f234f482c84f08e73249c48a887d0ce20be42999059125506ce78a873f0e06113c2238c0311d63c5439f870303661ce44914a239e2a1d1438885ab15b6285c4068a23124a26644ed92db10fa289c607d05905f12d5e5158bd7240e28ca56dc44f189923ae703921091af10249194885910a22dc44285cf056228ac5eb88d691d305f459248d789ea34f2442c17d110a3c5439f8d7b16ae0c147bc488582fa3132437ce6d253e21bc854885311ae221460848d7a0de3aca442d35d0356303a437ce6d10de4a7c2e8873f0e8a186444288d7116e005447488b3115e2b6c4514897912e224c29988ea91d3149472288e89d130ac416e4e45826e456c2cc82ba910b22146f683110b9e0ac474448859cda173c158842319a121be437929f0ba21cfc3818e45189a33741848fb30ef641bc4424e6d82fa39b2744c4f51bbe4de46a24e6d8b9e0c441588e6c969749dc13b48e98da635145a588e890cb2194163877a9cdb040427a8d3d1926377c895886503563512722c5d10e7e35ec6264b4b8e062d2a6bdc7030f8612f43bd82c7124d2d2e3e1904b13dd2ad6201916494a7239c3d349df817e2d2a488cc1d25ea14b48f042afa26e47cc7db413b888e04ec157485190a20fec1fb883090a3294c42843198b960c6483949018a5a473a479c44b228e05dc61e8d7b1566476a14fc9df1e660a7a3fac7f5081e2ad2472c8f31222239448083a1252138ee94d92d49c17173c2988e0985624602673c99f1336339c17c4dd3943a241450c452f914622cc17c852f115d37061588a1a9b7b10244cb4d55858e21d269dc3852536271266fc2b126f1334669d81df1b59325e0bb8f94990f05fc0894c67a68e343a628cc03080e3372601c7ef058e) (ReplayFast.packedGroup 6 0x300406382248beb06cc0d840b18162455401689b1016300b482985f5058a21c40588f028beb00b44d580b122d10fb62d983ec816300b431e83051ed62ad48a780b122a50eee18483ba851312ac144459985361c9c958456b88a2399a29ac49d247d14be41c88430606209a281c833104112ce1e98ab30d460f42251c2410ed511be7bb9146885f172c2aa42d3888e3964826426f866e2f6a0d4d1370a9e397a01ec287228e2b847e5402d807a06a401681c7a26e05e40b987a720e506a601e85cf24ee11bc2e781c704de3a2413581a90ab200f4016826f0b9e3a24135842f0c0611442ff85c90b5a167c0d481c705720aec0f182131fce174c39f86e905a6239433088dd0bea23fc47042d3807a17fc2d681c70b9e00b4137817d1d12167c15c82131fce174c3a286190e7e09ac21785c90352094417c8ce716b60b4c6e98b8f13b510be2ff859d0c0611242358e8d1ed906a613781a9005909be0e3803d04de10bc2e78e89219633a4237c5c905623afa217c03d005a09bc0e385cf0aa63a240bc827c84df09bc0e3803d005a173c74486031dc605f4237426f807a00b48f185fe838f00f401681c71e8644da0e3c5cf038e09cc74441c7838e00b400a81c71cf200f20e3c17d0059042638f85470a4a09bc2be85ff1d9e167c78882ba805b00f40168109038e108e88e91370b9646ac7e49073050e451c7c981e90a2a3d9c63385590456179c1f9c4db0aa9071e084802d007a108c0e388b31156227445183870b6a42842e984e90e8a1d1c30c86fd0a5e128c0dc41c7821200f401684e9084610bc17c82d307e6071c4cb898f251a0e1c2e9921b21421cfc3a287470e2a186437e910b0372266c251c5c90965071e2e785b5120a486c0e38ff113b9071e8ea87470dfa1d1430c873f0e2a241424f8bf30a5a17fc30185c908a2374c0e389fe87e728744cf85b50ba61d1c37e8a0307e64a5c50884471efa2e0440942d385a629ec2da91d5120a486c39f886f0e2a172478985ff0a5a46c498a825103c6319c11142d385a62782217ca27142e26644ed91d50e8a1d1c30c86fd037214b44fe83f311d9108e2118109005a00f42e78e890a1613a412884a30a5a4a3417c91b1093e280c5088fb50746140c897842e884700f40168109084513a60f78d251c31128e93b915125be1bbc7b344238b9e289c4cc89db0b6a475439f86e91d12142c12889fd141646c41d1852d085e45441a482f8821300f401688db021220fa203c5cf09e90ffe8748c971ac24662084c1e918cd00b601e8c4d005a042488e91370b9641cc8a392690b560ffc20387ed11463bd445244078e2231448df4109807a00b45cd91371f12153c084402d807a00b42038422894314b40dc4423964a12847e882c704b221b4433842310e9128648a892b1246246c8ea87450e8e186437e81b90a5a28f44764407805a313401e8b251cf2173c17c8e9f02523b14531840723be248c48f917312410ffe491891b096a2472016cb250b9e00f474483ff005a38746f684f119bd108e1c38d4c880f49dc09c8e9d1d11042614381091f1100b62858e9f1d123b8c09e802d003600bc92f8b2687ff3b147c48b4b1d11071e1f98e2483531dd40de807d08b502c60f79009168e207c00f8d292462233201ec0b11456279401e83ff05f100f60d480b11456279401e85271fce27dc1848817080e1cd20d4c0b11456279401e81c71442205c20685d70e8a1d1c37e9373090606a451d837f05f214a4139901f0a5a46720e3c0b113ca00f40e382f914560ffe51f8a07060a3daa0e3c88113ca28ac40b86d913ee06ce2d581b2835302c445b803d0b9e46ac3ba81ef201244cc158825104e6007451d8f1923624de4296934f09e102c60dd803d03ee3c5439f87450e061c5430c81c707fe02c417c911f21c6011c0d483b3084627644f090170a6211548db8ca70b21108e78a873f0e06447c38a849f0e8a186421141a99e2a1cfc38190e30e7a396c3a286190e2a16bc33588a313b227840d48535202e0a6c298905f25a60594896856481630ffc0e3803d037602c43c984a088b707bc75e82bc87ff00f40dd817d01610d3e4a681e18b32408a0e3c03d037602c40be8721038e274c4ec856b13a9071e01e81bb01621c840be8f150e8e1bf43a286b10e7e1b0438185af038e12d41a289be838f27ac53b880a81633c5439e8e5b0e8a186439f87150e0616bc0fb81e107fe071c17c90e3069e116c45189d913c206a480b829b25a614d4058445b8e060be488f849f0e2a108e146853713990d3e78a873f0e2a1c0c3a2852904e6236c912919d03c614b4808858106fe0d3c4ec89d716da29521a7c28d1fbd071e1ff81e1038e108c78a87450c3216bc4f0877503de09441a744239e2a1cf472d87450c321dd45a3881f04a234a42118b8f14224cf4296915088471dd412881ef1e2a1d1430c85af143a46c400684a287ff078478a87470dfa1d1430c873f0e2a1c0c0fb842305f2438c1ff82f90a5209cc41f919d0a5a16040658394884746ac0f08f150e8e1bf43a286190e7e1c5438181f70b9e13a417c911f21c6108c1ffc66b1146274c4ec89e103520ffc22d901705364b4c058c45d04be02c2335d36505a64ac44f5442384e6236c96587651a8a108c68f44e9838e128678a87450c3216bc3ba81ef04a212843ba825103de)) (q (ReplayFast.packedGroup 6 0x6c40588d80833b06748d585eb0bd222c47f3805d036200b420c419da28e46ac0b385e90bd60a1c950846f027a395c00d802f051206742cd83530a4118766b28b248a132434994898289c3178c2e284f2885b069c01643a98a4a07bc13988db18021cac6dd866b00963a148a4842c85bf19ac466424d8676070a056ccff0686351a010c0ad09da019c01081850d2a105c2ce85e307560e9c1d9861d0eb21194799851505560a44126892f05be0484678833b19f50b7e8cb8ca2849b0b7c1d4824d10760cf462743a99a260cf468b424d87520cf4677824d19410ea667d824d19550b7e1a1833b107634546788ca3049b2e4c7d18ee4804302b403384ed07560e9c09f844f00420f6420b8ff70bba471473b875b08ca19146228df519223f5c6ee4021815a13b42d280211c5a0ae2010c0670752008418a406787520caa010c0ad0782014c17e844f09da0ea41d385a10b3a0e742d5824d119a088c0ab81e302523f8c2f182ab00ce134c75482f909c20b7c4fe8a2b13b6008450542df9cc614c450a82df13c913864f08a11144e0b7e1a485091cc10936276928b097e09344988aa911fe0b7c38887b5125e215c41d80411b06134c75442dfa516138467f82df125e1fb216fc0690fe1093612693012502405493e8157122e04a425e87010dce138412c82df206e250a270cd2d067a34ba126d28100d21ed2056c59d0bbe16749958185089e02b41d485a50b4216ac1e0924917d213847d2824d0b3a4cac2d285ab17d20614227815702ce01fc5c28f63184a119474a850f057102b693880ad014a112c7f4818090532d4462040258efa00920ecc2ab0b8e0ad20e1caeb00d903ae2d3819b01d63dca0c7c0c7080101060c7804103b2070a388c917136119f67b88aa4802713b400941cd8e4207344bb89b50b56173c0d8802d056a1cc48ff88291da20f9c80a8c170b5e48ba0e6c0f901f625dc4da85ab039a0f1c38841cd92ee26d42e789d90cfa113c1e883a90b4a03ec15a881f039a4a8451a49d98b5625dc4da80fb01f20f0c388cfc90e211d4e3a99334936b0ffc1314997835622824bbc5ab089e4162481cb5914da06fc48147f98ff22cb45a1445b88b613a24b3d03f0b4600224b1c305183a440425e41c187d2115c0e0495591f226d4672495389c6421a49dc4d1065d23e61b5835b0e91207632586a507c20de49bd87608ff32cb45a747f1903a1fe43f841af91f206bc0ef81dd196d24c60b591408ea304943a8812318b11fe612e82570ff1207612c8257103923e60d783df198a32ea462cd4103be36ca1f5c11925c6006c01783ea911f31fc0908ccc89fb0b7c44788c504b623e216fc4fd05be2a9a497c1250686048c630492797d21d9a491cded075e1602475c46515ca23ac55f4897912e055a48ac189016a2452490d2cb1bda088a45ec8bd021e23d248ac0cd04fd1a0634083d4920b02ac1ca44fd84ba13f247fcac10c0123ce94c8ea891db171c2f148e991d20e0c1c2897c91d340cc4b1429f8b960a7c88e481f8b3a207a472cd6b06f235ca3c7c32d0f1d22164428b7a91c32a7c75448dd81de44f246bcffb0449225e0b38188910b2ddc5b291eb161e2d045b9838708ae493243dcea11d5521e623d9067236907460e88ec9034121d62bb84f08043117c01043199d8a0c62439c525262d06ae0d5891890bb0c1448844b9a31212e436b484380022f241038c7c90734c443f7483381de1f42413c44f01f631a499a475d88da07141c9875d251e108472148259fc62b7a410c4171d71207e2d282a08f270c1c4e9476b9b0a0eea359c3050d662e7a1f5c31507a90e7e1cf83eb243110661c9831108321daa157c28723560aba1fec3fd0b6e0c7422b8ea28eeb0e0c745476b8a3e1d943ae8e1e8e87111c3a1475d904a2dbc58d8af28c7711b431d4743874e2b7a39cc5cb00b51c9e29690008e230a1c54b46efa35a0be2113c08100fa089a36cc307060a2a2a2afc0b50abd1a7e0408b52861721741858f6c88b7116c600426f84de2f8a335c031233d0ffe01683ff0d3e173c158866b13c227641c984f9253637da335c1a70cd60322330c931026e0eb486c80fb1e7a2d221ffc3510b9e19842fa83ff1f0919861a886610cfb16ac227918f0be9198633e802d034e1a7c3308ac88d47438c17c469f82fa0d4233ec3510bea14a413985cf005a05f434e867d09ea2b4a33ec52903de21ea2fac1b10059162e29691e4894305dc6434351894217d44ec898f0b6a21b405881a70ba61cfc38186e9058e438c48d82f90cfa12ac732858b02da002474b91e513c20d1c4f2852d221a428c4eb825106a230040258c8e8cfb128405881a7131e16d42e9873f0e0641bc4ee45f58942263c2da886d0162069c732858b093e0be42fa89d30cfa200a2fac86d03663eca05bc2d7058a02da250c4a10162069c2fa8a3f0cd70c1425e87070e8a174c2eb85b51b7917d605881a7240e4a3473285d3093e1cfc17c8703097a0c242fa886f13ee3a5c66e44a18162069c25086618b5e402a250c5af0162069c78a92071cca1cfc3a2873d09361c0c30c8e5b097a0c2418286610942032405885250fa619ac34ec54523ca06c2335ca19141a48dc9ac933c89433c543a2861919ba27bc4f5816d204a12844f94661816217d424d8cdd13de149c0b6902503de27cc296856704a2) (ReplayFast.packedGroup 6 0xd842a280750dea35dc0a1859f0152168c5d68aa9198e00dc391875f164218bc6b58d6d0c46415c26885e8864f02a40558d0f185e033c6b78361014a3c7c6af81430a8a0e2c3918ad10c560c9c34d848d11ce4d7c2128458864f0c9c6a8438b8286168c2cf85a5175a07f41c5445999ca35b21c5d3691ab90c9e143907e8287050c2f342098c521b3c47c854882870e2c6b880a9041211646b48143014a0c9c0558f1f1abe0e2c6b88545019e35bc4b68ad10c3e18a40fb820703fa1a6c3678d1b1aba3bfc80e8d7709f6145c4b88d6c88b3050c052832701563c7c6af854508ba116456842099aa204942844143814a0c9c0558f1f1abe15140678d6f06ba0d846b68d6905d613dc681845d0412050c39b445d871635c46a8812518e602a4982438b864e1514232908e864f2eb41c583271ad635d449d832f09d6132a193c0a90156033c6b78d731a1e30bc01b80cd1abe15142908d6d064e0e1c1b0872b1ad235dc175823508ba3f3488b8a1a88bb35bc1b08d691abe11660fb820703fa346c6ae80531e590c9e2908d6d015202ac0678d6f1a1e30bc03a80cd1abe0dbc2a2832703ee081c0fe8d1b1aba1db480e8d7709f608d42b186f50e9611747cd86cc864f02a405580cf1ade343c6178037019a357c1b7854501721c8c31786351e02188c36785e9112a0e342b082550c9e116419384bf09e514860678d6f019a357c05480ab1a1e30bc1b7854505ca0d742908c0d0c5e18ac780869b244e114c1a54521819e35bc1ae8545017202ac0fb820703fa346c6ae901d09f60d3435c869b0c461b1c44a825907190e2e0678d6f1ae60dbc2a280c7185e03346af8037071635b41ae855f13be094c7a6438b806e03346af863b019e35bc1b7854501721cac1c58f4d0d92286c316872303ee07f4290472b819a357c03a80cf1ade0dbc05c80a906c21b9c6b48d5d05d608bc1aa84fb0e563ba479a8639168a057c6638bcb1a051cae1759081222e346a373c361173a0bac6b4463b9aee18ec3094697884a39a231dc075019e35bc1b78545017208d43aa86c70dfe2fec0b184ce8077286c01d8d1a8c2703346af45e9946e22522f3c0c7185d15c60928c728abf01d40678d6f06de151405c835d07161b1c0038d668a933e446b645458a8a15247ed8d688a93033c19f8d6e8a8b033c6a4453f879a0ba477b453d8166340a290c76d1ab914269828c7289af0c5c63944cf9a063f8c66344a98aae380a250c13718bd12662ee860b1a3d12062e2841e88eb0ac403944198f4e11d21ddc3890901089629381ef22a23b1c6929145151239bc11243a1a0ca3a62113c2270bca178c267813909e5089e113893b0bbe1714197422789321d641888767089a17ac8b48f7902ee05fc16d822711ae092c105437d9b12119210ac771105904e624c844d027202c40c7837d042a0e8420c80010776326c65583611379106624c844d095204021ddc1390b9e12a420243a189520c421bec4a9074108562548499089a074209cc499089a12a41d0813903a321ac78289be827304e40e884a9093217ac1d0837d089a08544de437d893217ac1be43a186220e8210ac571062236ec33581b111ae366410a8b9d109d0e86416893b11f907465148139034e126422284a91426278c4fa89cf03a20e841dd876b0dae0be43838545173e28c20e8c4a90932113443f413983a228a42548499089a074428f84450a5a1f0450989e31dbe0be425082b50271074624c85eb03a20df62c285df0bca171c7bd41d186fa27042b88c0b093224ec1be8ea509520c44222844d0bd6106408084d70a9207440d78d4510c2234c782882e83a3248c2e381d089af1194296855f156e135c0c08eb9253206be0d78d1e89af351426b441982d2047475c916886fb24ec2548d8886f70fe475d437786ee210c5774289803a4c8a0f9cc6d1b050716212846c833b044c00a413982020c44058851f10fe3222089d1ab036200b40ce907303e2451c29281130a2e0dec14392a11d3a04e4133837d051246ac0d8856100ba0b5c0fd841903e63564284931703891426080887f18e1106616d8d3286f73d6c2c041f389f60a441bd81f286fb4a849a0877d1d3a23da1bdc24106fa3d2c2f88b3a83e7090427d8291175217b421991c71982058416786970d3207cc1bd8e7f1a9507ce12082870a7a07cc25f9056851341cc0f882872542451c0988f6c83e7090429f853d0be212fc6a58ae109823482089c19d050e4a848a38289026207cc0bc811283e7067440885250a36166c01e419d833a46ac2fa419d83e646ac02e819d09e20a9e0d88bab03f717a445a419d833a17b40f99073050e2b8401e85cb0b3a451c0ce81f1254246ac02e850f0a22059c15381fb08e610f2153c1671f1507ee0d884f1110a11b40e2863b1b1e355c518931d20aa130430941f3a35617d40f940fb81f6394a0f9d14702ce142420c84ab0b9a41cc0f982872542017429091c7027a07ec72b82a7003600bc2d38acd0bce21fc80084d3172d14860be934300ba10643ae450988324d0c0ce907303e246ac8a3805d0a22484c29085ed0b56072c05081b1005a14240be92a3116a17a44f189f514264bec51445e9a65224b2290c4190152451c0bc813d005e0d4a284c1b10b5621fc5c68b9120aa142220cd16d051346ac144419da35606748b6828980ba))) (q (q (ReplayFast.packedGroup 6 0x5546398d490242331c04680db1ae6055406d8169023a046c14f81350c89036e0b48f3325de03a414f882508d902f66af8a1b25da3572046c00502a231cc0928d710186052c6818155000e35ac1b68033175a12346b985ed02be02346b4804d1e7e0a0404b803b1abe08643118bb71ab90236002814b1a06054463981251ae212346b98477011a35b42138954811b00140aa8bad0bda030c0a88c730296340c06b813f000e35ac1b68f071aba3b846b34007800a001c024c2a518e5009e0248f2e800f048466381691f8100160038d691fb6001c6b480871aa2331c0908c73079a00140b38d0302d635cc617837f1ad635241f080271ada0bac77b402786ba2ec2002c0871aa2001c6b48027010e331c6178033024231cc028808d03020624726813f091a340c6b980db000a35b41758f36811b001c6b48087198e048463983cd00a202340be8106811b009c0438cc7175a00cc0038d69024231cc6b38161185e02fc0c1813f029241d468180db011a35cc1b780051dc235b46ae851104260052046c0bf00ea00cc7ed8d6b06da3b846ae82430f4e02846bb8d6d0482185c84b408782d21ab2013c027009f35c46a881251b5631ca013c0071ad20dfc5d680bd198e05a40138d491aea0ba41938331023a207c2654027810e04fc61780371abe009c68d8a1b1efe3c9c5e24027800e35a40138d6d05d6445a013c0bd198e05a4043813f185e00cc0038d69006e357c05f835d06d6425c046804f0c5e15842b18a5b1e0235dc01384f31ad612fc7ac40bd800e35a409084d6810f001c6b48d5f06fe021c2b085631aee35d40138d49017a03846638121180a31ca070c03302d2060c0708c7303a21ad427c40e181ba320a043c0071ad2021c05ecd711aa2049473e8c72810f00cc0038d69175a021c0348a1b139a30146398121198e05a40c18493231e06c2043c0331f0e35cc1b78d75000e35a46af8c2f00ea0dfc0438d49004e35dc11a8199022202f40fb80d38362346a043c037017e2f1443086270c521a24367838d071e11dc043818505ae09a2046c0bf2716022a027c037178a188431680bf01163d3409f84770305001e19f8c2f009e49dc0468361017e01d45d68d67000e07dc71f86350c5a1b3c3a4838d08ee158448a80d31eca05640b48639198e354411c8121042631cc80685ec81a705cc7b340079ace02341b080bf00ea00cc003813f16ba18ac31a86cf071a158413e822d04861bfc0b0815d198e340c839907e800f359c0468361017e01d4019827901a61b2436386cf0d6e18b45ae80e104ee09f41168243048e1bfc0038d5d1aee05840ae8d731812331c681921d1ad903865d68d6700ea3d949a4815902d23b8c68186411aa205041208c731aee40341e740d38e920e3423b85610f95013e6178d5f01a61a846af8c2f009e034e1b0862f0d721b2c3918679139607dc0fe8d1b1aee35740cb876d049607d46b684fb2119013e6af8361008601d47808623112a17a450d81df01c231cc02780d301fe35ac6d58cc702561bd449d8d76825704344e040ff98e60b841b68323061a1cec18785bd0766127407f8dab20d20524663870d1a06056c37a84c481a731cc01780d301ba037c6638d0302b61bd46bb8ca51ad60b841b683230e760c3c2de84a7096e1312070c121198e36ec7fb408d86e20dbc6bb8e9b1ae5014e1b0843a806700cc6b980a90156343c0668c2f1abe014c639808d0cba03841c58d0302be050406b812a81c3023431780a90156343c61780e1019e35bc71f8c0d1ad203ae7348d6c811b014c63980a90156343c61781430a8a188c4b68121064e331a029c0e1006635cc0a181cb1a06057c0758053015202ac6878c2f00ea00dc0668d5f019e35bc0198d7306de151405c8a1b1a36225462182070c4208d4117862d1aee3574606808d0dce35b2075c0cd1abe02a40558d0f185e15140678d6f009e014450d8d1b1ad222541038f271c7d038601981430b4a033c6b78425031603ac681843f0bd6031c617814118e603346af80e1009e014450d8d1b045635a41038361111903860a18425031603ac68180c7185e050463980e1006634747ce40eb8bce184c0a182b71aba01e46b38239006635cc0b2825103fa033c6b780331ae60dbc0a185a30b3e16942a280b9175a00dc86b8b210c9e286c6b6836101d635a20c5c0cf1ade00cc6b9836f0286151405c80c7185e01d40668d5f006e068c1938cc704a64c4c681838b0112359c0c5862a84a700dc03a865d0cbe188c31880a3112a094c044432781ce3fda0d1c0331ae606660b28d6680a706640da40338286168c2cf80a9175a0c9c6b480331552331c6a88121091a3d246394033864e35a405280ab1e3e357c0548d0f185e050c2cf85a50a8a033c6b78bad12da187c33b845906ba35b417584f706aa340c27d80530e6e050463980e100a200cc3cb81a31a3642046ae4053828602941038d1b00a63cf222cc54512da188431681430b3e16945d68ad10cf207dc8208d1a864f02940558f1f1abe02a46878c2f0286167c2d28545019e35bc5d68361064e340c22c8fd715a205040fb820718e6346c0278f9688b30c9c68180a90156343c61780a51e3e357c0a185a30b3e16945d68aa9198e3544090815b091a31cc47380e11ace08cc22c81f7040e346c3cb8e81075a005222cc0cf1ade) (ReplayFast.packedGroup 6 0x56c02c8d5f007203040088d71092e00ea008c33d07be01b4008861e80b31fcc0268f3b05dd015e0138d6d06ba0d6c6178d69009a1f243cc813f1a06030c1bf804318e600146a4803900da027c30f4051809e0e544588094809f01647af404b8af615bc049403f8d6e3394212846508d9009e01386051ade0144002803f1ad24d4c31180c30096331c7f181691a0601dc045836d010600cc354822d0415012e1b6802701ba001401f8d6926a6187c3258623018600cc3b08d73091a4d7c0508d03045a01dc0ad86a8808b1d841f086550d5e3f1201fc027008631cc0028791185e3e446b580451ade00fc05f81411a0635240e1861f1fc6331c40e80571ae501163028027808a35cc0598d0301a630bc6b8834700662eb406d80e3018235bc6af80df1faa35ac19e8027027e0554027857926a9009e1ed804318e600143f980b11ad20ed4013888a808b010c63980b31a06035c0698c2f1ae2001401980e11ad2011404c8097027e007c7cf824906a6190c04e84251f7101160218c7301c235a402280b31a06035c03b80d3185e001401981f7017a007c02583551a3613ec050822d03d635740c881e70cf6188c306935305c235bc06f8d6a817b03846b4804318e602cc68180d701a630bc6b880050066025409f8f9f0c8619640aa80e506ae109405e40e5975a4142070c0d3185e00cc5d690c50862414492940b381a630bc01980eb1ae6038409f8ff5016503860708d6f1ae203ac6b984391cd235a40218c73000a039466380d51f3e190c35292391cfe35aa072c0eb1ae605bc072929d1fa503ae0708d6f068e038e06180da81c3034c6178033175a038421980e3027e02546cf801f20a20d52071c0e10866010c826803301a630bc6b88c7301c602546cf87f30802007c6b480b106aa0ed44f8888681c7034c0a58c2e81c3034c617814b2419034e6b8804318e6001405d8f911ad60cf44b680e11a06050412480d30d2e35a2070c34701c235cc21c8f8d008631cc0a2803e81c302ec06d40df80662eb473f82f11f5a0e543bb904281b735b402180db1cd2413418840db9ae2010c6398039000a35a41a0806d0c3e1a94445805081130e542258310807f010c63980db01be35bc05f804318e600fc00280891ada425c317864701ee0ecc18840899ade02fc0218c73007e02140028f911ad6022412640df9ade010c639803f000a35a45ae862f0c8e03d406ec04318e6036e06a80d7099d034e0218c730282035c30f8659017b022c096408d8c0a35c2045c15d1acd02263108ed701e901467c88d6a809f010c63980d706f200141ed8463084a39a46b4888b25a23e7a024d3531e8223e2021c04301120cac6b54043811235ac028804f008601241799061165d02260288d69009e35c4021804908ee001419a80890766112c1e880e31b56331c1ef84110dc61a94325881d244e1e546b9853d1ad902260448d6f063601246d58cc70116123c472408b8086013c6b880511ad20cd40248477000a0f7c7e286ab09aa1b943ca84151a0602c406f8d9880a3018c6b5804f1ae20cf4027808d1ade010c3f98c2f00c635ac0288d71000a25b430f86250c961b9404583b3020a037406f8cc71a060f7c3ca408b809e35c40248477000a1044045408d80c635ac044c04f011235c2031c0511ec1013e031804f0a7e35a2027c049011a018c027836b0a91018e6b580bd1ade35241b6804f1ad20f340278d690186010c0248477000a00cc6718ef7185e0bac4b68d6d0c520d7403140bd892e0122027c043009211dc002804f26a63d043a44043808605446174043808635a409f80490292340c045800502b602f424784971ae635c45fc864d0cb64c4c212842701d502f604f8d6f01760014315861f212e25b46b68f911a91024e6bb82351abd010e05d80431ae2012409f80051fae023624b8d6e8087010c045cdab198d010e04683df1ad605246818043027e024c36e808a813f1964848409386be1522046c049008604fc04986ab0c6202345ae808b1ad635bc1af8d6d23de39fc0248033175a34c41cb4093800a13543ca81491a05023691c888b1ade123c6b94071800a01c44b68a5b26f2024c61740118d4a192c19080110229013e01983611fda30ba024c049083635c43058049813e35ac7ed80491ade013c6b8809f1ad635a482e808d000a08249a9409f809e35c40248d6f01130ce404489c0811b11e473b8d7281130f6c1ef8d7302e2331a027c0491ade0f346b48005067e2002024c0330729009e9ad8412800f0cf41ef935712d900160278033000a35bc24b800716fe060a003c0051ade125c1c9813f000e30bc01b80bb00ea00146b785611aea045c2bd8d771abe08d401380890c5618cc344826505ae3c245608159177635ca013c1f7040e034a003c027000e05540028d6f175a00ee1c98fab1ae9009e003815118e600146b78497024a35c2003c0051ade00cc0038183092e35c46a88125004e31ca003c1690092331a002c007011a001401980db0306124c6b88fed0ae1001e0468005054600cc04680db030202f404e809f05ae2eb400280071ad607dc2f68f99043e357c50d8edb0075036e0038d6b02d2331c0b58d7307c20dfc6a489c0817b023400282a3175a001406182d7000e35ac1b68f990bda346c10c821f017901260908048811b001c002837f02a2)) (q (ReplayFast.packedGroup 6 0x46ac02540498b9e0ffc1318049100501662e782f9009e127c02c806d902e10b48b540598b9e01c4407804f0ec605fc41440498092205c009806c809320543ff8059101e04542d8880b070e01248504059902a016440283ed100d016640a87ff00b220242238c1b0f6a04dc8a384a104c5016602c880b070e4b7c296854f05f2127c47140598b561ffc027844b20a21ed2028c115101e200c3ff880100a2105c088405180b201442a5881282230c143ff8ea510261fb41c2825d261e034c74b8110822b200440187ff173e1c1c38187450e52045c08a85a922f6204c3f787791835045e3628814822b0e14024856881eb03d4401411185f2127c4018ea90a5a49b4400410788ee041c17c87ff23561ed2083c4fb020b0be424f810500ba3aa48a087ff0a5a114460d828705f245b415d8809025241b4401410580e2203c96f852d1d8a204c40582f920e6078c98a87150e5206e4401404f902a26d4027881701ff0ad439c404f902a1ffc038880f05f2127c4da85af1e2a025439f8715009e14c44098801060e20140e68c1a80e3205417c849f136a1b1439f871500e2036440b4071902a1b1439f871505f2127c4da8539009d01b640a85af0fde01c440a804b8f6a022c3ff40138ffe200c0258013101d012e0f7934f0a5a01b2009c815258a2002006c00d0026204a006c8010fda00344064013901a200400980ff102a17142768ea500960f9c1bf8383158a202c17c932b093e2014331880681ff203418285af0ca20254402816d039a02160d880b08097203440083050ec6012c40a85a90b8a3a942f082ab050e021471184e31b6a0c445e983c901fe354a042c04b102a3a942d4880d010a041424880ffa31e034a042cb7f1e11004e40680ff00ba13b47528013010a041c0d380d326de14a4139883f09222eba042c12f158a034c083400d860a0e141db82f90222069c06981bd03de0214707800c82230e141828963261e14b412c91e50fdd041e40680f5102e03fc02e87fd0fda0be487187010e061c2c394887d101e041c40988351001041e40682f921c61c2437e810510163a941f3880125c248ca082c4ed0b8a4cac400880515e2201a07fc81507fe00b42d78113034e402a07ac80d01ea20541ff802d20e644dc08981a703c614b438c82f881eb1fb4406805d01ea1ff207bc52705f103d607a8305100103d6754852d01d6203c2a585411026200459482f881d719c483587c281cb14e443e926323ad038e14c811881c343b42be40df892a122409c858081bb485c931828a81b74c9c44e40d7a0aa28aa06ac1fb1745034e41c880c817b07ec69e40b3826e14c414d859103c60d1c42682be813f0fd422b9070813b03cc4c84097944e273404989f30806175c39f921513c1024e4f08093143a204c20685d70e8e1bf454989cc812b486c17c40938126273420788128127024c50883a7144e02544cf89b507fe0d444db8e550e7a396c71b8a3b1fba11448184095944e175c39f8703012628444f080950936127451785cd050e2b5204ad11b1399024e21280931476289c75b8095050e005c50140959476267c4da83ff136e49f45f7852703de14b425840938126289c05881a706a2175c3d1873f05f21c0c9a1906f145d024e283844b02fa175439f8a270e2a26dc2d582c31256414417c89b5011b127c06c408b82260ffa043c1bf000901c617c91df0fd901b640a884523561ff202cc0510a5a153c17c8801093e49b44014051900e4354228880d100220148c486d70e0e014402bd121058a0be43f592e70f69014640088051016106c52e8ea51025012e02582630b9e0ad42e6805a809f3b9c282404b8d3a173c15a880d1a7a05b441c404984ba1fb2022cb6b1e51010e22484a0807f00fc0d884f9056a34f201fd27d0e2200fc12e9280807f09ec27c82b51b5d00e66b28499143500ce0ea85c92269009e63581df190100466e581df1ab5001e6c68e49098238d2002c00700660cac179803f1ade009c0028d7302d6123c63b80110305009e01f8d6f008a35a41a0808c800b00fc6b780070656007c0218c73007200140198bad004e25b46178f21009e0bbc7d78070804f27040138d6d06ea01240228d6905c6001430f869b0696117c2328830809300fc6b780070656007c0228d69004e35b40198bad06be0144617403f804e35b40228d69000a0cfc9a980490c3e188423b869b007e11946728bf51ae501167ed8007810e001a008cd7100860a143054007998e35ac0138d6d008631cc00280390096001c0089226800f012c0218c730072001c66380d5004e35b46b582e506e601ec0028d49067a35c46ba81171aee01146b981630ec23ec43268655031a1adc357834d065213ec881853b1dde030405d8d5f185e084492f404b800e331c0138d6d1ad60dcc1f083df1ae635c40b5848d00ae352418e8e731f1a11cc6ba8561084a17bc08b804b0fb235dc19286ba80af12340b5804318e600e40138d6d1ad600140228d6f018601b430f869b090e1f62022c0330075001e0218c73198e03540138d6d1ad60dcc002803300ae35bc0038d69220a011401d8d7280231aac35784d50c5232e45994007998e015c6b78d6b0022001c617403b891e0e52003c0271ada001430280071ae1004666380571ade009c6b68d6b06e6010c6398005175a1fcc0a581551a06) (ReplayFast.packedGroup 6 0x49a0a0c1530002112c259409f82aa054c82682090002004c030809f021e318c45488a1041e050460f87c910ee39ec55e420f821e32cc91e8167026a30f435e413b80022c9207ec00102a616a422380fd20ba414409d42098002217a0a9c0130002082408080611d72054c44e810f263e318a0aaceb9263d054e009806107de2292000c01300c20004086c3f91141027e75c889c8003009c00980611d7216a416b82db263e05e40be820f0512043c08688bd0002027c0aa814b1f4a030610c82bc813f018475c8027002605f416b85a905b64c7c14488bd021e49dc0b9822b107e149c45988c1013e230c2e18c7b045e4502000c8b90f1a07dc09f85a905160a641168c4b0242030411980011d9a054c1c0936f0732315a14cca6b190a36c40a4933f196a341c6b181970cda3652116c74d045a08c411987891af10a260fb813f19c2333c1198289197e0a2c3a68c1e851708841774289846604fc0098e83183e054417782191646223a107d31f027e004c0d8820f197e338466782331d06307c0aa8151218a0f646a28cea841f043c44e406180c2229a038c2db00e102763fe809d10cd075e0d8827309e503ae0df899280e31d4468f4061825a270202bc1d71b520ae2013ceb918ea018401380711325009e030805718ea3ae4013889d114203ac009402780c2015c63a8eb90026083c09a817d004e021c134c0691319009e0e98289004d083e63a8eb900b2018475c808704d101c603888a681d7043c18e83f9065e33c49528ca2804f369c6f6802681cf36ec84940df85ba083c15c406d84e6037a030cc75139204b4457405780ae31d403082cb18ea015c4e4806113de39d4519806d02fa04d407389dc80db015c63a89fe80c3178c078859d1d72018202bc5e301e2167475c805700c30f546da80610025015e03680571d7231d402c8005037e2292036c0eb1cea015c45b81bf18ea3ae403640eb80ae178c075828b0532004c1f7810f010e2b2c66d429982fa09e442f428b81d605f4438827981e6004a075c3b300ae178c2cd8c751d7209e409a88a7051627044fe830713fa0fc40df80eb0a5a14e417c85250a3a0c440eb8d7c851713842f2427980ae3ae409a83e908ae004c08788831bf509de86492a903a5015e13b85e301e216b463a8eb91326266c44e898d13320c7402b82791321015e2f1859d1d721af41ea80571b6a018213cc307097109de73a8eb9134509a64c689990d66263a0afceb91d4a09cc0af8d1e84a720cc195424d83b24caa125cd9305f1085e34682f90c1e092c93f85ab089617b44da824d0162085c839424d84d20932125c27704a6092c80988508497092c1298277123e0fec3fb871d0ff509de009840f08c909a62e789b50b963f24143873906160ad2129c25324fd09962e5914720e644740b78a530bfd094e2e7818b0c1e112c4da85ab049a17b42948e5e849b093490d85af10a1093657183050fe9092e307865307ce173c82e82fd251e2b8c28588510b5e486c4254249848e3aa2122c149020109060df8a568473231c4484235943617746b2422f9f6e17fc05581810305087e38190e3034e02c206fc49301bd084e12e92d284132294079885e840f44ac0fec3050f2507d667d81210209079e7df909a8397115c1f4847c8387113c86c813705d60d5462f92b48373165c275404f82ce013a0d1c5b31c2506666d3892081cf0c0c3ba40e38b664cea067c0e701c500ee067803a83231494532418d94c616fa0c5c097147106060be8ac682e30a5c570413d9b7604f20b1c90914e5057e6d381d711b5057630c86c30e0e446c182849b1221056e0908cfc82b34afc8eb81458b160be20a1c1bf0556001209cc5c3055d04d645589c5025b01a4009412b8ed212a208bc28724aa3fcc8a34115a46a1552088c9891225041e12c825b119d041664685dd195503d66918d3d253209142c1932480e306fc036c00500b337b416e4051a0b6105c59a404f82962c72025d2dd2581012660c851a8027003440680130092204a009c00d101a004c40a80f500964d3402c806c801b013c402881710062034006880f100e20048c491cd173d013e4018801102e0144405880d001a004c40788150b6e12745cf8701100e013c385831d1042131c3fe81bf0fd90146400881700a22032036c07100da205a038c80d05f2200c2d488051da603d440487ff0e4a306a036c06d100a201c4058801083601c440a8013101901c6752880f07fa0c1c406406d901a204c2f792e1100a202c52e880080b31ffc5c28c1a80af202c028c803001a203c3598806809f0144407880d0096205c40385b9100616a4400804f173e2014380844b0e1614d42618c0f10250146406804b001a205a027c8030ffe49e436b870700ad012e07a8050801b003440140498026205407a8051002620542e1880b020e426c40585610ffe0f9c464813f0092200c18f8801100e012c712845108a63844404404b860a1bdc37d87030d82186425e83691ca21cb2024c3e71016004c40a88050b12200a009c5cf0026013c00985cf136a01c440782f9093e0124409870f00d9012600989b500b2012400982f9093e16bc78a921b0e7e1d1438a86190a6e200a024c105102d004e0258013102646ac02440138222004c40b8e8f1929044608888130026210440b40138b9e022c00941118092)))) (q (q (q (ReplayFast.packedGroup 6 0x105c3d640ef841a2802025c0f101de1efc3d8800107ce01dc03d80130f5e1ea41d184531e4a012c37587a10dbe0aa41bd87b725260eec3dd40f181de1f943f087db00020f9c03b805d01ea1f1c2e1860108a203c207ac7e700ba1f1c3ed800107ce01dc22f80f192521dca077c7bf002600041f385a900ee01d4077820d22b61e0407981470cca1b541de87a906061eaa077c7ad041a1f4a067c4d3153d01c6874807080170d444da80830b56113c82880cf00160ffc1a8808301de251449c89510b6a0c142e983e30e8a25ec30c81cd12fa23a42b4825d047103be067800b07fe020c4a083ff0b6a03bc37c8465127a255c164874e81df11441a889b507fe03bc078894f12ad03c62e9873f0e8a1d1c38186c10d621bf41a2901481df119418283e31cce26ca067c00b06a226d4041844f0b56033c4a5893312ba16d420485d30e8e1bf482c88e90905033e1a88083089e16ac82889b4813f027c48d4083810626d41ff800b0b9e28b406780ef151624fc5208a810476149c2da838307c6175454c873f0e8a1b040ae83631dd62a72077c3ff096a29fc36c8734819f0ffc2e78a2d151a1cd44f540ada2e6033c7274083936a0d441ff8135015a020c4ea804313ae45cc0d180cf82520d1c4b34083a51a174c39e8e5b136a0d4425a89e71322010c91d89f71d2e2104041409f8086275a041c9b50b9e298c0c58387096a428414789ee8017002c04182c7013e2202005c09f00160b1c0458f150e7e1c0c0fb80f0813f002c1ff81f70339002e04f85cf01de002c15d82870565002e0fb80cf026a020c93b8015001604a4944917322e903be04180cf24ee07dc00a800b13f611b42e7927f084237ea005c3a7075a04dc00588271e79039e0e18d28819f039c0678083058e07dc07788811e2a1cfc381811301e31dec35140ef819e07dc0ce80e783ee02b2067c5cf01060ffc0fb82c3145a4054953928b0b5e468c2e840ad935e4a9c25a84ae810702b409a927f0bae1d1c37e808303ee173c1618731095e12d44d485ab089e41649b9818a815f1594324847a815b020c04fc1f70c79020e09a808324ea175a041c5cf07fe020c0c591370a5a1cfc3a287030e2a186496c8567013e4d0c0569207115d02b61ff91370a5a173c041818b0e8a18641028566813f0be488886a281070ffc09a91370a5a099c17c849f24ea175c71c873f0e2a3b2a040c2c50f0101c60408083015e3f1a013c019004d018605681db03e5014e5b481bf14e101468e1802986a24562013c029004d00e691081b4804f17ac0da8972803b05ac105400180e217142ef801d099a136475c8027075e4b2c0008ea500a20e4c029831100c2182c2d4876706fa004c4e689c7019e07d43e292a906223c640e79007016a23ac55c84730382115c2b18dc6803b004c75c801d1b760464000805100a6182c077401d804e014402980388003014c080815101e2009c029807101ce014430581011d4a0e4c18885c50bbe000475c85a925960434266876713f2271c04f810303560074111826b039d03c6013805301ce014401cc00105b600e2077c001004e0b6c63c407180e213cc038805300a20004030860b06220e4c41689c7139a389c55c88eb0d7e21ba038c0530622014c02880011d7201c4077860b120a07540788dbb0362424c1398c79002503c675c802700c2014403880ef065e24140ea800105b606ba077cb7f023901c675c931f00a2014c30580011d72004c03880ef1b4e36ec0eb909318f103be009806100a2014c30580011d72057c0788cbf021e09a2038c01300a2000475c85a90bbe20b4097859d131a27240d880f1037e03d2029c05101fa014c038905d02e6499423680ee80e33ae407d8071075e04ec965805301fa01445b884e3024e074c75284cd13723f9c5fe8e690a4614ac111809102a2394c1424071804e014c75c8061263e000416d81af05d240ec03840fb9d72009c00080530bbe171427181d305b6359205fc1bf1319014e07e844f0b5206c433590d112a644fc60b80fb267e3f9c7cc8197043a03f422785a920a241741ac899d227e1c842ce85a503ee01441c980bf11de11b4195876700a638bc1b583731c6502fe07e830b00a227ea029c0fd182e3ae498f83b3000205040a980531b1607746e14053827e02fc71f814900a618ac65882e30dfe36fc1188d8682a730c40ee8c3a828335fc0ee8db881fb05044a9814101fa1cbc34040fd804e176475c80510282004c46e80fd05a616a439783d507d616940c78e7b02a60d4c1cd89bc82a739ec493414181fa0b4c02880ee80e301c4009413b89c63c62086c5a92486171426c85de81fb16a407e85eb00a2111c4738e6a81fb03f4086412791e63c4c0e740fd8a2a2acc8ed83d280a305f407e812700a2112c0bb823c824f05f407e844b021b47b425940fd82fa3ae498f80611d720c4400980fd03a2027410383f9193903f675c80610026040407e898d0d4e26fa07ec069000103c60348c3f123103be0308027002604d41fa800105b645044fd8cc8819f4b8c06785a6813f009c75c813f00020b6c0a881491a7e347c6978c2b1a024b2c4bf8d2680030184009810d02a6000400980611d7216a409d809f254a03bc07e80f1078a41441ac889d049633da078c09f027603f4078801300c23ae40a0889d021e22a409a92c10cae) (ReplayFast.packedGroup 6 0xcc02d911d010e180202dc033083a4d1c00780770b9644dc02d828720e6155408a81811ed205c426984df025e108c8278ace80ef00cc03b8181010e17fa03bd34708e900ce2e186010002017461b92ef091a177416d8ea924ee24c42d4800f007602ec7c18181086e111c7c38deb04a6184405c80c70066110c07e854b029e242c040819d24d20c5c03b40fd8176170c0008f830fa6180402e8c3725de17742f782d7045e139c256890b08ca14ac88b8b0d03ee35944838dc504660984341868f05a2058467e40bb8002170c61b85dd258d029e07e8c2481031da43c5819d05b623cc6b24077844602ea007ce1d001d017e8f184211e19009e619805f03f230e2007c077001e029c01e82dd17a202f40409051004e2f1a05ec1b10179029e03b84f4801f01dc27a8077001e44dc158400f821201dc158911d1ce601dc158911d02d60b6c0ce8787001e05fc376400f8aa601dc158911d02d6343c08482db007a003c3c381fb0dda30b46a9817910c6029c6b290c9000501de00085c31262017493b8c3711e617fc0cf8bc70dda177403b81790362187206fc15b195902ee0b7801280f301e4158408185b6020201ec03d0b9e0ac416e8197005900f60e3803d017617d406f84e90346167c15d80b1268e04f20d1cedd1f6d06763358331222e242a0cbc2db21a202045e340df8bea065c09791990a52037c7a993471ed102ee05d85c90b9e3faa05dc03d0e1e44740d48f930176108a0cbc4071d8a4bfa067d3470a16111c9128f7d0bf608ba01ed277086e142c2e78099032e17fc158811320e60a1c01e8555042e04540f680cf09b616ac20e8bf0832f026475f40f3802621b407989d2831f2dfc7a2417791322cc2062c0c506de05940bb4111818a0dbc08841779ffa0442070c0e10afd05be1bb888882c706c48b680b082bf054c39f93010e06049c25e90f91142035c452865111450576492891d123e0fb448d4155889a45a20a9c5d30b66175c10b81530b624d0c4ff41539e2a464c2e9415184ce085a0a7cf63025d012e0258bf6828f012c25140a38096028a088c04b0c7d041e08881071292097444d4141a53625aa09dc60715ea4622093c1fd05a9043622a845f14bd040e09688a881fb17743ad40fb96a20aaa07ac001213503be20b800081d7000454d40df8a9a09b42bf40c18b3e0ae44c385c90ab2180c9a092e4817704f48a3407780ee3a5c11240ad88ca285203cc079033a11ba02fcc3305ce08046954037806e43dc3c58059263e0b747f7821b042220da01bc78b263e43dc02c8001269600dc20b817d02020274649403785ae07dc02f800121ee1e2c02c8c47006e09c4056931f259e030429389f107263f9c1e48f87065e2ffa01bc0bb006e001452d8daf116608c413086870d0a188c31686370e460e147f08df681831da42ab812b179e2b9c85d878e815b43dc3c580590bc2167c98f934b117e037c9bc40998b96170c043c2b10103020428585c90b96016400282dd019a170c04380c1015a1f4c04c805f01d5026604c81b1005a28c40fd81bf10c630a2075c5c30b9213c450f40ad810e17242e5805905ba170c05640c18b92172c2e1859322b602b698f88752695021e2e585c31342172c04340818b92172c02c82dd24ee170c0408177263e3a74278934b1342021e1ff8998810317242e58059000a0b7412885c30b5a02b422886030a5a0204060805f01d6021c8d88a70810f021c8d88b68810f021c8d888b281d703042e585c900b202b402f85cb0b92170c002808107fe4c7c278934b14d21bcc53040c18b9617242e18059000a02b404082dd08a2180c12380cd1f9e09f42a38217149d0206518890302c6114c04040ad8b8603ac45a85c90b96170c02c800501d602b406081bf134103ae2e585c9015a332c09a40c18b86172451881350de62832056c05913fe001407588a68103299c04388fa80f70494009407996a244dc839817f0f4d01de22d807583de38648a8808f057a05bc376404b80f20b0c02580770e7e174c2d9879f00f646ac03a407b809601dc39f91d50f4101de06080770dd201d403c804b00f604d404080430f5e02b43d8407b836601d203bc7ab0f661b0407786e900ee01d403c82c3058a1e74021878480eb03d439f86c10f6603ec3ea807b00ea1f3c182836681f71ecc025901b0e2e1d0407d40c1818201e207ac0fb009501e607a804b0f4a022c025807901f7085c2eb40f5809601e407a85b30fb903d62e9804a80f31e9439f87150f66406c03c40ef80f601d482440798096022c3dc407780ee01ec3d6900f0f61012e02587a501021efc02580ef00f103c62e3803c80f301e43d280c185861e6a03cc0c101e201e41ab81bd22a2144c16f4079818203c4558813124ca030403a807b156201e461a8c49026207bc07880f5029a4dba07ac07500f601e461a913b08e2315462985f101e903c6060807700ea11249b7813700862ac48f78c23238a494c61380fb184203c4199846481f7409c09b8ab123a60d52078cd1d02d61d0a060c5a901e203ec060915a81f703ec2d4807700f601e41ab8d0504320bba07ac7e701ea1f5a07dc1ef057903d603b807b00ea1fa43f187df06ca408479240f1829e16a410685ec8097012c3df80ef00961efc00083e701e2083400987811f4a03cc2228eb10f6103c602587bf0002)) (q (ReplayFast.packedGroup 6 0x2368b4808d00e1026600180770b52456c4354071938e004c03b84650006274409a898d00e227047d284471386335c48740718132263409a807108ca01dc05f929321ee03040e881011cf6020c64640c18132000c03b8fa500020f9c33381270726020c4ca40bf93a216ec4df807700020f9c00185a9017e456c4e189bd024e115433a8da10da20d1c1a48e5b05f21c9c2f940bf80ee00042ee81d102020c440938c9e815f000c7d280768133269451f81351142263416482d700e2000c03b928b22d2271c04c89cd1d4a1bc45c283e7138626fc09383a0813305643ab86190c36051475a4071939201c417c88a1138e28fc29c80af00ee01744c680bf0006170404c8273139902be8b48a3f00e202bc29c82f8815f01c4057807700061bc417c89c300ee271c00185a911622e144de81271dbd02be06084bf08ca02fc0388a3f00ee27342ab8ae71142031c15480ae818f01dc0018a010726020c6fc40c180ee000c50080c700e203044e68a3f0192033c06e89bd00ee00041f3846500e212fc57389cd147e039456c8add08aa2bb443c40e5939a12940728ad7090a2282072d0f5026903765438a83150a43d453f40cf835a28fa064c0030de201da063c0710182273451f800300ee16a45288a491402293487a915b1495030651f800300ee16a437880c71496030422a88b11499030603b80030de2031c5258a3f018214e44e3849d0b6e44641a48a48818f28fc060853900ee02fc45089c700061bc40df85c101ca03741398a831402115454240c185f201c623289d1017e01dc0018fa500e212fc0f78225029a0af2038c0bf08ca000c03b80c11f4a01c41d440c1818e03044d240c79142031c05f84bf134a01dc000827311b6432411a40c780ee271c05f80030b52031c09a89bd1e063f9c8ad89bf1386137422a87011cb646ac7ee898c818f01dc05f85a9129a3c0a060c8a101820b5c14884bf1b4e050a060c0bf2356263205fc8a1138e4a2c05f89bf123201dc00083e7000616a461f82c710d6456c4e192fb137902fe0018fe71ef102be4d2853304ba46ac143903905f1000e05789cd0006269429491fc815f15840018077134a28fc945852705f2271c29880af0e2e1c5438287290bf2447c9578451024e0dfc3ac8082815f28fc001928b0a4e0be429889c70b2245a40598fdf1379016612685188007000c07b88a1000601dc00082f91232149461f89cd138e06c451f82c704b221ac02c80ad8622049c49a8d3480b326f403b800107ce105c76081351a764a0c6d2400389f6023403b85eb015a27349b789c7114206c44cb805909da4a4c00982db1aca1f340018c6f02424c7c6614003854a000c48c405980ee023405689cd114217ac9b781b1138e265c02c80770002177445082db00ae359202ccd3d00b215dc50d40ad947e271c046898d00ee00041f380ad0b1e0a0c4de82b92416078c4df8599082e04d2056c5bb0bd601dc4de80af015a1144423835b053902be24f85310002443c8dd8127082e34ea056c9bd068e0d244e1843d10460e74093882a813313ec2b085ef097e155c298807709e604ac02b80bf1b21023602e8077939e023403b85250a4e0324089928a80ef026404691ab011a02644e781e100ed02664e7808d2516022c4e3408d85f2273c51f808d138e26d40a9821f0e7d02364e789c7136a054c39f871505f20a1c83e89c90e06447c2d787450c3226f4093926b039a2732041c141026901f629887170e3501de4e3800b11620d42024c04900fa017c0a9873f0e2a00f403b407d809200f42e7877f00a101de8a7808d22b1012603b803d009201d42e7803e80eb017c27d813f007a173c0fb852703de3a5c03a8c010452431c27882ad1b3a311c002823703263d5a03ac07d00e9012603b805f013200f4024808326010266021884080ef02641338076813301dc01e85cf235600fa03bc049152a01dc01e85cf056a0c6203bc04902a61d1c37e87450c32007403b89eb13e610ac05740778092173c0a9873f22da451c094907303c61d1c37e87450c321c54374801d0bde04d40c582f9015e0e1c1c480ad2156276c228890126290126043807701320124226805f20a200f474b85cf09de4e0a024c049007a030204cc077003a031c04c8fbf21d605d2063c19f00bd026603b803d02a2099c180407780ee021e01e85cf01fd01de1a8803d22b1007604c808700ee00f400e80c1a60212bc1f6928881770b0c48d4077803a170c03b40998b86172c02f801d140a28a417c839f139d017e01e8262809300f4953401d8b8627d44f6801d0b9600f41318351089a164c82892a6803b172c02f8083003a16b402485d50e8e1bf409a937313b501262e5805f01060074024803d141626c48f191548093172c01e82630b8616b42ea873f0dd2285c0248525031501262cd809713fa151c02440878b3e408a03cc49d094a2dd202fc01d0b86017c4fa40779452170c45a85cb0b9228c450289a10276273a02fc5c3140a172451889e314521274331405b802a360200ec5c30ec9003e93b800f0a1605f40bf80990c023b7400e400f8066016c007805f0c0206042ff400f801e016c2d59347006601cc03b8ec5010e17fc7c180cf00f1021e8d9807280ef4d1c0398deb001e016c0198077086e02642d585ff1f6e0ac4040c28707e501de06088d080b7) (ReplayFast.packedGroup 6 0x47fc9b284ae811f033431e844d0b9e018203ac0cd0082000c31e928907ee06dc03a80c1011e033c839842f0f9a143c89b40cd801618f494480cd01d745b406040cd935e002c8e09172811f405478a9289002e0a1c020406d8066423a030c13f007d0116294806c804737746eb84271a1100660c080eb00323f6c022808f228246345a88023091e05ec06680610005033675484d301f500668c6801902fe0cba00cc139011e0064000827b1cea0aac5a88023019a000a09cce750002023c1558b5100464634752815d00060cbc0158f390722057c07dc8e1039244a2066ce7500020aac8c6815f052e0514279408f8032000494040458032000431e40238362006600c848f2281006601180450031008e00c802312a600aa011c0230b8605b2011c019008a105c0b880028033008c0668023049200640008e75231a3ce413f80fb1d4a3c5c5b8832f00571d9c00140198046000c20b808f003200ac1958313014e122c1cb857321a9023e2e18bc68047023c2e182230046180428584690831008e01183910302463473a800101520aac09c8287028b170c75484c909a605149a84023830202ac34f8175004506062e1848d0c0105fe2688ea882e30c44053416d89161802047c69f02e205b420b80ff011e0c441cb85c311aa05fc25d8ea882ff000c279832f184905c634f80011cea45042348d0f015605c441482aa82e305b407f8e5c82db142c2e1914108d23b74687415f9a86347a0aec0010b86079a011c0eb16a2142c2e1815d091204b48a381391d52395c011415d844e43520adc0f72075020638a8703093e14dc88f4023804602020acc0232081045e011811682ab008c0d04151804641420a7c0230e4905160118aa88287008c9b4414180462fa209fc02320b104f60118ba08277008c90041318046491a096c023231d04ae0118f30822b008c8f84111804633b2084c023226903f60118fe481f3008c7d540f780460bb2073c023033502ee01185a6813f4c1408d83ab07ad024e001825322ed014601185ec8083010407e804300060144011800b06a2098c4a689410b6a02ec4c592a6808303f402084af0082010c07b80e71e2a1cf436d80fd06a2098c0fb87f5131e004c4ea840b013d0106001804301ee039c78a873f0e061cf434587450c321b042d780fd00a20d44005844d060a0f8c88d84bd09361634011826320b2024c48883850a4e42841b4894105b2010414a40f78046010c07e80510016000c1a882630a16253406082c3251225043da84af0f7a0e8c087830507c623c42b589b281cf010c07e800310a2175c39f87450d821864011835100161134131901520b2408c4f280930a4e168c42e4075a1be19843e940518086000c07e80751032269c1828a430ba21cfc381805080eb008c021835101fa002c4a6826280a3245c25e404381fa010c55180fd00862914028881b0b9e0acc210902c80a303f4980802301fa010c52280770b9e1de4551931f0566206c087889e8087266416180f701fa01dc02185cf00a2000c03a80f902320acc21089fd0cd2004a03ac077170a01d4073897912de260476180c08207151c2fe40f7804603f403b8263129a4c02021c0fd260203f48ac8999226603f41318043059228aa021c5d30e7a396c4fe80431456030422f8eae80a303f400185cf0092098c4f680512602100c021810301821cfc36980f682073adc53a40ff80461de207ec3ff037503de33989da81cb04b400140e3970a0e4a06ec75b0005036e198832d2051035616786910221033e01188b081930a1c15c82bb03e204c410540c7870a000a060c1030005023605881a702a61cfc381808522b2481c87191c902da453a014c02901623b147df90c1085d01de1488028804716ac001936300460c441378341067a2f52011c02326c603042d5831117b6000c03b8f6f16be2ed203bc08d17e1008e9b18003004616ac5e0831100ed03062d485ab080902fe1a18002815f0cfc00140998676000a03bc02306822efa02ec12100250116335832a80470114011805c808b017404c8f91008a16a42d584f909ea165440881b100ee0c440578b8302ba07ea057c045000616a42d5895912ca257c4b080e312b5026600185ab015e02641888be4813302bc00185a90b560cec04c40af8046000c2d485ab17ce0cf47ba404583ee06c4022408d86822f7202ec5a90b5610147ba4045811a011402e80030b5601dc5c4833f170d01de2d484f50b5601dc5d380af09b23d745d98bd903b63512057c0030b5216ac5f08099867a107c5f54077800616a42d5833b067e0d0c03b841f17c501de2d485ab270101760018bed17164d847ae805c808b07dc0228023177a07fc5d540458046034402285f500ed02369b181f7011a090c85c80990b56183c5e6408d8b560c4405785a90b56147c0fb80490bea057c04640af974a08045dc40238b52008a04cc5a903620352046c5a9055a16ac0d88ba303f61c4406d804901ae0b245e140778b520a9a038d11b0005017619f8bdc800728fc4e0800300e226fa001c05d131a000c0578445089a270c435845f216e004a02ec07700ba000c16b8155015d01c6001844b015d000e03880031fce0232038c13508ca27444df80bf00e246ac04c89c3138e0be43058127137a0d246d040bf80e201dc8fe805d80ba269204cc099027e))) (q (q (ReplayFast.packedGroup 6 0x24c47c1401d9ac2002603c80430a5204b487585851e2e0024223846b00e100260218079025a3b14020800907920cbc485400980f2010c87585290afa161401e826504ea14b47958191025e3b1400e805b0c020aac1418afb0bc20af417c81e30011010e021803d00f2170c0c8804680833b1402040438086003c15585e10091016e30093411ea9010e01e8079032200542e5911d226e3e4c08b4041842a000a004c0430012016c0c68041137501e603c803d16fd01e601e8905007a003c03e80790a5204b40408ad30afe032c29690d31f42078c0d3808505f21c640044085834e021401e814f24c902168a7871922b102068af801680fb1c7c76c80d11de501e601e87308073039c01c4077814e23f2032c4ed002d00f600c8065007901c600e860080cb019403b801d0032002428580c105f2127c1a4804100f217f422884290dd61c1403840798032142c06082f906920024296854b0b2201e402140778a16030400c800900ee14b42a5854700860be41a4859100f31c5c3828b9f000501de2ff93170a4a000c00c85c90086167c28580c105f2002424f8b9f0e021c4c83d90da80cb151c439801d0bfd017e1c18002802f004c0018069002d00260048a2880b7002403c4049801202f2023c00900b5010e0048a30808300241dc403f801221fa01ec00913c5005e00488b480170e9c0604009802e010c0048049089e04fc01e85cf008e00fa004c017008246ac0208287002e044c2e780090016166c57089ac8017005c02081130b9e00fc292800909ea002c28e81f101c1002e02180170082044c2e7803f0a4a033c0d88fc9050e002427a800b0a5a03246a78e2b0ff225a406b8d568087002c02180170016044c8ac4045808a261412e8946808b095c12c8aae8013002c0048042805b149c25581eb172a15441274009850e002401685cf0bea00fa016c009002e149401681b1019e02c2016c5cd095602ec408843502060d1c1ce81530e7e1ba4005804515aa00b2022c5cd095602ec4088435020614941ce81530016214c0b18044805b00b40604009802e12ac2e680bb00120bdc00481ef027501163a386fd0e7a396c39f86e9001603043fc8429068e2044800852d22c22d9c5888e2516f100b63fc8428802f00b400b8084805b017c17c85cf008a062c78a873d1cb61d1430c85af002e00b42e7925125a64abc298905f0426097c12a836f02ca019416782911c1201da022c07d002e002c8ac8045025901f60058a171e2a1d1c37e800b0026243c4fe40658d26028a00bc02d0016005c03282d700be16bc78a87450e7a186472d8041052205f48a3916d0252030403e808116c6494496992af20be118412a80d481034c6c2988a2680fb002c5b09173167d017e005805f1455019602f800b145600b400b8065012e084c17c40658b5e005c13181530e7a396c3a286190522002c0168aab155a4b4c957905f24a209540624017802e1134096800b0bea4c0200bc015002e098c13982630b9e3a2200bc05f00ca054c143807d002e03aa03ec00b1455005e3a0800b002e40d457f8349167d019602f800b16ce3c5439f86d3002a14a458280510e4211244f580c10ce6000a02fc08700bd011e8d58040805b22b4005c0410272054c39f870300160be4146800280533784001400b808e002c014844f0102019402383a70182169403e800b07fe054c39f8703007a00b40d390e31602005c58c408180160ffc370802c80fb022c0054065807200b2014c0b1034e002c1ff81530e7e1c0c07d40259a520302005c0250016098c0a982870e7e1d0438a8029093e01f406c89e480c31d4c05d402985f2002e0308527008e4c5c03091ab00150096030802500520d440588153034e1cfc38190e300ca46ac5474065808e0184012802906a202c40d381530e7e1c0c87180651fb24894045914701822c0483b8b0880cb2a440458b14805300940148a9116060ffc0be916d228e2c2c83b80c08053011c3908060804b009416b8047012e01843908028804b279402380610102025410b8f150e8e1bf40128b031ea22c2a012c2d704c63c5439f87150bde011c01280cd0e9e02cc2288fbb104602340e68064819b011c16b8263050e085c78a87470dfa1cfc38a86e90e06451c15c812903c603348718fbb262a069c2f880b1039a04dc4ff8ead018103365808f51161100962f78025228d02ce58085f71611025602380612356018400580819fb2025a023c04706a226d4030834f0015011e09c80cd02a6012402380810e820a1c17c809700fa2792040c1530e7e1c0c085858706120252023c047019a2be40248afd02a61d04030828700fa46ac57b4047819a27cc07f8139008e030417c804902a61cfc38a80b313ed011e09c82870092054c39f87150dd21c0c03081f7028a0204595849f223e0d2486d804705fe078c0f282bf074a492a040c1530e8a186439f808105f1051609c828702a61cfc381804921c62cac00b8b1e827346ac03040ff82a61cfc38180b1034e454c07dc08b0d4503360a9873f0e0603340d390e300c246ac17c40cd80c202c407f80610162054c3a082872356033409a82f901f645b455080c081f71d1c37e89d303962752066c0491591023e21e80c080c317d403040759a3a0302030c5cf0c7a0334226807500c226d203ac075254e054c39f8703011e) (ReplayFast.packedGroup 6 0x2ca01ed1d3065500e60008017089e171411080390786008201bc001173100ce00081b101ae041c13d8d2e801701d406d400980020aaa001c32f1a6e000c69a400786620372000c0070622005c00582a9000e00cc0808001083600fc00c801301ca229c45288b70012227404f810f18ba3f8c08e92e30079002e00b800700660404000841b007e004c0058c8900d20022019c017000e00040be841a8053049c504400b800e0c42004cd45000f005c00080290552001c2ed83c10086042400b80010052177401b80c1025e00242ed80070792002c12980331f1d010e00b800b01de37aa01bc01700520aa498f80170012001c00080290bba176c15483c9079a0f0400580ef05b637ac1298b3702b2042405d84e51aca0694009809b02dd002600b80ef001200dc0368392806f005c0048001000e00a42ee85db05520f04077812f0262254c6da8119006e3594064403785b600a2004c02905b6005c0008007078200a42ed80370bba0aa405a81d5008605640778d6500124c7c0644043802e03bc5bf4037802e002c077818f002e00a400580ef030e005c01481b10552015c00580ef1bd6005c01482a90002047400385dd01de359400480c88053005c014806d008613cc01b406d802e000400383c90259010e00b807321ed00a600b8007000200a41e480ef072603e400b80010362001c1e6878b192634f40698121182900a600b802900e6010c03684f28053005c00390f7065a00a2036c017000e0004949832d079a4c7c06a80a90025010e00b878b00e6001c00085c70782002c0778deb02aa00bc2d182a0805f487c00b4007802e001c03980010bba03040714007802e00043c5800b01de001c2e185db006e024c02183cb263e07140d8801301be324406b845526b9001e00b85e101de0004005878b019617ac1df804305b6063c6f5931f00da00cc2c28109005e042c00380d8805f3e441958055005e0312065c00b0182094c04840079f7a139400380fb01e627fc0878cfc8183005c00580ef031d024608580619c4600960018e348017005c0198017019a040c3c592770002176c048802500162cdc03085a10ada139a005c017004a03bc00581c50002040c0488f910182181402a40c1802e000406685db02061e2c048844f02920f5c3e885a10b4a15b49244025865e009202acd11015e0302012c01701de002c09180548017005c04880ef0016009202ac017019a040c3c5809101de071406c80cb1fce2e1402b81110aae1434293850f03620af417d814902960152088c007021702bc04c8e16819b005c0668091020643dc071c32f01b9033600b80ef0245008e066802281b3036405780991c29036671080031c65024600b844f01223e92035c1c500d601a406c4091802e045c00080e30bb6040c3c583c1012212ac05d8fdb166d02466da810b012214aa056d29b018e237a048c0170002113c1e080e30bb600e408b811302061e2c1e68fe91fb62cdc0888091044607a40564117802e03bc08b812382160e4a08bc0170002038c2ed83c102061e2c0988113089e4c7c07780391aca042c064411385b6038a064c0c91165042e00b80ef17090326009832d01ce032494d88bc81c7005c08190f7065a03bc07180288207005c0778b85002e01cc27940ff80920aea07dc85510b6115c4ff40f593fe297c59c8b3d0ede23d206cc0d9144a216206cc45f01b103ce4ff8a6f08ae29e2076ca4704ba29f2075cdd1010e02146e7832d1b99039e679809919f903860a48184819b000c06640d988aa212203ac44b089e005c00081848017002c021814902f201d403880a1814a0282068cddb0006379a04ac00b0129029605a8472813f0fbc43d840a80e713b4077839300021774077807301ba3e44019908f014a027c22780430e664d2404b409f81ba3e441298173013e0364055c3c30292025c04a40a581de02aa039c0730002177407783c9078202940c18f8702ce094c03c80d10d2e025a06fccbd024231aa06ac1b100de034c69c40a580020f241e680ef0bba0f0405281571fc60364055c4ed010502a604c8ae9191502963c8804d029600cc0388315038a0ba406a40738002177407780a901560294056807281b301bc00940d18d2e034206ac09701a30264066cde91a16109c6f140cb93fe117c749405b815e02646ea403d807a016c03c40c9862e037a062c1672605030668c8e47084e390205eccd9024637ca059cdd900063792058d1ed00f102b60b98f6c812f025c6f740a799b6021c66a40a38a0614ba01fc17d014600fc00080ad10ca06c405340ad814605f401f800109260064101812d13e203b48958f1b024e0edc06380f2814f44ac056803e814703bc00b40979bea109c68640958086023a02cc0ef00b1023620f84810bc1022e0b5848680070cdc0014087867a000a042c341000501a6034800281030c74001407d884a0ec203cc43f018101de22080c080e3110c060405b88ce0302024c1370181011e22480c08087111c060403d888a030200ec01908fd0026004867c801f0b2445d4009801e007401e80090b862e1420d80f4801f003c00e800926de01060a69146801f002401e8c1280130024007863c801300242e18016801314a4096804121d62f1c00780091d8a17fc300856f211208ac3358fc3002e0cc403b8002808314a401e87d3003a)) (q (ReplayFast.packedGroup 6 0x54400482870576012400381c501ca01fc05c812d0ab604cc01280e300a2032c05a84bf003e008401c80d7028203dc09580350032004403588c5028e355c0ef8dc8803322dc00d801900e5009602782ba804702d401180250199008e02c83110005007e01083d6803b01bc02a401b81ce392c706801b195d006600c80e71c963194706801b9b9238f40b081210095005e6b2804280270134010400f862222cc6a29006801b134434a8002800f007400b809e800b00240004003800200ac04980908003000c7f191470001000e00080bb0329000698f800101c200341c98083007d0006007800d0026000c02180010e4204b41888d45201a334c02e8c88800700340078013000606c4335812d222e001c0239117066233d401d814d0045000e006800f0026006c50d80030cce04b406980d88007003400d800503b6000a00dc1d503a6241401884e3000d004e1c9803f002609dc00240138026006c038929b04822c1a00dc8b3162606fc52c401380be031c02988b2801f027c006c017001a000403b800f0202004c62d8017004e007c4c8801b191218544cc401f821e02cc16480368027000403b800f002e007c0098027800201dc00781011585007e101809d059202ac13c80b0801f003c00dc00100ee0c42007c017019e003c0008077003600fc06e8f91091a0cac197801f011a1364335893b14360a0446c8069015e33e441e400f8036003c01f401b892e0002007c00100ee49dc00792cd23a63d1c00d8026801f00040098017116e1134561848d1922003c22f806c801f003c0594027800201dc8e98a0f0656016a000c033004e0002019c06300c2023c060402780c6123c03080630182023c019832f00ae01e40138081008a0e4401e808901f101160228893012e096c4594079810e36b2013c06100c603040478033065e036c0d8803d1576009c021405780c2018c060808f00660cbc06d8de700ae01e40d88027114d01e60318033065e37a46f3808b0b3a036c04283dd08be335424a907f00f1023e2bd809a80c700cc03140618066018401f832f007a0304047857b0a5215bc0008c07011204b2047c03309e6030202bc03d017e015a01ec03d01a1021601980d51466035445b808501b609da042c005037e036c4d140018002035404280c50182022c030859d017600fc2ba832f007a0f941888b7f09c636d40028075156611cc08f81b5169a03ac04780a714360a4c04388b7021a37a2013c0b301aa286c8648199004e03ac49b82c912e90216019839300c501c60568393007d00060008033816a022a000c001018201c4019856f00c501c6060857b00c7018401f403380020304030803f065e03442ba808b017600cc1f2831116fe365c03a866f195222fa019cb171b4e3342000c0d5000237ec70080a500c602a46ff80330f0622cc04c8d9b014202146f8807109fe2df2050c0d5000237ec70080a50152018c6ff80330f0622cc04286ef00e202668648b16810b035470080a080e3148c2cd808a8067035485f4001800227fc06a813508ae28ca000cdfd00e2021400280d51cde36b404580bb006622dc0df80008067022c05d807101aa155c7378dad0066026405b80a300a102de059810d08aa0b2407a40a38166155c02380b68133115c09a403388a203542f585270a1a022c01980e90b3a117c047408581b60eba038c32f1b2e022c2cf80bb0ad9018e052855c80c3018404c832d017e379a030c0bf015e376a02bcabb007d00f604380851ba900be05a80bc8033114c22f8a20801701c401f80df00160064004802f017a00f41e38057050e04f202bc03f00e2002c00c800901be00bc01e815b00c6168c14b80c8807b00fc06f80bd00ea00ac1e884d109b206e2017c03f0032002406f807101260f340308025850e050200cc019083600f4038400b80e20094017802b001603c2017c071007e037c01785a302b500be01f80711de200ba012c03f00e2009419882f505e600be0178008804b00fc049802500ad006600c8071062e00fc00c809300ee03b47118069014503b600c80771a8a006401f80931c4500660388019007e037c079800b005603b400440f39f0200ac078d1d30661006601f80b5007a002400c80ed850e056a00cc075005600641e8403d9f0200f401540198b4a0502000c00101d9005e00c8016808b0004022405980b2005a077c0f1002d03a600084fc81cb00045aa40e38002225a070d293002d013e000804e8043005c000802081bf00040ec40db91da005a06cc0010311035e0008bde803b007400b40d59cea005a069c00116d5033600b80010a01032e0009270819347a400b40c59d4a005a060c5e5002d02f62ef80168177171c00b40b58b8a005a059c001135502c600089a88157000443440a9800209fa04fc0010309026e000827a812f000446540938bba005a045c5e3002d01de20b801680e3005c656810500e2021c65040719fb601c2039c45511e901c600b8cad020a021464c406f80020382036c0490161015e18b8e2280870004940403f802600fc03780bd00863e4418b80b28087005c01f806f017a40340218417091a091404b80768087000401f806f017a403420d8185078602ac0a4808b00e100fe000801702d23f8c6d5811b191a03a40928df3007e105c0c2844f24c100fe20d848d092601e404b8f911d0e) (q (ReplayFast.packedGroup 3 0x400180650622003401480931c52001c01584d91afa08fc70f80c306e212fc128809b1ce2368c0fb802d1c0a064c8f78e1b058213fc33f81770c121a641668542800f000c0328694800700bc30280010012008c0018041013d000e0008005016a0044003829701fa03dc0014007895a0014003802f004602d427389b91fb60bcc178841b07ae007404a4011802a000400881b10046039485c8016802b000400282970022008c04f80b50032005415c82bb004a03fc25581430266008403e401980020a5c011806f05750046000802300120044037914680230004011809f001201040178023083600040178023013e) (ReplayFast.packedGroup 2 0x501de0004003800320763bc408a800880070004001800709c62dc4049800b00ea0f4c0098fa6800f00040018093001601d400383d100ce00aa005c00d000e02fc03d800a801b000401480030126001c188802b09b201940068d7d0022003c0ee8db68023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29512 : (runProg 6 (evenMask 217) (s29512,get4 s29512 0) p29512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h80 h84 h90 h93 h95 h100 h102 h103 h107 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨Z2255,(R Z6892 u95 95),Z2255,Z2255⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z7766 u28 28) u52 52),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4951 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1234 u84 84),(R Z5588 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7118 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3530⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5169 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1720,(R (R Z5721 u102 102) u107 107),Z1720,Z1720⟩,⟨Z2738,Z7316,Z2738,Z2738⟩,Z3775⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5300 u114 114),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z2032,Z6030,Z2032,Z2032⟩,⟨(R Z2928 u128 128),Z7613,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4839 u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R (R Z5402 u26 26) u90 90),Z1121,Z1121⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6924,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3352,Z7809,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1389 u95 95),Z5616,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2515 57),Z7153,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3635⟩,⟨⟨(R u4 Z548 4),(R (R Z5200 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1787 u3 3),(R Z5759 u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2770 u125 125),Z7498,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3823⟩,⟨⟨(R u65 Z853 65),(R (R Z5325 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),(R Z6254 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z7661,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4861 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z5433,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2345 u125 125),(R Z6995 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,(R Z7835 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z5098 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z5663 u100 100) u107 107),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2632,Z7212,Z2632,Z2632⟩,Z3672⟩,⟨⟨Z657,(R Z5238 u107 107),Z657,Z657⟩,⟨(R u4 Z1833 4),(R (R Z5805 u107 107) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2850,(R (R Z7537 u52 52) u95 95),Z2850,Z2850⟩,Z3860⟩,⟨⟨(R Z938 u3 3),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2164,Z6518,Z2164,Z2164⟩,⟨(R u57 Z3034 57),Z7723,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4909 u84 84) u100 100),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1203,(R (R Z5475 u107 107) u114 114),Z1203,Z1203⟩,⟨Z2417,Z7048,Z2417,Z2417⟩,Z3447⟩,⟨⟨(R u65 Z421 65),(R (R Z5143 u84 84) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z5692 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z7261 u95 95),Z2660,Z2660⟩,Z3724⟩,⟨⟨(R u7 Z722 7),(R Z5264 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,(R Z5839 u114 114),Z1937,Z1937⟩,⟨Z2878,Z7581,Z2878,Z2878⟩,(R Z3982 u76 76)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5370 u26 26) u90 90) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2207,Z6634,Z2207,Z2207⟩,⟨(R Z3119 u128 128),(R Z7747 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z1090 30),(R (R Z5390 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2259,Z6896,Z2259,Z2259⟩,⟨Z3318,(R (R Z7780 u52 52) u95 95),Z3318,Z3318⟩⟩,⟨⟨Z268,(R (R (R Z5057 u26 26) u84 84) u90 90),Z268,Z268⟩,⟨(R u121 Z1276 121),(R Z5596 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u80 Z2484 80),(R Z7129 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3550⟩,⟨⟨Z493,(R Z5176 u84 84),Z493,Z493⟩,⟨Z1729,(R Z5734 u102 102),Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7354 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3782⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5311,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z2047,Z6082,Z2047,Z2047⟩,⟨(R u57 Z2940 57),Z7623,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4844 u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5406 u26 26) u90 90) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6949 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,Z7814,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1427,Z5636,Z1427,Z1427⟩,⟨(R u57 Z2522 57),Z7158,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3645⟩,⟨⟨Z599,(R (R Z5204 u26 26) u90 90),Z599,Z599⟩,⟨(R Z1791 u3 3),(R Z5777 u114 114),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 Z2813 126),(R Z7510 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3827⟩,⟨⟨Z868,(R (R Z5342 u26 26) u90 90),Z868,Z868⟩,⟨(R u121 Z2117 121),Z6390,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7689 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4267 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4869 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5443 u100 100) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2384 126),(R Z7003 u95 95),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,(R Z7848 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5121 u84 84) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1560,(R Z5671 u100 100),Z1560,Z1560⟩,⟨Z2640,Z7223,Z2640,Z2640⟩,Z3690⟩,⟨⟨(R u80 Z679 80),Z5246,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1879,(R Z5810 u107 107),Z1879,Z1879⟩,⟨Z2855,Z7548,Z2855,Z2855⟩,Z3866⟩,⟨⟨Z954,(R (R (R Z5358 u26 26) u90 90) u100 100),Z954,Z954⟩,⟨Z2173,(R Z6546 u28 28),Z2173,Z2173⟩,⟨(R u121 Z3055 121),(R Z7730 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4470 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z4939 u26 26) u90 90),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1208,(R Z5482 u114 114),Z1208,Z1208⟩,⟨Z2437,Z7084,Z2437,Z2437⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R (R Z5148 u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R Z5699 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z7267,Z2664,Z2664⟩,Z3735⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5268 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5844,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7589 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u93 Z1051 93),(R (R Z5374 u26 26) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2243,Z6654,Z2243,Z2243⟩,⟨(R u126 Z3205 126),(R Z7751 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R Z5394 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2264,Z6900,Z2264,Z2264⟩,⟨Z3323,Z7798,Z3323,Z3323⟩⟩,⟨⟨Z290,(R Z5066 u84 84),Z290,Z290⟩,⟨Z1341,(R Z5605 u102 102),Z1341,Z1341⟩,⟨Z2491,(R Z7134 u28 28),Z2491,Z2491⟩,Z3609⟩,⟨⟨Z509,(R Z5187 u84 84),Z509,Z509⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5742 u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2755,(R Z7375 u52 52),Z2755,Z2755⟩,Z3789⟩,⟨⟨(R u1 Z817 1),(R (R Z5317 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2076,(R Z6134 u95 95),Z2076,Z2076⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7632 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4848 u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),(R (R Z5410 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2323,Z6968,Z2323,Z2323⟩,⟨Z3376,Z7823,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5651,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2550 121),(R Z7179 u95 95),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3656⟩,⟨⟨(R u93 Z628 93),(R Z5210 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5793 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2827,(R Z7520 u52 52),Z2827,Z2827⟩,Z3831⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5346 u26 26) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z2131 u107 107),Z6422,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3020 57),(R Z7701 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4875 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z5450 u100 100),Z1182,Z1182⟩,⟨Z2401,Z7018,Z2401,Z2401⟩,Z3427⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1577 u29 29),(R (R Z5676 u100 100) u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2645,(R (R Z7248 u28 28) u95 95),Z2645,Z2645⟩,Z3707⟩,⟨⟨(R u80 Z689 80),(R Z5251 u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1914,(R Z5817 u114 114),Z1914,Z1914⟩,⟨Z2864,Z7557,Z2864,Z2864⟩,Z3881⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5362 u26 26) u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2183,(R (R Z6562 u28 28) u52 52),Z2183,Z2183⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7737 u28 28) u95 95),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1222,Z5491,Z1222,Z1222⟩,⟨(R Z2451 u103 103),Z7094,(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3505⟩,⟨⟨Z440,(R Z5153 u84 84),Z440,Z440⟩,⟨(R u65 Z1698 65),(R Z5704 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2714 u84 84) u114 114),Z7274,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3752⟩,⟨⟨(R u71 Z749 71),(R Z5281 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1987 7),Z5852,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2911,(R Z7593 u28 28),Z2911,Z2911⟩,(R Z4022 u76 76)⟩,⟨⟨(R u93 Z1064 93),(R (R Z5378 u26 26) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2247,(R Z6694 u52 52),Z2247,Z2247⟩,⟨Z3231,(R Z7755 u28 28),Z3231,Z3231⟩,(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4829 u76 76) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R (R Z5398 u26 26) u90 90),Z1112,Z1112⟩,⟨(R (R Z2289 u100 100) u107 107),Z6909,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3335,Z7802,Z3335,Z3335⟩⟩,⟨⟨(R Z297 u102 102),(R Z5071 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1370,Z5612,Z1370,Z1370⟩,⟨(R Z2501 u128 128),Z7147,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3613⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5196 u26 26) u90 90) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5749 u102 102),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2764,(R Z7390 u52 52),Z2764,Z2764⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6166,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u121 Z2953 121),(R Z7644 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u7 Z1143 7),(R (R Z5415 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,(R Z6982 u28 28),Z2336,Z2336⟩,⟨Z3384,Z7827,Z3384,Z3384⟩⟩,⟨⟨Z334,(R (R Z5091 u84 84) u102 102),Z334,Z334⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z5656 u100 100) u102 102),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7203,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3665⟩,⟨⟨(R u93 Z641 93),Z5215,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1823,(R Z5799 u107 107),Z1823,Z1823⟩,⟨Z2836,(R Z7526 u28 28),Z2836,Z2836⟩,Z3840⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5350 u26 26) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6462,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z7709,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4299 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4888 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1195,(R Z5461 u102 102),Z1195,Z1195⟩,⟨Z2408,Z7040,Z2408,Z2408⟩,Z3441⟩,⟨⟨(R u1 Z395 1),(R (R Z5134 u84 84) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u30 Z1608 30),(R Z5683 u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2649,(R Z7252 u28 28),Z2649,Z2649⟩,Z3713⟩,⟨⟨Z705,(R Z5258 u102 102),Z705,Z705⟩,⟨(R Z1923 u103 103),Z5830,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2874 u103 103),Z7565,(R Z2874 u103 103),(R Z2874 u103 103)⟩,Z3885⟩,⟨⟨Z971,(R (R (R Z5366 u26 26) u90 90) u102 102),Z971,Z971⟩,⟨Z2188,Z6610,Z2188,Z2188⟩,⟨Z3106,(R Z7743 u28 28),Z3106,Z3106⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4947 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),Z5502,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2459,Z7103,Z2459,Z2459⟩,Z3519⟩,⟨⟨Z473,(R (R Z5162 u84 84) u107 107),Z473,Z473⟩,⟨(R u65 Z1704 65),(R Z5714 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7280,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3760⟩,⟨⟨(R u80 Z798 80),(R Z5292 u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u7 Z1995 7),(R Z5861 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2920,(R Z7601 u95 95),Z2920,Z2920⟩,(R Z4034 u76 76)⟩,⟨⟨Z1077,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1077,Z1077⟩,⟨Z2251,Z6888,Z2251,Z2251⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7762 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4781 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z1084 30),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2256,Z6893,Z2256,Z2256⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z7768 u28 28) u52 52),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4979 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5590 u100 100),Z1235,Z1235⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7121,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5170 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1723,(R (R Z5722 u102 102) u107 107),Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3776⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5301 u114 114),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨(R Z2929 u128 128),Z7614,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5403 u26 26) u90 90) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6925,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3353,(R Z7810 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1390 u95 95),(R (R Z5619 u107 107) u114 114),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 Z2516 57),Z7154,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3641⟩,⟨⟨(R u4 Z555 4),(R (R Z5201 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1788 u3 3),Z5766,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2771 u125 125),(R Z7499 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3824⟩,⟨⟨(R u65 Z854 65),(R (R Z5326 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),(R Z6362 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z7663,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4862 u76 76) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),(R Z5434 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2346 u125 125),(R Z6996 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3412,Z7843,Z3412,Z3412⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z5101 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5665 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2634 u52 52),(R Z7213 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3675⟩,⟨⟨(R u30 Z660 30),Z5239,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u4 Z1836 4),(R (R Z5806 u107 107) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2851,Z7539,Z2851,Z2851⟩,Z3861⟩,⟨⟨(R Z940 u3 3),(R (R (R Z5355 u26 26) u90 90) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2166,(R (R Z6534 u28 28) u95 95),Z2166,Z2166⟩,⟨(R u121 Z3045 121),Z7724,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4919 u84 84),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1205,(R Z5476 u107 107),Z1205,Z1205⟩,⟨Z2423,Z7049,Z2423,Z2423⟩,Z3449⟩,⟨⟨(R u65 Z422 65),(R (R Z5144 u84 84) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),(R (R Z5696 u100 100) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z7262 u95 95),Z2661,Z2661⟩,Z3725⟩,⟨⟨(R u7 Z723 7),(R Z5265 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5840 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,Z7584,Z2888,Z2888⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z1023,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1023,Z1023⟩,⟨Z2210,Z6638,Z2210,Z2210⟩,⟨(R Z3120 u128 128),(R Z7748 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 Z1093 30),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2260,Z6897,Z2260,Z2260⟩,⟨Z3319,(R (R Z7789 u52 52) u95 95),Z3319,Z3319⟩⟩,⟨⟨Z269,(R (R Z5061 u84 84) u100 100),Z269,Z269⟩,⟨(R u121 Z1277 121),(R Z5598 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2485,(R Z7130 u28 28),Z2485,Z2485⟩,Z3572⟩,⟨⟨Z499,(R (R Z5179 u84 84) u114 114),Z499,Z499⟩,⟨Z1732,(R Z5735 u102 102),Z1732,Z1732⟩,⟨(R Z2745 u61 61),(R Z7355 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3784⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5314 u26 26) u90 90),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z2052,(R Z6094 u52 52),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z7624,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4845 u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5407 u26 26) u90 90) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6955,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,(R Z7815 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5639 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),Z7163,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3647⟩,⟨⟨(R Z620 u29 29),(R (R Z5205 u26 26) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5785,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7512 u28 28),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3828⟩,⟨⟨Z877,(R (R (R Z5343 u26 26) u90 90) u107 107),Z877,Z877⟩,⟨(R u121 Z2119 121),(R Z6394 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7692 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4271 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),(R Z5446 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2386 126),(R Z7005 u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7852 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z364 71),(R Z5122 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1563,(R (R Z5672 u100 100) u107 107),Z1563,Z1563⟩,⟨Z2642,Z7227,Z2642,Z2642⟩,Z3691⟩,⟨⟨(R u80 Z680 80),(R (R Z5247 u100 100) u102 102),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1893,(R Z5811 u107 107),Z1893,Z1893⟩,⟨Z2856,Z7549,Z2856,Z2856⟩,Z3868⟩,⟨⟨Z956,(R (R (R Z5359 u26 26) u90 90) u100 100),Z956,Z956⟩,⟨Z2175,(R Z6550 u28 28),Z2175,Z2175⟩,⟨(R u121 Z3057 121),(R Z7732 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1210,Z5484,Z1210,Z1210⟩,⟨Z2443,(R Z7085 u28 28),Z2443,Z2443⟩,Z3500⟩,⟨⟨(R u65 Z430 65),(R Z5149 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z5701 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7268,Z2665,Z2665⟩,Z3737⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5273,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u7 Z1981 7),Z5845,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2905,(R Z7590 u28 28),Z2905,Z2905⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨Z1053,(R (R Z5375 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2244,Z6674,Z2244,Z2244⟩,⟨(R u126 Z3207 126),(R (R Z7752 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R (R Z5395 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2266,Z6903,Z2266,Z2266⟩,⟨Z3326,Z7799,Z3326,Z3326⟩⟩,⟨⟨Z294,(R Z5068 u84 84),Z294,Z294⟩,⟨Z1358,(R Z5607 u102 102),Z1358,Z1358⟩,⟨(R u80 Z2493 80),(R (R Z7135 u28 28) u52 52),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3610⟩,⟨⟨(R Z514 u3 3),(R Z5191 u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5744 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2757,Z7378,Z2757,Z2757⟩,Z3801⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z6142,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z2949 121),(R Z7633 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4849 u76 76) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),(R (R Z5411 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2330,(R Z6972 u28 28),Z2330,Z2330⟩,⟨Z3378,Z7824,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5653 u100 100) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2551 121),Z7184,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3658⟩,⟨⟨(R u93 Z631 93),(R Z5211 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1819,(R Z5794 u107 107),Z1819,Z1819⟩,⟨Z2830,(R (R Z7522 u28 28) u95 95),Z2830,Z2830⟩,Z3833⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5347 u26 26) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨(R u57 Z3021 57),(R (R Z7703 u52 52) u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4291 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4883 u76 76) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,(R Z5451 u100 100),Z1183,Z1183⟩,⟨Z2402,Z7024,Z2402,Z2402⟩,Z3428⟩,⟨⟨Z387,(R (R Z5128 u84 84) u100 100),Z387,Z387⟩,⟨Z1578,(R (R Z5678 u100 100) u107 107),Z1578,Z1578⟩,⟨Z2646,(R Z7249 u28 28),Z2646,Z2646⟩,Z3708⟩,⟨⟨(R u80 Z691 80),(R (R Z5252 u100 100) u114 114),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5818,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2866,(R Z7559 u52 52),Z2866,Z2866⟩,Z3882⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5363 u26 26) u90 90) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2185,(R Z6566 u28 28),Z2185,Z2185⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7739 u28 28) u52 52) u95 95),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4944 u26 26) u90 90),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1223,Z5492,Z1223,Z1223⟩,⟨(R (R Z2452 u103 103) u107 107),(R Z7097 u28 28),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,Z3506⟩,⟨⟨Z453,(R Z5154 u84 84),Z453,Z453⟩,⟨(R u65 Z1700 65),(R Z5705 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z7276 u52 52),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3756⟩,⟨⟨(R u80 Z787 80),(R Z5282 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u7 Z1990 7),(R Z5855 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,(R Z7594 u28 28),Z2914,Z2914⟩,(R Z4023 u76 76)⟩,⟨⟨(R u93 Z1067 93),(R (R Z5379 u26 26) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2248,Z6884,Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7759 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4772 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4832 u76 76) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5399 u26 26) u90 90),Z1114,Z1114⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6911,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3337,Z7804,Z3337,Z3337⟩⟩,⟨⟨(R Z298 u102 102),(R Z5072 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1375,Z5613,Z1375,Z1375⟩,⟨Z2507,Z7148,Z2507,Z2507⟩,Z3620⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5197 u26 26) u90 90) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1765,(R Z5750 u102 102),Z1765,Z1765⟩,⟨(R Z2766 u125 125),(R Z7491 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3808⟩,⟨⟨(R u65 Z847 65),(R (R Z5322 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6194 u28 28),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z2955 121),(R Z7648 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4856 u76 76) u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u7 Z1145 7),(R (R Z5416 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2339,Z6989,Z2339,Z2339⟩,⟨Z3385,(R Z7828 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z5093 u84 84) u107 107),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z5659 u100 100) u102 102),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7204,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3668⟩,⟨⟨(R u93 Z644 93),Z5221,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u4 Z1825 4),(R Z5800 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2838,(R Z7527 u28 28),Z2838,Z2838⟩,Z3854⟩,⟨⟨Z917,(R (R Z5351 u26 26) u90 90),Z917,Z917⟩,⟨(R (R Z2161 u46 46) u58 58),Z6474,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7713,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4303 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4897 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1197,Z5469,Z1197,Z1197⟩,⟨Z2409,(R Z7043 u28 28),Z2409,Z2409⟩,Z3443⟩,⟨⟨(R u1 Z398 1),(R (R Z5137 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u80 Z1649 80),(R Z5686 u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2652,(R Z7253 u28 28),Z2652,Z2652⟩,Z3716⟩,⟨⟨(R u7 Z716 7),(R (R Z5259 u102 102) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,Z5831,Z1925,Z1925⟩,⟨(R Z2875 u103 103),(R Z7566 u52 52),(R Z2875 u103 103),(R Z2875 u103 103)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2194,Z6614,Z2194,Z2194⟩,⟨Z3107,(R Z7744 u28 28),Z3107,Z3107⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4948 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1230 u84 84),Z5505,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7105 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3521⟩,⟨⟨Z484,(R (R Z5163 u84 84) u107 107),Z484,Z484⟩,⟨Z1706,(R Z5715 u102 102),Z1706,Z1706⟩,⟨Z2719,Z7283,Z2719,Z2719⟩,Z3761⟩,⟨⟨(R u80 Z799 80),Z5293,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u7 Z1996 7),(R Z5862 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2923,Z7605,Z2923,Z2923⟩,(R Z4038 u76 76)⟩,⟨⟨(R u30 Z1078 30),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2252,Z6889,Z2252,Z2252⟩,⟨Z3254,(R Z7763 u28 28),Z3254,Z3254⟩,(R Z4783 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1087 30),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2257,Z6894,Z2257,Z2257⟩,⟨(R (R Z3263 u95 95) u125 125),(R Z7772 u95 95),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z247,(R Z5007 u102 102),Z247,Z247⟩,⟨(R u57 Z1250 57),(R Z5591 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2481,Z7124,Z2481,Z2481⟩,Z3546⟩,⟨⟨(R Z491 u90 90),(R (R Z5172 u84 84) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1724,(R (R Z5732 u102 102) u114 114),Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),Z7337,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3778⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5304,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z2042,(R Z6062 u28 28),Z2042,Z2042⟩,⟨(R Z2930 u128 128),(R Z7616 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4842 u76 76) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5404 u26 26) u90 90) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2295,Z6926,Z2295,Z2295⟩,⟨Z3355,Z7812,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1392 u95 95),(R Z5621 u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u57 Z2518 57),Z7155,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1789 u3 3),(R Z5768 u114 114),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u126 Z2800 126),(R Z7502 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3825⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2102 57),Z6370,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),Z7668,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4864 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),(R Z5437 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2377 126),(R Z6998 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7844 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5118 u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5669 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2635 u52 52),Z7216,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3677⟩,⟨⟨(R u30 Z669 30),Z5240,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1839 u52 52),(R Z5808 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2852,(R Z7544 u52 52),Z2852,Z2852⟩,Z3862⟩,⟨⟨(R Z942 u3 3),(R (R (R Z5356 u26 26) u90 90) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2169,(R Z6538 u28 28),Z2169,Z2169⟩,⟨(R u121 Z3046 121),(R Z7725 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4323 u100 100)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R Z4921 u26 26) u90 90),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1206,(R Z5478 u107 107),Z1206,Z1206⟩,⟨Z2430,(R Z7051 u52 52),Z2430,Z2430⟩,Z3454⟩,⟨⟨(R u65 Z424 65),(R (R Z5145 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R (R Z5697 u100 100) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,Z7265,Z2662,Z2662⟩,Z3729⟩,⟨⟨(R u7 Z725 7),(R Z5266 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5841 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7586 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z3990 u76 76)⟩,⟨⟨(R Z1044 u29 29),(R (R (R Z5372 u26 26) u90 90) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2212,Z6642,Z2212,Z2212⟩,⟨(R Z3123 u128 128),(R Z7749 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1099 u54 54),(R (R Z5392 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2261,Z6898,Z2261,Z2261⟩,⟨Z3321,(R (R Z7794 u52 52) u95 95),Z3321,Z3321⟩⟩,⟨⟨Z270,(R (R Z5062 u84 84) u102 102),Z270,Z270⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5601 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u80 Z2487 80),(R Z7132 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3575⟩,⟨⟨Z500,(R (R Z5181 u84 84) u114 114),Z500,Z500⟩,⟨Z1734,(R Z5736 u102 102),Z1734,Z1734⟩,⟨Z2748,(R Z7357 u28 28),Z2748,Z2748⟩,Z3786⟩,⟨⟨Z811,(R (R (R Z5315 u26 26) u90 90) u100 100),Z811,Z811⟩,⟨Z2053,Z6114,Z2053,Z2053⟩,⟨(R u57 Z2946 57),(R Z7625 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4846 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R (R Z5408 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6957 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,Z7818,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5640 u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z7165 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨Z621,(R (R Z5206 u26 26) u90 90),Z621,Z621⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5790 u107 107) u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2825,Z7515,Z2825,Z2825⟩,Z3829⟩,⟨⟨(R Z885 u26 26),(R (R Z5344 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u121 Z2126 121),(R Z6410 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R Z7693 u28 28),Z3018,Z3018⟩,(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4872 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R Z5447 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2390 126),Z7009,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3424⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5123 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1572,(R (R Z5673 u100 100) u107 107),Z1572,Z1572⟩,⟨Z2643,Z7234,Z2643,Z2643⟩,Z3694⟩,⟨⟨(R u80 Z682 80),(R (R Z5249 u100 100) u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1894,(R Z5812 u107 107),Z1894,Z1894⟩,⟨Z2860,(R Z7550 u52 52),Z2860,Z2860⟩,Z3875⟩,⟨⟨Z958,(R (R (R Z5360 u26 26) u90 90) u100 100),Z958,Z958⟩,⟨Z2177,(R Z6554 u28 28),Z2177,Z2177⟩,⟨(R u121 Z3059 121),(R (R Z7733 u28 28) u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1212,Z5486,Z1212,Z1212⟩,⟨(R (R Z2448 u103 103) u107 107),Z7090,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R Z5150 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z5702 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2697,(R Z7270 u52 52),Z2697,Z2697⟩,Z3738⟩,⟨⟨(R u71 Z742 71),Z5276,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1984 7),Z5846,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,(R Z7591 u28 28),Z2908,Z2908⟩,(R Z4010 u76 76)⟩,⟨⟨(R u93 Z1054 93),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2245,(R Z6682 u52 52),Z2245,Z2245⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7753 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z4797 u26 26) u76 76) u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1108,(R (R Z5396 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2267,Z6905,Z2267,Z2267⟩,⟨Z3327,Z7800,Z3327,Z3327⟩⟩,⟨⟨(R Z295 u102 102),(R Z5069 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1363 u28 28),(R Z5608 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u80 Z2495 80),Z7145,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3611⟩,⟨⟨(R Z515 u3 3),(R (R Z5193 u26 26) u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5747 u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2758,Z7379,Z2758,Z2758⟩,Z3803⟩,⟨⟨(R u65 Z840 65),(R (R Z5319 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6158,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z2951 121),Z7639,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4850 u76 76) u102 102) u107 107),Z35,Z35⟩,⟨(R u7 Z1139 7),(R (R Z5413 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2332,Z6976,Z2332,Z2332⟩,⟨Z3380,(R Z7825 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7185,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3661⟩,⟨⟨Z632,Z5212,Z632,Z632⟩,⟨Z1820,(R (R Z5796 u107 107) u114 114),Z1820,Z1820⟩,⟨Z2833,(R Z7523 u28 28),Z2833,Z2833⟩,Z3835⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5348 u26 26) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z7705,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4292 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4884 u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1189,(R Z5453 u100 100),Z1189,Z1189⟩,⟨Z2404,Z7026,Z2404,Z2404⟩,Z3430⟩,⟨⟨(R u1 Z389 1),(R (R Z5130 u84 84) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1579 u29 29),(R (R Z5679 u100 100) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2647,(R Z7250 u28 28),Z2647,Z2647⟩,Z3710⟩,⟨⟨(R u80 Z693 80),(R Z5255 u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5821,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2869,Z7561,Z2869,Z2869⟩,Z3883⟩,⟨⟨(R Z968 u84 84),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2186,Z6602,Z2186,Z2186⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7741 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4945 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1224,(R Z5498 u114 114),Z1224,Z1224⟩,⟨(R (R Z2453 u103 103) u107 107),Z7100,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3512⟩,⟨⟨(R Z461 u26 26),(R (R Z5158 u84 84) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u65 Z1701 65),(R Z5706 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7278,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3758⟩,⟨⟨(R u80 Z788 80),(R Z5284 u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u7 Z1992 7),(R Z5858 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2916,(R (R Z7595 u28 28) u52 52),Z2916,Z2916⟩,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨Z1072,(R (R Z5380 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2249,Z6885,Z2249,Z2249⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7760 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4835 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R (R Z5400 u26 26) u90 90),Z1115,Z1115⟩,⟨(R (R Z2291 u76 76) u107 107),Z6912,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3341,(R Z7806 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,Z5614,Z1376,Z1376⟩,⟨(R u57 Z2509 57),Z7149,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5198 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1773,(R Z5754 u107 107),Z1773,Z1773⟩,⟨(R Z2767 u125 125),Z7494,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3818⟩,⟨⟨(R u65 Z849 65),(R (R Z5323 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4858 u76 76) u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u7 Z1146 7),(R (R Z5417 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2342 u125 125),(R Z6990 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,(R Z7830 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z337 7),(R Z5095 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5661 u100 100) u102 102),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7205 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3670⟩,⟨⟨Z647,(R Z5235 u100 100),Z647,Z647⟩,⟨(R u4 Z1827 4),(R Z5801 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2848,(R (R Z7529 u28 28) u52 52),Z2848,Z2848⟩,Z3858⟩,⟨⟨Z921,(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),Z921,Z921⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6486 u52 52),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7714,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4899 u76 76),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1200,(R Z5473 u107 107),Z1200,Z1200⟩,⟨Z2411,Z7045,Z2411,Z2411⟩,Z3445⟩,⟨⟨(R u65 Z415 65),(R (R Z5138 u84 84) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5689 u100 100),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2657,(R Z7254 u28 28),Z2657,Z2657⟩,Z3718⟩,⟨⟨(R u7 Z719 7),(R Z5261 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1928,Z5833,Z1928,Z1928⟩,⟨(R Z2876 u103 103),(R Z7568 u28 28),(R Z2876 u103 103),(R Z2876 u103 103)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2196,(R Z6622 u52 52),Z2196,Z2196⟩,⟨Z3117,(R Z7745 u28 28),Z3117,Z3117⟩,(R (R Z4599 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4949 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1231 u84 84),Z5507,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7107,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5166 u84 84) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1712,(R Z5716 u102 102),Z1712,Z1712⟩,⟨Z2731,(R Z7285 u52 52),Z2731,Z2731⟩,Z3762⟩,⟨⟨(R u80 Z800 80),Z5295,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u7 Z1997 7),Z5870,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2925 u128 128),Z7608,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4042 u76 76)⟩,⟨⟨Z1079,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z1079,Z1079⟩,⟨Z2253,Z6890,Z2253,Z2253⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7764 u28 28) u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1088,Z1088⟩,⟨Z2258,Z6895,Z2258,Z2258⟩,⟨Z3317,(R Z7778 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z267,Z5019,Z267,Z267⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5594 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2482,(R (R Z7128 u28 28) u95 95),Z2482,Z2482⟩,Z3547⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5175 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1726,(R Z5733 u102 102),Z1726,Z1726⟩,⟨(R (R Z2743 u54 54) u61 61),Z7349,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3780⟩,⟨⟨(R u80 Z808 80),Z5310,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z2044,Z6070,Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z7620,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5405 u26 26) u90 90) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2310,Z6927,Z2310,Z2310⟩,⟨Z3357,(R Z7813 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1393 u95 95),(R Z5622 u107 107),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u57 Z2521 57),(R Z7156 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5203 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1790 u3 3),Z5772,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u126 Z2807 126),Z7508,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3826⟩,⟨⟨Z864,(R (R (R Z5341 u26 26) u90 90) u102 102),Z864,Z864⟩,⟨(R u121 Z2115 121),Z6382,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7671 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4866 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),Z5442,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2380 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z7846 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5120 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5670 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2637 u52 52),(R Z7217 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3689⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z5242,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1871,(R Z5809 u107 107),Z1871,Z1871⟩,⟨Z2853,Z7547,Z2853,Z2853⟩,Z3863⟩,⟨⟨(R Z943 u3 3),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2171,(R Z6542 u28 28),Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z7727,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4343⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z4937 u26 26) u90 90),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1207,(R Z5479 u107 107),Z1207,Z1207⟩,⟨Z2431,Z7083,Z2431,Z2431⟩,Z3489⟩,⟨⟨(R u65 Z427 65),(R (R Z5146 u84 84) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1675 1),(R Z5698 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2663,Z7266,Z2663,Z2663⟩,Z3733⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5267 u102 102),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5842 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7588 u28 28) u95 95),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z3998 u76 76)⟩,⟨⟨Z1046,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1046,Z1046⟩,⟨Z2242,(R Z6646 u52 52),Z2242,Z2242⟩,⟨(R u126 Z3204 126),(R Z7750 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R (R Z5393 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2262,(R Z6899 u52 52),Z2262,Z2262⟩,⟨Z3322,Z7797,Z3322,Z3322⟩⟩,⟨⟨Z287,(R (R Z5064 u84 84) u107 107),Z287,Z287⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5604 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u80 Z2489 80),(R Z7133 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3606⟩,⟨⟨Z503,(R Z5183 u84 84),Z503,Z503⟩,⟨Z1735,(R (R Z5741 u102 102) u114 114),Z1735,Z1735⟩,⟨Z2749,(R Z7367 u95 95),Z2749,Z2749⟩,Z3787⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2055,(R Z6130 u28 28),Z2055,Z2055⟩,⟨(R u57 Z2947 57),(R Z7630 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4847 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),(R (R Z5409 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6961 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z7820,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5644,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2548 121),(R Z7170 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨(R Z625 u29 29),(R (R Z5207 u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5791 u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2826,Z7518,Z2826,Z2826⟩,Z3830⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5345 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6418,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),(R (R Z7695 u28 28) u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4874 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1177 u95 95),(R Z5449 u100 100),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u126 Z2393 126),Z7017,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3425⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5126 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1574 u29 29),(R (R (R Z5674 u100 100) u107 107) u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2644,Z7244,Z2644,Z2644⟩,Z3696⟩,⟨⟨Z687,(R Z5250 u100 100),Z687,Z687⟩,⟨Z1897,(R Z5816 u107 107),Z1897,Z1897⟩,⟨Z2862,Z7554,Z2862,Z2862⟩,Z3880⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5361 u26 26) u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2180,(R Z6558 u28 28),Z2180,Z2180⟩,⟨Z3071,(R (R Z7734 u28 28) u95 95),Z3071,Z3071⟩,(R Z4499 u100 100)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4942 u26 26) u90 90),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1217,Z5489,Z1217,Z1217⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z7093 u52 52),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3503⟩,⟨⟨Z436,(R (R Z5151 u84 84) u114 114),Z436,Z436⟩,⟨(R u65 Z1695 65),(R Z5703 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7273,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3739⟩,⟨⟨(R u71 Z746 71),(R (R Z5279 u107 107) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1986 7),Z5850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,(R Z7592 u28 28),Z2910,Z2910⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u93 Z1058 93),(R (R Z5377 u26 26) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2246,Z6686,Z2246,Z2246⟩,⟨Z3211,(R Z7754 u28 28),Z3211,Z3211⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1109,Z1109⟩,⟨Z2280,Z6906,Z2280,Z2280⟩,⟨Z3328,(R Z7801 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R Z296 u102 102),(R Z5070 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1369,Z5610,Z1369,Z1369⟩,⟨(R u80 Z2498 80),Z7146,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3612⟩,⟨⟨(R Z519 u3 3),(R (R Z5195 u26 26) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5748 u102 102),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2761,Z7388,Z2761,Z2761⟩,Z3805⟩,⟨⟨(R u65 Z843 65),(R (R Z5320 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z6162 u52 52),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z2952 121),(R Z7641 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4852 u76 76) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u7 Z1141 7),(R (R Z5414 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,(R Z6980 u52 52),Z2334,Z2334⟩,⟨Z3382,Z7826,Z3382,Z3382⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u93 Z1490 93),(R (R Z5655 u100 100) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7202,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u93 Z635 93),(R Z5213 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u4 Z1822 4),(R Z5797 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2834,(R Z7524 u28 28),Z2834,Z2834⟩,Z3837⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5349 u26 26) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6454 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7708,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4886 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,(R Z5457 u102 102),Z1193,Z1193⟩,⟨Z2407,Z7027,Z2407,Z2407⟩,Z3439⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z5680 u100 100),Z1606,Z1606⟩,⟨Z2648,(R Z7251 u28 28),Z2648,Z2648⟩,Z3712⟩,⟨⟨(R Z703 u94 94),(R Z5257 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1921 u102 102) u103 103),(R Z5827 u114 114),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R Z2872 u103 103),(R Z7564 u52 52),(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3884⟩,⟨⟨Z969,(R (R (R Z5365 u26 26) u90 90) u102 102),Z969,Z969⟩,⟨Z2187,Z6606,Z2187,Z2187⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7742 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1228,Z5501,Z1228,Z1228⟩,⟨Z2454,Z7102,Z2454,Z2454⟩,Z3517⟩,⟨⟨Z462,(R (R Z5161 u84 84) u107 107),Z462,Z462⟩,⟨(R u65 Z1703 65),(R Z5713 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7279,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3759⟩,⟨⟨(R u80 Z794 80),(R Z5286 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u7 Z1993 7),(R Z5860 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2917,(R Z7596 u28 28),Z2917,Z2917⟩,(R Z4030 u76 76)⟩,⟨⟨Z1076,(R (R Z5381 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2250,Z6887,Z2250,Z2250⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7761 u28 28) u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4776 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R (R Z5401 u26 26) u90 90),Z1118,Z1118⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6913,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3351,Z7808,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1388 u95 95),Z5615,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 Z2512 57),(R Z7150 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1779,(R Z5757 u107 107),Z1779,Z1779⟩,⟨(R Z2769 u125 125),Z7497,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3821⟩,⟨⟨(R u65 Z851 65),(R (R Z5324 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),Z6206,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z7660,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4859 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z5431 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2344 u125 125),(R Z6993 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z7834,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z338 7),(R Z5097 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5662 u100 100) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2613,Z7211,Z2613,Z2613⟩,Z3671⟩,⟨⟨Z652,Z5237,Z652,Z652⟩,⟨(R u4 Z1831 4),(R (R Z5803 u107 107) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2849,(R Z7535 u95 95),Z2849,Z2849⟩,Z3859⟩,⟨⟨Z926,(R (R (R Z5353 u26 26) u90 90) u100 100),Z926,Z926⟩,⟨Z2163,Z6502,Z2163,Z2163⟩,⟨(R u57 Z3033 57),Z7720,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1201,(R Z5474 u107 107),Z1201,Z1201⟩,⟨Z2413,Z7046,Z2413,Z2413⟩,Z3446⟩,⟨⟨(R u65 Z418 65),(R (R Z5141 u84 84) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,(R Z5691 u100 100),Z1659,Z1659⟩,⟨Z2658,(R (R Z7255 u28 28) u52 52),Z2658,Z2658⟩,Z3719⟩,⟨⟨(R u7 Z720 7),(R (R Z5262 u102 102) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨(R Z2877 u103 103),(R Z7578 u28 28),(R Z2877 u103 103),(R Z2877 u103 103)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5369 u26 26) u90 90) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2198,Z6626,Z2198,Z2198⟩,⟨(R Z3118 u128 128),(R (R Z7746 u28 28) u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4950 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1233 u84 84),(R (R Z5587 u100 100) u102 102),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7114,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3525⟩,⟨⟨(R Z488 u76 76),(R Z5167 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1718,(R (R (R Z5719 u102 102) u107 107) u114 114),Z1718,Z1718⟩,⟨Z2735,(R Z7288 u52 52),Z2735,Z2735⟩,Z3763⟩,⟨⟨(R u80 Z804 80),Z5296,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z2030,Z5871,Z2030,Z2030⟩,⟨(R Z2926 u128 128),Z7609,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u30 Z1081 30),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2254,(R Z6891 u28 28),Z2254,Z2254⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7765 u28 28),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29512 ok29512)
