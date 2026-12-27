import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s40977 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 747680004065984534) (lf 90117)) (node (lf 88859811120685952352403462) (lf 128649974431784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513271053890715664) (lf 126457259802682) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 15906676909) (lf 136354475212896) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 963864887317676076) (lf 8781442903887011250214) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 1117015860944044072) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384981) (lf 8265096213702441074752) (lf 14564384981) (lf 14564384981)) (node (lf 991349) (lf 1130500273425743892) (lf 991349) (lf 991349))) (node (node (lf 14295474325) (lf 1080949679992406044) (lf 14295474325) (lf 14295474325)) (node (lf 1441187619047702576) (lf 8412634126500250615852) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690018337) (lf 1638490) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 1130525563669954602) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 7896125283639350624284) (lf 121506572230805) (lf 121506572230805)) (node (lf 1044953874296242312) (lf 13422510134) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1908841) (lf 1117009263874228308) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 8781397851398063046664) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3244399) (lf 747682203089240090) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 963875879145439272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51133264076821) (lf 1026937269984591930) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192058063) (lf 136355548954736) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 12886007872) (lf 999900283755282474) (lf 1302673)) (node (lf 34638307680295) (lf 94561892745260) (lf 34638307680295) (lf 34638307680295)) (node (lf 9150593986187843240136) (lf 8412724209487914467392) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1693419988264583256) (lf 1130522263792844822) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14429708439) (lf 94568469331996) (lf 14429708439) (lf 14429708439)) (node (lf 5570617411) (lf 8855401020266358947884) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 16107765872) (lf 7181492323) (lf 7181492323)) (node (lf 3260687) (lf 130854232694894) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 963856088204754972) (lf 6375596055) (lf 6375596055)) (node (lf 113263389532354) (lf 1008922871206674486) (lf 113263389532354) (lf 113263389532354)) (node (lf 132506789404873) (lf 128657088397396) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522881) (lf 5534689831825006821388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122437) (lf 3449251) (lf 101166210138144) (lf 1122437)) (node (lf 11068532865973856059404) (lf 1638440) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48934106587159) (lf 1080987063388209210) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303419363561) (lf 1130500272620437512) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 401425) (lf 1008923970718318603) (lf 1071961177267748926) (lf 401425)) (node (lf 34638576115755) (lf 94564040261676) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 954875284611039308) (lf 6510321693) (lf 6510321693)) (node (lf 1007677) (lf 1130534358689366042) (lf 1007677) (lf 1007677))) (node (node (lf 118759605059720) (lf 85767947239452) (lf 118759605059720) (lf 118759605059720)) (node (lf 117111478853827) (lf 126455380754476) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304280644) (lf 1008918473160212556) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 1130525565817438282) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 1026943867054456886) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076801067) (lf 8855473100950141190230) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375437) (lf 828747003226963980) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122313) (lf 85770967138332) (lf 122058139484192) (lf 1122313)) (node (lf 4228243495) (lf 1053958868151468072) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621101266) (lf 1008916280579457088) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1007715) (lf 1130494775330652172) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 15704580202) (lf 8560262132181328658494) (lf 12013723795)) (node (lf 35738356244511) (lf 8633941012189639344172) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756520526) (lf 1117009269243183188) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 17248952545) (lf 101166210834470) (lf 17248952545) (lf 17248952545))) (node (node (lf 10604470418) (lf 8633941003393546321948) (lf 10604470418) (lf 10604470418)) (node (lf 8412634141899923931268) (lf 128649974464566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65428391780423) (lf 126457528238156) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162411) (lf 6124994647185017716744) (lf 3162411) (lf 3162411))) (node (node (lf 15369347235) (lf 1026915279751708712) (lf 15369347235) (lf 15369347235)) (node (lf 6375989323) (lf 918839882200645690) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 1117021358502264922) (lf 7315742765) (lf 7315742765)) (node (lf 3424599) (lf 7969903243938975268876) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3424613) (lf 6494001593950499291158) (lf 155655)) (node (lf 26940786663433) (lf 105557411708968) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933395) (lf 1638458) (lf 5704933395) (lf 5704933395)) (node (lf 62129856929871) (lf 8855491123045232099428) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552835717) (lf 11543085067) (lf 909828290939273254) (lf 112711552835717)) (node (lf 131954281685164) (lf 1080989262411497512) (lf 131954281685164) (lf 131954281685164)) (node (lf 136903762043081) (lf 8855392024062220468288) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 1130522263658627092) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 7084324429206577840156) (lf 10537312389) (lf 10537312389)) (node (lf 106115691389105) (lf 9150503889449974857772) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510288929) (lf 1053967670552903780) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 101166881923120) (lf 3260681) (lf 3260681))) (node (node (lf 120956816408716) (lf 8486421093999130017820) (lf 120956816408716) (lf 120956816408716)) (node (lf 50032947060803) (lf 131954818023478) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642343) (lf 8634085149367948017748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391803) (lf 792708305905909768) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3408241) (lf 7010510430214329516058) (lf 1597587)) (node (lf 15704883371) (lf 1053947873035026472) (lf 15704883371) (lf 15704883371)) (node (lf 102762974726246480931749908) (lf 117653784674362) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131957436268750) (lf 138000521404464) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1695903) (lf 963882479503720524) (lf 972878686393663536) (lf 1695903)) (node (lf 65424633159703) (lf 954857684640120876) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 123158187999296) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315186392) (lf 137999044313114) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563860629) (lf 918820090991263772) (lf 14563860629) (lf 14563860629)) (node (lf 15235326147) (lf 1080958476085837868) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 8265096220299510841420) (lf 15369789635) (lf 15369789635)) (node (lf 3195157) (lf 1130514569895690302) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 8855401011470265925660) (lf 14966579355) (lf 14966579355)) (node (lf 128656686538946) (lf 14227767350) (lf 128656686538946) (lf 128656686538946)) (node (lf 136904835899593) (lf 1026938369496268886) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 6272559594774731063308) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 999890383049900064) (lf 13221601413)) (node (lf 11611234445) (lf 1008918473160097832) (lf 11611234445) (lf 11611234445)) (node (lf 52232641470535) (lf 15301640250) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731837160) (lf 137997836664840) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96766755176584) (lf 1080981567373705302) (lf 122058139484230) (lf 96766755176584)) (node (lf 94905178124558541550665770) (lf 1053936877918699564) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305045) (lf 1026932878649098316) (lf 15101305045) (lf 15101305045)) (node (lf 761917) (lf 16845832224) (lf 761917) (lf 761917))) (node (node (lf 50029725442067) (lf 1053928081825677340) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377182403) (lf 9150666019036560490540) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241507) (lf 1117004865827717196) (lf 15638241507) (lf 15638241507)) (node (lf 3178785) (lf 1130534363252768862) (lf 3178785) (lf 3178785))) (node (node (lf 3422904355) (lf 125354795368476) (lf 3422904355) (lf 3422904355)) (node (lf 1062970472097464516) (lf 1053967664244621366) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 109412288176133265261609002) (lf 9150666042126304673878) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3178833) (lf 7231871351402665394188) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188972292932182022) (lf 1026906486007955484) (lf 999903577189629984) (lf 1188972292932182022)) (node (lf 35737416622121) (lf 117653784674344) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568621101206) (lf 1117002671636545600) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 111830139851395718072385586) (lf 101164466003980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 774704900767809564) (lf 1071984262045827142) (lf 7748434236364146507923)) (node (lf 96111964126363120197550110) (lf 918844286689706028) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 1026938376207237206) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162371) (lf 137999849930790) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477275) (lf 918844285615964188) (lf 33537319477275) (lf 33537319477275)) (node (lf 56630687948871) (lf 918839882200645686) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214755541699262988326) (lf 9150666036628746534988) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309867) (lf 693629111553441800) (lf 3309867) (lf 3309867))) (node (node (lf 15369347205) (lf 1116987273641295912) (lf 15369347205) (lf 15369347205)) (node (lf 7449862223) (lf 1008911876090232890) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 8486529217773582450784) (lf 7315693645) (lf 7315693645)) (node (lf 3342681) (lf 828747003763834900) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 7231916392896497319958) (lf 286739)) (node (lf 1333122667527872550) (lf 117653516009512) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 14295916739) (lf 1008918473160097850) (lf 14295916739) (lf 14295916739)) (node (lf 61030076833871) (lf 136354743648356) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 918828891648401540) (lf 126452897726518) (lf 1071957877524906022) (lf 918828891648401540)) (node (lf 3959873587) (lf 1080990361923141672) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 8634040102376557953088) (lf 15101272277) (lf 15101272277)) (node (lf 7986667575) (lf 137998775877654) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 7895981168451274506268) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119024) (lf 8265096202707324796972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709958095064) (lf 1053968770064531558) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195149) (lf 1130514568956166192) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 112160655638556) (lf 2214846491) (lf 2214846491)) (node (lf 58829979607107) (lf 112156226453558) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454227497) (lf 8634103163766457532500) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244351) (lf 882806691161735176) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3359091) (lf 972878684917268506) (lf 872488965)) (node (lf 33538393350187) (lf 116561655005224) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510599237829) (lf 14362001466) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584211053) (lf 138003608412254) (lf 7584211053) (lf 7584211053))) (node (node (lf 2214731789) (lf 1117004866834595916) (lf 8191327243009885143088) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 1053936877918666796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 125357211287616) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153058409375531192) (lf 138001058578458) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12416360585) (lf 1008892084880850972) (lf 12416360585) (lf 12416360585)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 9150539935839179931724) (lf 15504007331) (lf 15504007331)) (node (lf 3162391) (lf 1130534361105285182) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459926) (lf 1053928081825939484) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5167996941) (lf 1080981565829988406) (lf 5167996941) (lf 5167996941)) (node (lf 1117020816129425608) (lf 8412724221582542372950) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211591) (lf 7231790286609372577804) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3416479) (lf 101166881308704) (lf 1105927)) (node (lf 1062946280693907596) (lf 1080976068271767592) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65426780905495) (lf 1080992560946430010) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731804336) (lf 1130531058946473992) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1812127763) (lf 1106010) (lf 999917876880851032) (lf 1812127763)) (node (lf 4094124077) (lf 900825490133614636) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1117004871196672076) (lf 14832803997) (lf 14832803997)) (node (lf 2056413) (lf 138003205521440) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 900825489059872796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377215173) (lf 13422247990) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 8855446073854818779212) (lf 15906676933) (lf 15906676933)) (node (lf 3326241) (lf 5682227753418909384712) (lf 3326241) (lf 3326241))) (node (node (lf 1466531) (lf 128653330300956) (lf 1466531) (lf 1466531)) (node (lf 8707854107422429315212) (lf 1080990361923141686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234498250) (lf 1053965465221333082) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3293521) (lf 855785093665898508) (lf 3293521) (lf 3293521)))) (node (node (node (lf 106507) (lf 112159246352424) (lf 1044953867785797664) (lf 106507)) (node (lf 62125695672361) (lf 1053959967663112232) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 8265060184905422045248) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 1130514566540247052) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 109961632088092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1573055) (lf 1053952275511066668) (lf 1573055) (lf 1573055)) (node (lf 1008928926440472734) (lf 1117010368754810966) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227907) (lf 1044926381270302758) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1008916278163537948) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 1026926274868150326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 8634040113371674230868) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457325) (lf 101164196823048) (lf 3457325) (lf 3457325))) (node (node (lf 30239321546787) (lf 13422215208) (lf 30239321546787) (lf 30239321546787)) (node (lf 130856783569098) (lf 1080969471201902650) (lf 130856783569098) (lf 130856783569098)) (node (lf 16175177963) (lf 125359358771296) (lf 16175177963) (lf 16175177963)) (node (lf 3473755) (lf 828753600833699860) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 101165136658454) (lf 1106053)) (node (lf 58827831877675) (lf 131948912001064) (lf 58827831877675) (lf 58827831877675)) (node (lf 963886882651390098) (lf 13690830906) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 13503521126143398363182) (lf 131956831289446) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 385035) (lf 117656804573242) (lf 8560262118987189125158) (lf 385035)) (node (lf 1515699) (lf 15704342568) (lf 1515699) (lf 1515699)) (node (lf 136904298930377) (lf 1026926274868363328) (lf 136904298930377) (lf 136904298930377)) (node (lf 136356019618006) (lf 138001058545686) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10256777031044682629126) (lf 8486276978811053899804) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1597507) (lf 116559775957036) (lf 1597507) (lf 1597507)) (node (lf 140752589652184) (lf 1080992566852059242) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326221) (lf 138001461477438) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 8486457122796149047324) (lf 2080595991) (lf 2080595991)) (node (lf 113813212455107) (lf 1080976068271767606) (lf 113813212455107) (lf 113813212455107)) (node (lf 132506789404901) (lf 8634112170965712289876) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408193) (lf 1071957875511640072) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8560145018799807512602) (lf 4630618117)) (node (lf 59926672416781) (lf 126457259802664) (lf 59926672416781) (lf 59926672416781)) (node (lf 972894631594852500) (lf 131948912263226) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7584194609) (lf 1130488177992351752) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 909831590682116158) (lf 3288473609)) (node (lf 16711688377) (lf 109962705977388) (lf 16711688377) (lf 16711688377)) (node (lf 6241869901) (lf 128655746220096) (lf 6241869901) (lf 6241869901)) (node (lf 1007675) (lf 1130514567479771162) (lf 1007675) (lf 1007675))) (node (node (lf 101165137297544) (lf 109961632235548) (lf 101165137297544) (lf 101165137297544)) (node (lf 11953868503918561476612) (lf 9150611975841031946284) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 59930430972003) (lf 8412679180088710447180) (lf 59930430972003) (lf 59930430972003)) (node (lf 3326231) (lf 138002265882694) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976808796176) (lf 8486511165991677591580) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7315496973) (lf 126450683035702) (lf 7315496973) (lf 7315496973)) (node (lf 61030211084331) (lf 123159664394326) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342663) (lf 8191020978444014092300) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 3539325) (lf 107764488110112) (lf 581639)) (node (lf 7449485359) (lf 116554273030184) (lf 7449485359) (lf 7449485359)) (node (lf 135804653084887) (lf 918844288031883328) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007735) (lf 1130484879725854732) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 1080989262411497483) (lf 1071978769453793374) (lf 10403094675)) (node (lf 4094009373) (lf 864785692495446060) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034775) (lf 1008922878186094676) (lf 53332690034775) (lf 53332690034775)) (node (lf 140754267504860) (lf 1130496976098770982) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 86871888846994) (lf 864776896402423836) (lf 86871888846994) (lf 86871888846994)) (node (lf 117111747289221) (lf 6040272950) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 9150611993433217990732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260711) (lf 7231754255613330292744) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 94561892663336) (lf 15235080355) (lf 15235080355)) (node (lf 647239) (lf 1117024657037197366) (lf 647239) (lf 647239)) (node (lf 1941613) (lf 1053968763756265562) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 999900281742016524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155085) (lf 136348502523944) (lf 8560054953404329705510) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 1026943867054456872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248956297302) (lf 8855355995265201438784) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1859795) (lf 1130488178797658132) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 1008892084880736284) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 122609909481630) (lf 126457259802714) (lf 122609909481630) (lf 122609909481630)) (node (lf 3350935) (lf 1130507971483648042) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 1080973872201596956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128107668906121) (lf 12885426230) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071984270166999206) (lf 1008922871206723668) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337))) (node (node (lf 88858040197222780681601030) (lf 6040240168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1513262256589733904) (lf 116561655005242) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16175177957) (lf 8855491120846208843872) (lf 16175177957) (lf 16175177957)) (node (lf 3318163) (lf 8781695095570539806740) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 792716001010778134) (lf 155653)) (node (lf 11208507526) (lf 131948911968296) (lf 11208507526) (lf 11208507526)) (node (lf 1728595) (lf 128656283091002) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 8855473108646722584676) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 1080958477629521964) (lf 855785095410728998) (lf 112710479126669)) (node (lf 132503030833297) (lf 15033172008) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509769) (lf 8412670166292385923136) (lf 123709622509769) (lf 123709622509769)) (node (lf 958565) (lf 1130507970007253012) (lf 958565) (lf 958565))) (node (node (lf 1220741) (lf 10469310492) (lf 1220741) (lf 1220741)) (node (lf 1441187619047702560) (lf 8486421102795223040044) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510338081) (lf 1117015866312949856) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 1130531061228175402) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 918820091930968092) (lf 121506572181645) (lf 121506572181645)) (node (lf 127557845983368) (lf 123158724870198) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129454243941) (lf 14227816532) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424567) (lf 828755799051681800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3285391) (lf 101165404782618) (lf 1335431)) (node (lf 129204227498147) (lf 1008911876090232872) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933972254741) (lf 1053958868151468090) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407411994831) (lf 137999045009434) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 12885426187) (lf 1044936280029069354) (lf 1695889)) (node (lf 30239992635415) (lf 864785690750533676) (lf 30239992635415) (lf 30239992635415)) (node (lf 52233044189211) (lf 8486511185782886891584) (lf 52233044189211) (lf 52233044189211)) (node (lf 1693419988130267224) (lf 1130525562327777302) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 963857191810515078) (lf 85765799723036) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6644359235) (lf 117659287601196) (lf 6644359235) (lf 6644359235)) (node (lf 6913024035) (lf 16644636792) (lf 6913024035) (lf 6913024035)) (node (lf 3293455) (lf 138004682702958) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 8265105201110486532124) (lf 6375858207) (lf 6375858207)) (node (lf 1053955576194228418) (lf 1026937269984591926) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136904835915977) (lf 9150666041026793046100) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 882796790993436704) (lf 13221568645)) (node (lf 11068532865974057410572) (lf 954875276826345512) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 52232775721031) (lf 15033172026) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074417) (lf 138001058430984) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9731940489) (lf 1026938371845161046) (lf 909834889216999492) (lf 9731940489)) (node (lf 34638576115739) (lf 1008900880973905964) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820749) (lf 963882483865796684) (lf 6241820749) (lf 6241820749)) (node (lf 958525) (lf 137999849668640) (lf 958525) (lf 958525))) (node (node (lf 118759605043336) (lf 1008892084880883740) (lf 118759605043336) (lf 118759605043336)) (node (lf 125907571876035) (lf 8855491092258906521644) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604257418583777378) (lf 1026932871938129996) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3391773) (lf 1130531063375659082) (lf 3391773) (lf 3391773))) (node (node (lf 2886000675) (lf 8634103132980131954716) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 1035951066443415606) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076604459) (lf 126458199326806) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391821) (lf 747674506507845644) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740061023700435124228) (lf 918820094950866972) (lf 127555697704992) (lf 9740061023700435124228)) (node (lf 7449468967) (lf 1080980466318344232) (lf 7449468967) (lf 7449468967)) (node (lf 999917878962176150) (lf 1026930679088971840) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1007699) (lf 1130496974353940492) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 1117024658043895920) (lf 8560289153779092930622) (lf 14161207443)) (node (lf 35738356211759) (lf 8855301941074556616748) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 14228717652) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17248952513) (lf 138001058676774) (lf 17248952513) (lf 17248952513))) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 131948912001078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65428391780391) (lf 8855491109851092566092) (lf 65428391780391) (lf 65428391780391)) (node (lf 3195179) (lf 6493929528659879837704) (lf 3195179) (lf 3195179))) (node (node (lf 1876131) (lf 1035922479140667432) (lf 1876131) (lf 1876131)) (node (lf 7449731147) (lf 954868679756480570) (lf 7449731147) (lf 7449731147)) (node (lf 7584194661) (lf 15704342618) (lf 7584194661) (lf 7584194661)) (node (lf 3178841) (lf 8781559983183671934988) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 828753600967917590) (lf 155659)) (node (lf 57727649128487) (lf 13422247976) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107619411) (lf 954875276826345530) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929839) (lf 128658162139236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112711552966797) (lf 105557411676171) (lf 972878685722574886) (lf 112711552966797)) (node (lf 131953275011216) (lf 1117018059967332392) (lf 131953275011216) (lf 131953275011216)) (node (lf 14564384969) (lf 116561118134336) (lf 14564384969) (lf 14564384969)) (node (lf 8121147479) (lf 1130525562193559572) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 900814493943431196) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197744817) (lf 112161729380396) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517664) (lf 1080989268317175908) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293449) (lf 855780694075883568) (lf 3293449) (lf 3293449))) (node (node (lf 990878240020267148) (lf 8633995046589074866204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829040083011) (lf 136352864600118) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129454243881) (lf 8855446078252865290324) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440955) (lf 7453277314084833198088) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3441009) (lf 828755800259641370) (lf 1597603)) (node (lf 128654404575394) (lf 1116998268757737512) (lf 128654404575394) (lf 128654404575394)) (node (lf 102762974726248130400518164) (lf 1008923970718318650) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436235982) (lf 138001460928574) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 113260302041222) (lf 112159246467148) (lf 999900284157935664) (lf 113260302041222)) (node (lf 11437512784544503578662) (lf 94564040228908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 8486529200181396406336) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315186360) (lf 1130494776270176282) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416376969) (lf 954848888547098652) (lf 12416376969) (lf 12416376969)) (node (lf 14161633475) (lf 11543461932) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 8412670172889455689804) (lf 15369789603) (lf 15369789603)) (node (lf 3227925) (lf 1130522266477199422) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 117653784674358) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1053959967663145046) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260741) (lf 6493920523659648335884) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1220741) (lf 3219847) (lf 1044926379994693664) (lf 1220741)) (node (lf 11879686285) (lf 1026932871938015272) (lf 11879686285) (lf 11879686285)) (node (lf 47834326425623) (lf 1053968763756265530) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445818464107210014896) (lf 1130514566271811592) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1204243) (lf 1117010364392734806) (lf 127555697705030) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 1080958476085575724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 1035940077903855692) (lf 15101305037) (lf 15101305037)) (node (lf 14020074998952721350716) (lf 138001460477984) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 50031738724379) (lf 1080949679992553500) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747322053) (lf 131952938975276) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789637) (lf 13690945612) (lf 15369789637) (lf 15369789637)) (node (lf 3211553) (lf 1130534363923857512) (lf 3211553) (lf 3211553))) (node (node (lf 6644129827) (lf 8634112140179386712092) (lf 6644129827) (lf 6644129827)) (node (lf 990904631520952460) (lf 1080989262411497526) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 109412288167125515646877738) (lf 131955757547606) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3211601) (lf 8560036924712169029644) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13490004101) (lf 1116978478555529244) (lf 1044939574134423584) (lf 13490004101)) (node (lf 62125695688745) (lf 1008923970718318632) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 13423345728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 138001058463756) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 85765531172892) (lf 8781695125257353756746) (lf 1220629)) (node (lf 11732417495893935505438) (lf 954873083708735532) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025162959) (lf 1035945575461994582) (lf 123710025162959) (lf 123710025162959)) (node (lf 3187075) (lf 1130514568285077542) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521691) (lf 954873082634993692) (lf 51129505521691) (lf 51129505521691)) (node (lf 12027664488512300269574) (lf 954868679756480566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407277777123) (lf 131955086458956) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326251) (lf 6125012661583527231496) (lf 3326251) (lf 3326251))) (node (node (lf 1876101) (lf 11543085096) (lf 1876101) (lf 1876101)) (node (lf 14966972619) (lf 1026926274868150330) (lf 14966972619) (lf 14966972619)) (node (lf 7315693613) (lf 8634103170363527299168) (lf 7315693613) (lf 7315693613)) (node (lf 3359067) (lf 747678904554356756) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 792716002487304214) (lf 548883)) (node (lf 1333122667058085896) (lf 6040272936) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14295916691) (lf 1026932871938015290) (lf 14295916691) (lf 14295916691)) (node (lf 61030076833839) (lf 8855491124144743727206) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918828892453732493) (lf 442375) (lf 909818389160575014) (lf 918828892453732493)) (node (lf 3691405347) (lf 1117019159478976552) (lf 3691405347) (lf 3691405347)) (node (lf 136903762026697) (lf 8855401031261475225664) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130791) (lf 1130494776001740822) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832446984211) (lf 774704903854850076) (lf 47832446984211) (lf 47832446984211)) (node (lf 140750441922744) (lf 8412670155297269645356) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 1080990367828803686) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244301) (lf 1130522265537675312) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 954848888949997596) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 1008918473160097846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738601) (lf 8855464092651374805076) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277119) (lf 101164197134344) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 999900282681540634) (lf 1409359877)) (node (lf 26941055131661) (lf 117661166649384) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 123151745499194) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 1130480481410842632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288473613) (lf 13691314252) (lf 8781695110963702595632) (lf 3288473613)) (node (lf 1581241) (lf 1080958476085542956) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 8634112159970596012096) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 1130507970409906202) (lf 2056315) (lf 2056315))) (node (node (lf 14563844233) (lf 1026906483658768412) (lf 14563844233) (lf 14563844233)) (node (lf 55531042021443) (lf 123156845821996) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442819) (lf 116561923440716) (lf 15772442819) (lf 15772442819)) (node (lf 3227927) (lf 138001863196740) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293663) (lf 1080949679992815644) (lf 53330676293663) (lf 53330676293663)) (node (lf 42336231399437) (lf 14362001462) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465800) (lf 8486511197877514797142) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227975) (lf 666609715362562060) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 3441021) (lf 96761721258016) (lf 73735)) (node (lf 3288719403) (lf 1117004865827602472) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 15704342586) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011597586608) (lf 1130534357481406472) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5570224147) (lf 15033491552) (lf 1044953873154637912) (lf 5570224147)) (node (lf 4094124061) (lf 7527136367765052981292) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 13691846732) (lf 14832738461) (lf 14832738461)) (node (lf 2105581) (lf 138003608223776) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897477251082) (lf 7527136358968959959068) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111478853765) (lf 112155286782006) (lf 117111478853765) (lf 117111478853765)) (node (lf 1062977070778040516) (lf 123158993305676) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162407) (lf 630578716770140168) (lf 3162407) (lf 3162407))) (node (node (lf 1859747) (lf 131951865233436) (lf 1859747) (lf 1859747)) (node (lf 1062970472097415308) (lf 15435874358) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234498218) (lf 15033172058) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3342673) (lf 882806691430170636) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 117656804573224) (lf 1071984262045827104) (lf 221195)) (node (lf 62126769446957) (lf 1080981565829988392) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769431) (lf 8412634137495366893632) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 1130525561656688652) (lf 2056419) (lf 2056419))) (node (node (lf 10537312403) (lf 918820090991149084) (lf 10537312403) (lf 10537312403)) (node (lf 12886466718) (lf 1080973873275338796) (lf 12886466718) (lf 12886466718)) (node (lf 123160269340830) (lf 14362935382) (lf 123160269340830) (lf 123160269340830)) (node (lf 3252619) (lf 1130534359494672422) (lf 3252619) (lf 3252619))) (node (node (lf 33537319477269) (lf 1026930676673052700) (lf 33537319477269) (lf 33537319477269)) (node (lf 128107668906181) (lf 1035933474257109046) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805726941351) (lf 8855401042256591503444) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522861) (lf 6272640657369000624136) (lf 3522861) (lf 3522861))) (node (node (lf 30239724216359) (lf 112155286749224) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510207053) (lf 1116998268757737530) (lf 6510207053) (lf 6510207053)) (node (lf 15906726117) (lf 8855473106447699329120) (lf 15906726117) (lf 15906726117)) (node (lf 3490139) (lf 792714902975676436) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 972878684648833046) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 475176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 963886874261880890) (lf 1744981) (lf 1744981)) (node (lf 13503516619794991923246) (lf 136354877866086) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 475143) (lf 855785095679164458) (lf 647199)) (node (lf 1466517) (lf 1117024657037197352) (lf 1466517) (lf 1466517)) (node (lf 15101272265) (lf 1035933474257322048) (lf 15101272265) (lf 15101272265)) (node (lf 2039929) (lf 1130507970141470742) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 8633850931400998748188) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4765294659) (lf 8265105209906579554348) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1117021363871088746) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 16845832262) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 8634031075386093895708) (lf 4228112411) (lf 4228112411)) (node (lf 129206509478091) (lf 13690830902) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835916005) (lf 8855473099850629562452) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440961) (lf 8560145008904202862600) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 8781695098869074690074) (lf 4630683653)) (node (lf 11068316686594672508940) (lf 128656283090984) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 990909030104334484) (lf 737338) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7584161841) (lf 137997836353544) (lf 7584161841) (lf 7584161841))) (node (node (lf 139273) (lf 14228185172) (lf 972881985465417790) (lf 139273)) (node (lf 34638710399019) (lf 918828887084318764) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869853) (lf 9150666030031676768320) (lf 6241869853) (lf 6241869853)) (node (lf 2056427) (lf 1130522264061280282) (lf 2056427) (lf 2056427))) (node (node (lf 118757323341960) (lf 918820090991296540) (lf 118757323341960) (lf 118757323341960)) (node (lf 11953940561512599404548) (lf 125355869110316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139264581) (lf 8634040108973627719756) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162395) (lf 138003608223814) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164884652048) (lf 8634085118581622439964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 59928551661581) (lf 128649974726710) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930565173291) (lf 8855464093750886432854) (lf 59930565173291) (lf 59930565173291)) (node (lf 3195211) (lf 8559955859918876213260) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 3383707) (lf 12348604448) (lf 1122439)) (node (lf 3154468903) (lf 1008922871206674472) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 954873085050912832) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 1130485979237498892) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 15301927012) (lf 1071984267011932264) (lf 12013707411)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 1026937276695609428) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249018097) (lf 792724802137096230) (lf 17249018097) (lf 17249018097))) (node (node (lf 86871888846994) (lf 8265006121918684200988) (lf 86871888846994) (lf 86871888846994)) (node (lf 125908377182341) (lf 123151745237046) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 125358016593996) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 7453115184498247565320) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 864785690750451752) (lf 12013887651) (lf 12013887651)) (node (lf 778319) (lf 16107044918) (lf 778319) (lf 778319)) (node (lf 7584194667) (lf 1080990361923141722) (lf 7584194667) (lf 7584194667)) (node (lf 3473749) (lf 7453340366678639755276) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42334217805837) (lf 1105960) (lf 828759099599880230) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 1035951066443415592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1549304248956297300) (lf 9150503900445091135552) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1859763) (lf 137998641659924) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 1026906483658653724) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356260913) (lf 7896125292435443646508) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843297) (lf 128656283091034) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 1130511270018580522) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280076) (lf 1117002669220626460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127557845983428) (lf 112163608428598) (lf 127557845983428) (lf 127557845983428)) (node (lf 1108013067185963174) (lf 1035944469373599828) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3260721) (lf 747672309632122888) (lf 3260721) (lf 3260721))) (node (node (lf 88859811084653856798556166) (lf 123151745204264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513271052682756112) (lf 117661166649402) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16175177933) (lf 128657893703776) (lf 16175177933) (lf 16175177933)) (node (lf 3342687) (lf 693636808134836246) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 101165136347158) (lf 286725)) (node (lf 126455045701766) (lf 136347495350312) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839167571) (lf 131954818023482) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 9150621013826612281444) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1116987274648551468) (lf 882806693175001126) (lf 112711552868493)) (node (lf 132504104607889) (lf 1035953265466703912) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930391) (lf 8486457142587358347328) (lf 136904298930391) (lf 136904298930391)) (node (lf 958549) (lf 137998641971220) (lf 958549) (lf 958549))) (node (node (lf 14295408773) (lf 774704901438930972) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047604256) (lf 8633995055385167888428) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332555800609) (lf 15034024032) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 1130534359763107882) (lf 3211529) (lf 3211529))) (node (node (lf 86321998758028) (lf 8265060165114212745244) (lf 86321998758028) (lf 86321998758028)) (node (lf 1044953874296242312) (lf 125357748158518) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500755045) (lf 8412724220483030745172) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522871) (lf 8781415865796572561416) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3309935) (lf 855768595756744730) (lf 1597575)) (node (lf 11544125602) (lf 1026926274868150312) (lf 11544125602) (lf 11544125602)) (node (lf 102762974726248130400632900) (lf 1080980466318344250) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436268774) (lf 137999850315814) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1302663) (lf 112163608428555) (lf 7453340383171314171946) (lf 1302663)) (node (lf 34638307581975) (lf 109962705944620) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 8634085138372831739968) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456473) (lf 1130531059885998102) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659209) (lf 864776894657511452) (lf 10134659209) (lf 10134659209)) (node (lf 13624713411) (lf 1008900880974168108) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7896161338824648720460) (lf 15504023779) (lf 15504023779)) (node (lf 3326223) (lf 1130511271360757822) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 8412679153700431380508) (lf 10671579287) (lf 10671579287)) (node (lf 128656686547147) (lf 1035944469373550646) (lf 128656686547147) (lf 128656686547147)) (node (lf 136905372803301) (lf 131955623329876) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 666609712812425228) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 91264163037216) (lf 10000375941)) (node (lf 11879686315) (lf 963882476215304232) (lf 11879686315) (lf 11879686315)) (node (lf 52232775720983) (lf 1053967664244621370) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856689) (lf 1130507969201946632) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456909) (lf 1035945571099918422) (lf 972885284000301124) (lf 11879456909)) (node (lf 34638576050203) (lf 1026915279751823404) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 112163608543308) (lf 6241820701) (lf 6241820701)) (node (lf 893021) (lf 138000118136864) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 1026906483658801180) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 9150638997438796218412) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426180) (lf 1053954470105006156) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490077) (lf 1130534361910591562) (lf 3490077) (lf 3490077))) (node (node (lf 3422871587) (lf 8855464061865049227292) (lf 3422871587) (lf 3422871587)) (node (lf 121509793800333) (lf 1080987063388209206) (lf 121509793800333) (lf 121509793800333)) (node (lf 58830516477995) (lf 8855491115348650704982) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457357) (lf 101164465258508) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188959098322862084) (lf 954848891969896476) (lf 130854232637472) (lf 1188959098322862084)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571222) (lf 1053952276853243968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811091) (lf 792710508083281932) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 16107233392) (lf 1044946171204288582) (lf 12013756563)) (node (lf 35738356211743) (lf 9150449846254446313516) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 117661166682198) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 17248821441) (lf 1130507971215212582) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 9150449837458353291292) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 475190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 9150639015030982262860) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244331) (lf 828744803935240200) (lf 3244331) (lf 3244331))) (node (node (lf 1417349) (lf 1053936877918584872) (lf 1417349) (lf 1417349)) (node (lf 6375989319) (lf 963875879145439290) (lf 6375989319) (lf 6375989319)) (node (lf 7584194637) (lf 16107044954) (lf 7584194637) (lf 7584194637)) (node (lf 3227993) (lf 8781695091172493295628) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 7453250300183650320406) (lf 286731)) (node (lf 57727112241161) (lf 112155286781992) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839151123) (lf 963882476215304250) (lf 5839151123) (lf 5839151123)) (node (lf 62129856897103) (lf 9150666049822886068324) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 774704907479523460) (lf 13422215175) (lf 999900283486847014) (lf 774704907479523460)) (node (lf 131954281685136) (lf 15301640232) (lf 131954281685136) (lf 131954281685136)) (node (lf 16711885015) (lf 8265105220901695832128) (lf 16711885015) (lf 16711885015)) (node (lf 8121147447) (lf 1130534358286712852) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474325) (lf 7527046286976412385308) (lf 14295474325) (lf 14295474325)) (node (lf 141300197695665) (lf 7896161321232462676012) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212121) (lf 1117018065336205412) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326217) (lf 1130507971886301232) (lf 3326217) (lf 3326217))) (node (node (lf 120956816359564) (lf 8855355975473992138780) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829979623499) (lf 1638454) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500754985) (lf 123159530176596) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506491) (lf 8191147077034557440008) (lf 3506491) (lf 3506491)))) (node (node (node (lf 873787397950718084) (lf 3457393) (lf 855785094605422618) (lf 873787397950718084)) (node (lf 15704875170) (lf 12885426216) (lf 15704875170) (lf 15704875170)) (node (lf 119311307530437) (lf 1026938369496236090) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407344877774) (lf 16845283398) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1187857) (lf 1035940073541779532) (lf 1044936280431722544) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1008900880973873196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 8634103152771341254720) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315055288) (lf 1130496975293464602) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563860617) (lf 963856087936057372) (lf 14563860617) (lf 14563860617)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 8634031101774372962380) (lf 15772475619) (lf 15772475619)) (node (lf 3277077) (lf 1130525565012131902) (lf 3277077) (lf 3277077))) (node (node (lf 14966579351) (lf 1008892084881145884) (lf 14966579351) (lf 14966579351)) (node (lf 5167996997) (lf 1008923970718318646) (lf 5167996997) (lf 5167996997)) (node (lf 1117024664621465828) (lf 1117010363385856086) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342661) (lf 828743704692031500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 1071947978161569824) (lf 13221666949)) (node (lf 15906250925) (lf 1035940071326973992) (lf 15906250925) (lf 15906250925)) (node (lf 65427317907527) (lf 1080990361923141690) (lf 65427317907527) (lf 65427317907527)) (node (lf 1085498367919587504) (lf 1130522262853320712) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1543675923) (lf 14362402902) (lf 130854232637510) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 1116987273641410604) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101304989) (lf 1053954476413370444) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 16844898336) (lf 2105595) (lf 2105595))) (node (node (lf 50031738740763) (lf 1116978477548388380) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 136350985551916) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 8412724216084984234060) (lf 15906709733) (lf 15906709733)) (node (lf 3244321) (lf 5460866824533992112136) (lf 3244321) (lf 3244321))) (node (node (lf 1368227) (lf 8855473069064303984668) (lf 1368227) (lf 1368227)) (node (lf 1062962225558880396) (lf 15301640246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407411962027) (lf 136353804124246) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244369) (lf 8781397853597086302220) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490069641) (lf 10470088732) (lf 127550328717344) (lf 13490069641)) (node (lf 62126769446959) (lf 1026938369496236072) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 7822338327135587500096) (lf 1777753) (lf 1777753)) (node (lf 2023651) (lf 1130507969470382092) (lf 2023651) (lf 2023651))) (node (node (lf 46731190509573) (lf 85765799608348) (lf 8560289168072744091736) (lf 46731190509573)) (node (lf 11732417495893667069982) (lf 1026930677746794540) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025162911) (lf 1053959973971509334) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195139) (lf 1130522264866586662) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 963880281889751068) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 963875879145439286) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726957799) (lf 136353133035596) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391789) (lf 6493947543058389352456) (lf 3391789) (lf 3391789))) (node (node (lf 125355869618308) (lf 3892756520) (lf 125355869618308) (lf 125355869618308)) (node (lf 16040714443) (lf 1035933474257109050) (lf 16040714443) (lf 16040714443)) (node (lf 7315497005) (lf 8855464099248444571744) (lf 7315497005) (lf 7315497005)) (node (lf 3391835) (lf 101165002129428) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3228009) (lf 7969786155846221561878) (lf 548899)) (node (lf 1333122667527872520) (lf 125351036928040) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 14430134467) (lf 1035940071326974010) (lf 14430134467) (lf 14430134467)) (node (lf 110620845065368920025317422) (lf 128658296356966) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828892453707908) (lf 1105974) (lf 8560199068592405823526) (lf 918828892453707908)) (node (lf 1466531) (lf 15435874344) (lf 1466531) (lf 1466531)) (node (lf 14564368585) (lf 117660629778496) (lf 14564368585) (lf 14564368585)) (node (lf 16712130775) (lf 1130496975025029142) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 8264916049926136627228) (lf 47832447049751) (lf 47832447049751)) (node (lf 140750441922736) (lf 8634031084182186917932) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589668572) (lf 1117019164847833190) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260685) (lf 1130525564072607792) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 8265096193911231774748) (lf 4228128799) (lf 4228128799)) (node (lf 99740291179273090748661770) (lf 1026932871938015286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 9150611997831264501844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 999900281473581064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3473779) (lf 855768596293861402) (lf 4630585349)) (node (lf 59926672416811) (lf 13422510120) (lf 59926672416811) (lf 59926672416811)) (node (lf 990910679573217476) (lf 126450683035706) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7584211049) (lf 1130484879457419272) (lf 7584211049) (lf 7584211049))) (node (node (lf 139277) (lf 963886877550231636) (lf 882809992917844030) (lf 139277)) (node (lf 16711688377) (lf 11543167020) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 126456722931776) (lf 6510321755) (lf 6510321755)) (node (lf 1007723) (lf 1130511268944838682) (lf 1007723) (lf 1007723))) (node (node (lf 14564139157) (lf 10469425180) (lf 14564139157) (lf 14564139157)) (node (lf 55531042086981) (lf 8634103141776224976940) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 963882476483821644) (lf 15772442787) (lf 15772442787)) (node (lf 3277079) (lf 1130514570298343492) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 10469720092) (lf 53330676293661) (lf 53330676293661)) (node (lf 6241755205) (lf 123151745499190) (lf 6241755205) (lf 6241755205)) (node (lf 1117024664621449416) (lf 8634085150467459645526) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3260743) (lf 7453151215494289850380) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 3473789) (lf 999895880608120864) (lf 188423)) (node (lf 3288719399) (lf 13690830888) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 16107044922) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 666609718516678668) (lf 958563) (lf 958563))) (node (node (lf 5570256915) (lf 1080989262411497479) (lf 1071975470918910040) (lf 5570256915)) (node (lf 4362575917) (lf 7822284272944942678060) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 963886881912307796) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 2105565) (lf 138004279394336) (lf 2105565) (lf 2105565))) (node (node (lf 85232590957989897410068490) (lf 7822284264148849655836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571875973) (lf 116553870164022) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 8634103159368411021388) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 6124949611188743929864) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 136349911810076) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1080992560946430006) (lf 1695823) (lf 1695823)) (node (lf 9224435015574619766954) (lf 1053967664244621402) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3375445) (lf 909828289194442764) (lf 3375445) (lf 3375445)))) (node (node (node (lf 352267) (lf 125353386082344) (lf 828755801064947750) (lf 352267)) (node (lf 35737416572945) (lf 14362001448) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769429) (lf 8486421113790339317824) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403))) (node (node (lf 1220755) (lf 954848888546983964) (lf 1220755) (lf 1220755)) (node (lf 12886466718) (lf 1117002670294368300) (lf 12886466718) (lf 12886466718)) (node (lf 123160269275294) (lf 123158724870234) (lf 123160269275294) (lf 123160269275294)) (node (lf 3285391) (lf 1130500274902138922) (lf 3285391) (lf 3285391))) (node (node (lf 33537319477261) (lf 1035937875927810076) (lf 33537319477261) (lf 33537319477261)) (node (lf 119310502109321) (lf 1053947873035026486) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365787996386) (lf 9150548947436481200212) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3178801) (lf 6494001586253917896712) (lf 3178801) (lf 3178801))) (node (node (lf 56628540153895) (lf 116553870131240) (lf 56628540153895) (lf 56628540153895)) (node (lf 7584096335) (lf 12885426234) (lf 7584096335) (lf 7584096335)) (node (lf 15906726093) (lf 9150621011627589025888) (lf 15906726093) (lf 15906726093)) (node (lf 3162463) (lf 999900282278887444) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1044936278686892054) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 918839882200645672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 116554273030202) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192090855) (lf 131957099724906) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81605370723245044590002182) (lf 109964048203783) (lf 909828291207708714) (lf 81605370723245044590002182)) (node (lf 1515669) (lf 16107044904) (lf 1515669) (lf 1515669)) (node (lf 16711950553) (lf 1053947873035239488) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 137998776188950) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517546408279781031942) (lf 8855211860285916020764) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 8412679162496524402732) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 15705112682) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 138002266783818) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 8855392004271011168284) (lf 6375596059) (lf 6375596059)) (node (lf 129206375243971) (lf 963886874261880886) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608659657) (lf 126458065109076) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473729) (lf 7453367386077380771848) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 765703198936973344) (lf 9463472261)) (node (lf 11068532865974057410602) (lf 131954818023464) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 990910679573102740) (lf 1026943867054456890) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13577312605488510992432) (lf 1130494775062216712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 117656804606038) (lf 999903583229689918) (lf 3288604689)) (node (lf 34638710399003) (lf 954857684640153644) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321749) (lf 131954281152576) (lf 6510321749) (lf 6510321749)) (node (lf 1007725) (lf 1130525562596212762) (lf 1007725) (lf 1007725))) (node (node (lf 118759605059732) (lf 954848888547131420) (lf 118759605059732) (lf 118759605059732)) (node (lf 11953940565910645915652) (lf 8634112148975479734316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930162520133) (lf 8855401037858544992332) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195163) (lf 138004682096710) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820304) (lf 8855446047466539712540) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 100344827939107644646129676) (lf 131948912263222) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564976683) (lf 9150611998930776129622) (lf 59930564976683) (lf 59930564976683)) (node (lf 3244363) (lf 8781316788803793485836) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 9060024331) (lf 111063023042592) (lf 1237127)) (node (lf 4228243499) (lf 1026937269984591912) (lf 4228243499) (lf 4228243499)) (node (lf 122609976631447) (lf 963880284305670208) (lf 122609976631447) (lf 122609976631447)) (node (lf 974931) (lf 1130488178260787212) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 15436144742) (lf 8781532989073698357310) (lf 14161191059)) (node (lf 35738356244535) (lf 8412580083304722071596) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001999) (lf 1053958874459881556) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249018081) (lf 1130500274633703462) (lf 17249018081) (lf 17249018081))) (node (node (lf 10604478619) (lf 8412580074508629049372) (lf 10604478619) (lf 10604478619)) (node (lf 8412670172896167502018) (lf 125351036928054) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365639) (lf 8634112166567665778764) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457321) (lf 5682272789415183171592) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 109962705862696) (lf 15235113123) (lf 15235113123)) (node (lf 909391) (lf 16643981366) (lf 909391) (lf 909391)) (node (lf 7315742821) (lf 15435874394) (lf 7315742821) (lf 7315742821)) (node (lf 3490133) (lf 8560145011103226118156) (lf 3490133) (lf 3490133)))) (node (node (node (lf 80999653353768227677749252) (lf 94561624227847) (lf 792724798580326438) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 1053965465221333032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709622509781) (lf 112163071557696) (lf 123709622509781) (lf 123709622509781)) (node (lf 1728691) (lf 1130494775867523092) (lf 1728691) (lf 1728691))) (node (node (lf 14295408787) (lf 1035913683047612444) (lf 14295408787) (lf 14295408787)) (node (lf 35738356260897) (lf 918828888023990316) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510338141) (lf 131954818023514) (lf 6510338141) (lf 6510338141)) (node (lf 3482023) (lf 138000118366250) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663780156267462668) (lf 13423050780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118760746287240) (lf 116561655005238) (lf 118760746287240) (lf 118760746287240)) (node (lf 1108016365787996326) (lf 1053958868151517268) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309873) (lf 7453232278088559411208) (lf 3309873) (lf 3309873))) (node (node (lf 88859811120682653817520134) (lf 125351036895272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716473472877428752) (lf 13422510138) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16175177901) (lf 9150666047623862812768) (lf 16175177901) (lf 16175177901)) (node (lf 3408225) (lf 6125012669280108625942) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 855766396733489174) (lf 548869)) (node (lf 15436406918) (lf 442408) (lf 15436406918) (lf 15436406918)) (node (lf 6107603027) (lf 136352864600122) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 126459138850916) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479093893) (lf 11543085063) (lf 101166210400294) (lf 112710479093893)) (node (lf 105564995944592) (lf 1053967664244621352) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272279) (lf 8634031095177303195712) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 1130514567077117972) (lf 2023543) (lf 2023543))) (node (node (lf 1745045) (lf 774704901707366428) (lf 1745045) (lf 1745045)) (node (lf 1441187618913386528) (lf 8855355984270085161004) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321697) (lf 1035953272043389028) (lf 6510321697) (lf 6510321697)) (node (lf 3227913) (lf 101166881873968) (lf 3227913) (lf 3227913))) (node (node (lf 120956816408724) (lf 8412634117704157593628) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663051) (lf 128656283090998) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 8486511196778003169364) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359035) (lf 828759097586614280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3342703) (lf 828753601236353050) (lf 1335443)) (node (lf 128654404575394) (lf 1035933474257109032) (lf 128654404575394) (lf 128654404575394)) (node (lf 102762974726248130400632852) (lf 14227767354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796814) (lf 138000118751274) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695879) (lf 1638535) (lf 855785096081817648) (lf 1695879)) (node (lf 65425170161703) (lf 918828887084285996) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 8855446067257749012544) (lf 52232909905947) (lf 52232909905947)) (node (lf 136904835801273) (lf 1130534358420930582) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416376981) (lf 109961632202780) (lf 12416376981) (lf 12416376981)) (node (lf 14161584323) (lf 1053936877918961708) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 954875277229064268) (lf 15772459235) (lf 15772459235)) (node (lf 3178773) (lf 138001460543550) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 8634040082585348653084) (lf 12819095707) (lf 12819095707)) (node (lf 128656552321218) (lf 1080980466318344246) (lf 128656552321218) (lf 128656552321218)) (node (lf 132506789388489) (lf 136353669906516) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 6124985642184786214924) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155205) (lf 3539321) (lf 909818389160312864) (lf 1155205)) (node (lf 97318390292621) (lf 112156226453544) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 1080989262411497530) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419314353) (lf 1130511267736879112) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456905) (lf 1035945568885194763) (lf 118759604551750) (lf 11879456905)) (node (lf 32439015923739) (lf 1035922479140782124) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 1008918480139583564) (lf 6241755165) (lf 6241755165)) (node (lf 892989) (lf 138000520839200) (lf 892989) (lf 892989))) (node (node (lf 32437539397651) (lf 1035913683047759900) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907840311491) (lf 128654404042796) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418583777348) (lf 1080976068271882316) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3522845) (lf 1130531064717836382) (lf 3522845) (lf 3522845))) (node (node (lf 6644097059) (lf 9150611967044938924060) (lf 6644097059) (lf 6644097059)) (node (lf 130305886822541) (lf 15033172022) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261609034) (lf 128657222615126) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490125) (lf 828753600296828940) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740061023700435124228) (lf 963856091224653852) (lf 972881979022753824) (lf 9740061023700435124228)) (node (lf 1450033) (lf 14227767336) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068054) (lf 1080973874617516096) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 679987) (lf 1130500272888872972) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 16644104312) (lf 1071967769371164742) (lf 14161240211)) (node (lf 34638576148527) (lf 105564659515436) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 1008923977697722454) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1157561459784024256) (lf 1130511269750145062) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143888236557) (lf 105563585773596) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167501956) (lf 109964048203830) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 128656551526476) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260715) (lf 675614715594063880) (lf 3260715) (lf 3260715))) (node (node (lf 1876141) (lf 1080958476085461032) (lf 1876141) (lf 1876141)) (node (lf 7449731143) (lf 105559156588602) (lf 7449731143) (lf 7449731143)) (node (lf 7584194605) (lf 16643981402) (lf 7584194605) (lf 7584194605)) (node (lf 3277145) (lf 6493929535256949604372) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 828759098526138390) (lf 548875)) (node (lf 57727649128457) (lf 116553870164008) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430150867) (lf 112156226453562) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 131956697071716) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918820095555379332) (lf 117656804573238) (lf 1044936279760633894) (lf 918820095555379332)) (node (lf 1466419) (lf 1053968763756265512) (lf 1466419) (lf 1466419)) (node (lf 123709622493385) (lf 8412679173491640680512) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986798647) (lf 1130488178931875862) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 7822194192156302082076) (lf 14295408773) (lf 14295408773)) (node (lf 106115624272048) (lf 954857685043019820) (lf 106115624272048) (lf 106115624272048)) (node (lf 141302345490649) (lf 15302459492) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178765) (lf 138000521019440) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 58829979639883) (lf 954875276826345526) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 8486529211176512684116) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 855785093397463048) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3482023) (lf 882806692369694746) (lf 1089541)) (node (lf 1417261) (lf 112163608428584) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 1080981565829988410) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 138002266234954) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 1080976069815566412) (lf 1071953475719970864) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 1026915279751790636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 8855464081656258527296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531562716496056) (lf 1130500273828397082) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139159) (lf 85767947206684) (lf 14564139159) (lf 14564139159)) (node (lf 1017928978064244931) (lf 8634085127377715462188) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007363) (lf 8855392030659290234956) (lf 15504007363) (lf 15504007363)) (node (lf 3326229) (lf 1130531062570352702) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 1026906483659063324) (lf 14966841503) (lf 14966841503)) (node (lf 6241755211) (lf 1026938369496236086) (lf 6241755211) (lf 6241755211)) (node (lf 1080992019110461640) (lf 14362034262) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162439) (lf 7010429357724455305228) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 3391869) (lf 101166478606368) (lf 1613957)) (node (lf 15906218125) (lf 1053954470104891432) (lf 15906218125) (lf 15906218125)) (node (lf 52232641372183) (lf 15435874362) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731837104) (lf 1130525561388253192) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812111379) (lf 125353386082394) (lf 1044946176573243466) (lf 1812111379)) (node (lf 4362575931) (lf 11543199788) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 1080976074177642572) (lf 14832804045) (lf 14832804045)) (node (lf 2056429) (lf 138002265882656) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 10469457948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 112713432342661) (lf 105557411708982) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 8634085144969901506636) (lf 15638241477) (lf 15638241477)) (node (lf 3277089) (lf 5534653800828964536328) (lf 3277089) (lf 3277089))) (node (node (lf 1400995) (lf 126454307012636) (lf 1400995) (lf 1400995)) (node (lf 1062970472097464460) (lf 1053968763756265526) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407411765419) (lf 1026943867054456922) (lf 131407411765419) (lf 131407411765419)) (node (lf 3260753) (lf 7453250294686092181516) (lf 3260753) (lf 3260753)))) (node (node (node (lf 900799099506311300) (lf 94567060045864) (lf 999917870841004064) (lf 900799099506311300)) (node (lf 35737416605737) (lf 1035945568885194792) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 7896125303430559924288) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023635) (lf 137998105100300) (lf 2023635) (lf 2023635))) (node (node (lf 1243008891726479364) (lf 864776894657396764) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11732412989545260630046) (lf 1035937877001551916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269340878) (lf 1080981571735781462) (lf 123160269340878) (lf 123160269340878)) (node (lf 3219847) (lf 1130525563401519142) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025429) (lf 109961632497692) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504854511622) (lf 1008911876090232886) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407277777063) (lf 8412679184486756958292) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440941) (lf 747672307484590088) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 105557411676200) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 1053947873035026490) (lf 16040845519) (lf 16040845519)) (node (lf 110016382146554406048989228) (lf 9150612004428334268512) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440987) (lf 6494001592850987663380) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 8560081966206000955414) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 128649974464552) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1053954470104891450) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666798638) (lf 9150666050922397696102) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 253969) (lf 13422878778) (lf 8781559997477323096102) (lf 253969)) (node (lf 1466515) (lf 1080992560946429992) (lf 1466515) (lf 1466515)) (node (lf 16711885013) (lf 1008911876090445888) (lf 16711885013) (lf 16711885013)) (node (lf 16577781975) (lf 1130500273559961622) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256632915856606773254) (lf 8412490002516081475612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140750441873584) (lf 8855392013067104190508) (lf 140750441873584) (lf 140750441873584)) (node (lf 140752589668568) (lf 15436677222) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293453) (lf 1130534360165761072) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 8412670146501176623132) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385788735498) (lf 1035940071326974006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282160193960349040680) (lf 125358553464916) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375425) (lf 1044936277747367944) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 8191210137324945391642) (lf 1409392645)) (node (lf 33538124898317) (lf 125357748158504) (lf 33538124898317) (lf 33538124898317)) (node (lf 990910679573217428) (lf 128649974726714) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584210993) (lf 1130485978969063432) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214731785) (lf 1008922873824018516) (lf 104465953243198) (lf 2214731785)) (node (lf 2039993) (lf 864785690750566444) (lf 2039993) (lf 2039993)) (node (lf 6241869909) (lf 8855491103254022799424) (lf 6241869909) (lf 6241869909)) (node (lf 1007707) (lf 137999044624410) (lf 1007707) (lf 1007707))) (node (node (lf 14564139145) (lf 864776894657544220) (lf 14564139145) (lf 14564139145)) (node (lf 55531042021381) (lf 8855464070661142249516) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 8265105227498765598796) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 1130525565414785092) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293649) (lf 8412724189696705167388) (lf 53330676293649) (lf 53330676293649)) (node (lf 5167947789) (lf 125351037190198) (lf 5167947789) (lf 5167947789)) (node (lf 1925227) (lf 8855446079352376918102) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 7969660049559096819724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 3506557) (lf 104465953177632) (lf 319495)) (node (lf 4228259887) (lf 963886874261880872) (lf 4228259887) (lf 4228259887)) (node (lf 122610110882003) (lf 16643981370) (lf 122610110882003) (lf 122610110882003)) (node (lf 958547) (lf 666609718919331852) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 1080989263955099748) (lf 1044957171689521246) (lf 10134659219)) (node (lf 4362575901) (lf 7896071249239915102252) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 116561655054420) (lf 1826911) (lf 1826911)) (node (lf 1941725) (lf 138004682096672) (lf 1941725) (lf 1941725))) (node (node (lf 87421711769747) (lf 7896071240443822080028) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377247941) (lf 117653516009526) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 8855464088253328293964) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227943) (lf 828739306377019400) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 94561624227880) (lf 12013854883) (lf 12013854883)) (node (lf 647243) (lf 15704342582) (lf 647243) (lf 647243)) (node (lf 9224444022773874507946) (lf 15301640282) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391829) (lf 972878683977744396) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614411) (lf 131950455947304) (lf 7453250308979743342630) (lf 614411)) (node (lf 62126769446953) (lf 737320) (lf 62126769446953) (lf 62126769446953)) (node (lf 1549291054346977364) (lf 8633995066380284166208) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056371) (lf 1130485979774369812) (lf 2056371) (lf 2056371))) (node (node (lf 14295408787) (lf 85767947091996) (lf 14295408787) (lf 14295408787)) (node (lf 1564830) (lf 13423181868) (lf 1564830) (lf 1564830)) (node (lf 1008928926440472734) (lf 125357748158554) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3318163) (lf 138001058709546) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 1053952274437324828) (lf 51129505521677) (lf 51129505521677)) (node (lf 128106595131529) (lf 1080969471201902646) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394278) (lf 117661971955796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 828753600028393480) (lf 3211569) (lf 3211569))) (node (node (lf 56628540137507) (lf 117653515976744) (lf 56628540137507) (lf 56628540137507)) (node (lf 7584096333) (lf 112163608428602) (lf 7584096333) (lf 7584096333)) (node (lf 15906726061) (lf 126458870415456) (lf 15906726061) (lf 15906726061)) (node (lf 3277151) (lf 8560145015501272629268) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 8560145016600784257046) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 954868679756480552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51133264076869) (lf 1008922871206674490) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192090831) (lf 136355146301546) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187975) (lf 1116998269764829248) (lf 972878685991010346) (lf 1187975)) (node (lf 12349489300) (lf 16643981352) (lf 12349489300) (lf 12349489300)) (node (lf 16711885001) (lf 12885639232) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988264583272) (lf 1130514567211335702) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14429642899) (lf 9150359765465805717532) (lf 14429642899) (lf 14429642899)) (node (lf 5033746499) (lf 8634040091381441675308) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1117024662405972080) (lf 7181475939) (lf 7181475939)) (node (lf 3244303) (lf 138003608961118) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 1053955576194228418) (lf 116554273030198) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136905372803303) (lf 8855491114249139077204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506497) (lf 8191264170624869285896) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 792724797103849504) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 136352864600104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761367) (lf 1053965465221333050) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 1130496974085505032) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 270353) (lf 1008923973335646294) (lf 1044939579503476798) (lf 270353)) (node (lf 33539064422427) (lf 963864884029112364) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321741) (lf 136352327729216) (lf 6510321741) (lf 6510321741)) (node (lf 1007709) (lf 1130531060154433562) (lf 1007709) (lf 1007709))) (node (node (lf 972878684649324680) (lf 963856087936090140) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 112713432342723) (lf 8855473077860397006892) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930430971973) (lf 117661435084876) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244315) (lf 1130522267282505802) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207516225552) (lf 123155772080156) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 121509793849541) (lf 737334) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076801099) (lf 125358687682646) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342667) (lf 6272586616372495335436) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 136348502523915) (lf 118759604551712) (lf 1368199)) (node (lf 7449468971) (lf 1035944469373550632) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 109964048416832) (lf 135804653068439) (lf 135804653068439)) (node (lf 974899) (lf 137998104789004) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 15435874315) (lf 8191327250706466537534) (lf 10403111059)) (node (lf 35738356244527) (lf 8486367059599694495788) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001951) (lf 1080980472224153684) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249018049) (lf 101166210785318) (lf 17249018049) (lf 17249018049))) (node (node (lf 10470252690) (lf 8486367050803601473564) (lf 10470252690) (lf 10470252690)) (node (lf 7822338331541218279556) (lf 126450682773558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808365607) (lf 8855473095452583051340) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522857) (lf 675614713043927048) (lf 3522857) (lf 3522857))) (node (node (lf 1417379) (lf 918828887084204072) (lf 1417379) (lf 1417379)) (node (lf 5302214727) (lf 109964048203834) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 1080992560946430042) (lf 7315742797) (lf 7315742797)) (node (lf 3359063) (lf 1071933684510670860) (lf 3359063) (lf 3359063)))) (node (node (node (lf 81000833945388945089052676) (lf 94561624227851) (lf 7969786164642314584102) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 1080987063388209192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441764553) (lf 7896161332227578953792) (lf 119311441764553) (lf 119311441764553)) (node (lf 1126035161941164210) (lf 1130496974890811412) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1286293) (lf 1053928081825529884) (lf 1286293) (lf 1286293)) (node (lf 35738356162593) (lf 8265060173910305767468) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338137) (lf 136352864600154) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 1130514568553513002) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 7822338307344378200092) (lf 86322065875085) (lf 86322065875085)) (node (lf 127556839309448) (lf 117661166649398) (lf 127556839309448) (lf 127556839309448)) (node (lf 1108016365720846502) (lf 1080980466318393428) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359031) (lf 8191102041038283653128) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120685952419553286) (lf 126450682740776) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1513271053890732048) (lf 125357748158522) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 15906676941) (lf 131956428636256) (lf 15906676941) (lf 15906676941)) (node (lf 3440993) (lf 7010456384819777716246) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p40977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212c38252839d5a170c75c44f389e638e2940d1c304ce481293fc25304aa3b6293ec3e51dd149ee0d582f6a4f3030c916527781b2473293ac0a1233d49ce14e8e34a4e31aec312862d0c5e0f548fe526f9d9e064c74f5249a4923a3c0c88e90a4db063c762819103263ab48d58e94a4d7045c06880cd1cf149a610e91ef813a47643b151e78d76479c8f78a98a4cf1aec114822f23cd49960e185650401498e41c8756a4c3045c74a525f8e9a494641c8706a48b015c10492448dd73c8c12c919907ba1bcc92886eb035646ac75582f11d860be40c8812b024e38f473e805302ca474a375d19924a21bcc74986eb03263b0a928c6bb00e601d47558ed9034e4832379c0bd1d851bae8cc8e9300aa3c8c1ee8259013a1c6c38f86eb0de61d243998ec324a2015408c843f05e20be40df84fb09de3bbc2278ee8a4bb170c775525b8d76478208ec055013a480408e5251819603449285259887e113c27c8eeea4af030404e525590b61e1a929c32507a549468e68eaaa49f02a417b524d817a02e471d524b8d7632e2924c19303323aa23bbc7630eee09ea923c6bb17ad49160198062a4873bac2b28f38a483212c38851a7a34e09ea91fceab0aca3ada88dc6690d96446c41851bb8a8619a48dd8804a47b181c6f1523b808e023291cd22b245948de03a80570386485410e8755246b212c3b151ffa3fe1d5a919c057242948c638d88490e1d48be0248090a45b00f4046522b8da248a60928186a44f0f8c1f38f38a3f71ee437cc09d0df21c9237bc7530eb61bac37b87030f6e47ea912c71f0139376e060825923ee3ab477e8e3f07ce18dc6ed8c4d029a027438d871f0dd61bcc38187b323f747ec0335223813a0db438f922190721eca90fc2490451487602b80591dd1486e03a82590d760f7431b8e131bb6313410c827b0eea1bac38d8753013a48540a68eaaa4330fac27c5217838208b290ac1c303f5484e18f9211889e0dc2907c56506d948360b080270459482e1f38f0ea413034437a520780c6000c08b51fda3fa02723bbc84b0eed4816366831705e11bd637a809ca40720e439952018e6647fe41c871e8deb1bd439051fd8e4609f43bec6f70ef947ee003836ca3f3016474e51f780e601d475651f590921cc28f9c09d2347468c38151f190461d028f7c219143547b635d81d5045947ae17c81b8a3d30c2417846f58dea1cd408b51e784aa015c8d482f905e147960cc8116a3c71b3c35d825123c3073c11651df90921eba8eec3d900b2067404e871b0e3e1bac37987c90f660fe426c836aa3b71cf48ecc84b0e39475e37591d58e9206ea377c0d100aa1bba8e9c1b9013a47468d18748a39f028414346ef8e361c7438f86eb0dde1bcc3a4873d0e6606ec0a884d9023147360d38160a35f082405e91af00ae06e43a691cb8de61c1c03451c98e6a208c3ac51c7822e018c8e2c73110921c0a8e1c2b305e147060dc80ef237f1d2c8dec84b0e513c8e17882b31e4546ee42d8830a3731aec8ae51b78dee1d6a40cc851103146d63ad809d0dee1c8a8d9c71323631bcc39580eea35f063c0c881931d8246ac75351ad838607e28d5c0df02c146a613c91a7813a46963ba91a390921c6a8d0c16302ca059c7468e75233f0114046519d87ca3cf28cdc0a105ed466602f9197839a080a8cac05f039a0812416c63d0dfb1bf4416519381520bca3c2c34b0e03133c21a41d98e021e120ebc1d703b219fa8c8c5a30d511bfe37f8844a31f1e5c181518d829605e28c5c0ff027545b68b68786a3130744016518784ee2cda8c2c1cf008e07b28c1c40f22e9460618182ad0f2e1dfe42d877ea2ff06bc17a517d856e0a7a8bdc1b5060545e60808186a2ef103c240917589a2040421b51738566041c14f46a18d021a828b8c695091a1b7c3f9c2b50d591f6642087d88f1b1fcc401878c8fd7216c3f5516f8fd645b642d883aa2d716ac35447df90b61f7a8b4c2850155459e33991228df71b2c42986fb1012150a8b2c4cf0bfe0d5c1e45163907e21043ff51618aa61b5c21a515f803600a41af515d839e089a8adc6dd0d6145663a988490ee9455e3da915590461cd28a9c6830a8e454636588091082214a0e8c1d103a619fa8a7c3eb0751453634a84eea29719248a4c3ef0155451e26583cea28b1b7c35851438d261aba8a0c3d707f944fe1938329053619fa3fac8490fe944f626583d2a277126435851398c061b6289bc6bb18a544d602d80c700dd44ce02d913186ee01ba897c3f9225b1ebc895c8490f9111a607a81df0059118e234866f08c513ce72584a91c9d13be27980a909dd44a620a84172249449e3658301109e21443cc512583d6078c016512389a61b62890c4b90d6e0e342ef911f895a447636587eb2237216c426511983aa089288bc6810d3e150c88ac83d100f21444035113847a44463658771105e2152887c603221b132c36c510b8d6e12e41c684b0a21312d4257510781ba039c0c35105893a1ab26dbc6790cde080c2bd4d739ae6362c2388db69ae711cc23a8d72a2071a0434686a0a203322416a8b16a1ff0b5c16c8ae292c7258c16a891ca1fb1044209802ca1f7178454b50f98c12182c04e50f78d720a4416e82cf059143d625a86b709b2102c2564c6198ba11cc63050f396fe11cc5c150f184e6179c11e50ef83ea084234ec6810d39) (ReplayFast.packedGroup 6 0x19216fc073031e12a477781af1dca4a3c16f838f01392306368866b0d9a19d403a8ec51dfa113c23585150a06230296dc25d04a63c321c5c25d1e4d026604c81a907160bb4777438b81321aec176838b2427478476c438b813249f41c581a71dca4b6c0a28787031e02a402986bb00ea097404e871f10721ecc9848eeb0b863bcc316855524263ba2985c031006639849428e7ca613026493e838b0152014c35d83a91dd20c64227836aa603099478252ff85fe09fa97ec44f1861485e2aa8204a3d718a4317888b8a060ffa1c5d1ab01323a4c176c0a5232d02660a287870352069c8d5818f00a602641768e911d363a8c05b826125f2222c97e91eb013a396c38d871d00622124425870f0dda496c74a81c30716057c0b1807d04322d92908c6bb235a07e490b8e94911746ac0d382ed1d36098474880b7013205143c380530d9a0c5474b820905fe222c98042ed80c20bb490880b7249a3b1a908c2ed013205143c381a9031e02a402992ff04123c5476392ef24224bd297fc099031e4bfc13091c6a60f1aec8d681f9240f485c76251c780a6481c3fc875b03f2004400291c6a40f014c3858737240d4c161f4919c85db0bb404c8a06a3ff47fc0ff52ff8132069c0d48053250e3b2c79680b700c61c24908c82325fe2efa176c1450f0e069c10682ed24224c0c797521181420bb4146820d017602640a287870352063c054805324224bd44118bbf260e4ab4982530783523b5497f8f490c863d1a76aced50c863b5a982c053017605143c380a9031e06a404c921125ea208c0e180750da21b3c35d85c3260a494c7a0530584c202640c7805307d202745df871f10721d5c10085651d9a4bfe3a78735031e014c08b811b019613640af81630375484636886cd25fe4bea176c0bb01320be490882ed25f606a436886cd25ff496c78085150a062f1a97dd25b1d890bb61308099028a1e1c0d4818f0152014c97a88230f260bb2908c099028a1e1c0d481a7031e02a40298ecb016e496c77c92f510461cd43a781170372032c97d4099828a1e1c0d481a7031e02a402986bb25fe0a9404c8ecb1e5a082410681f303ea02dc7868f2f24b63be403a930305f24c143148f3107d2170c04e8f290e3e0ea441c8f2706321ecc90853058c863cc41f4850323a302748e881bea607496c77c80a901421b4436786bb051a4ab43218f310b863ca4929c3a524a60ea297fc1450f0e069c8d580530d9a3a4474d80b704c24bfc18a924704120bfc4519301a3563a440d38e9b05fe06a475192f9031e46a411791b91d2a08645fa52ffa35647ac72d803103523a8c97c81a71d36098474880b7031e014c97e809d0e3a212c376871b10921d24381870f028a1e1c050806303e20e2c0af8163037201f417c822f050d0e2e8d58e9101521aec01480cb01b20ea400b8e771d3e0e2c0b8807ea3d746ac0d48ea325f2069c74d82611d2202dc0c7805325fa027438d88490e924a148f5923aa5fb01d40388e9525ce396a97cc3e51d3902660d380530d760a949438ecb016e018c38187051092212c38d87310e224be404c825504b63c3477c91b925ce08b41178e6d004e01f497dc16302bd4be60d381a91e5a063c02992f91d06033408c844f1e4d4be60d38ecb016e06a4796818f00a64a14736807125ef0f6c04e52479e1a0a9474b51eb82c646ac0c78e9123d6491a97ac25b038601d435d87210eb2027410085550c2218b48ce8f48a5e7053c96592f1a4061cfa8ecc017013a476437647698ff21da2977c6bb23c23bd2976cec1058a3c12975c3a91e211ea641c87a88f731e543dc52e98c860a32973c6bb048e08a2972c6bb07aa0f7477992e38c8618a2918d23101394b8638e809ca3b70b1404e91db029d44ae04e83ff22561c6a96fc03300a602dc0b2806525bb1ca407752db816e3b0a935d26b022e032c0af5249831e057492452d99dea0b1478652d7a5560c1a96ac0c5050d4b4e0b181671cd748ec73552d18d7608b2967c053015e01f403292cda4a21c4a965c0d1022d4b2625a840b09b212ba963c4d91be14b160d382f2a58701d410d52c184224afe3ae8842a57b1b4414380a1018a05740b080d903194aee16a826f060d4ae61378271196d1e264288788a56f014c05b81930372045c901874ca56b208c3b352b38da21b3428c84eea5631ecc1b652af8fa61e5438c52ad818a092c143523b818a092c91d52ab907e1e6a37cc6f90fa51e1e3c386cd251e4a4416d9294a5531a7c952c6cb107a2144427475d905e1d728d1c09d23460192951c01b007a06340af529f8d9a04c41895277824e0c4a37fc6ff0fb9458e8b1850aa48f1b440509247050d1e1e3c39136a48f092c0c647ed8dd63b723cbc8510fd91e1e3c386bb19720acc33b92771e311e1e94f86b305f20b3c1788e2b1e32491c14882cb0f0e1e2c42d88410f2e20ec3c192a3056e4a92953c27706014a9635d8e1ea5471a3434f82ab04160c02950d2030ec94a7e35d8a98a31f1e1c42d918e907f210441f529d8e46027294dceb323563a6a94cc0eb053d1f5e42887d6a52f03fc14f5277853e49dc758529585660c4a949c22d1df14a3e17c928f226d4a4635d8bef251f1aec92382dd19714a3679483e31e614a2e0d382f6a513161488b51ab834a46aa943c031006639b4741928581b205fc0af47298e52)) (q (ReplayFast.packedGroup 6 0x14c0df81b902c61bbc39887351092208c38187750e421d645de8063005e00040028031177639ae0c780a901421aec12a827904fe02740fd822f0c5e183404686291ce92ef60d782091777140c78a46ef831e02dc0dc81bf0d9a0bc43088317035e026437782091d5e3c540b285011d0204d478946ef831e02dc0dc81bf0d9a0bc43088317035e026402986ef1776472c3bc46ef9d7a1bbc08c80cd053a39e25ddc163035e063c068816502ce04643778f151ce63a2c12a8279045e49d2377c4d914ed18460d791e91e3e02647588073016e063c029925b25a63bdc377825b25ed07f60d780b70132063c05480530c222eec3c38eaf24b63ab497a88230e9e3ac40dc830902c607f25ddc18f0c2202dc029807301a24b2c95b873502c6059c41181fd0e421d6477383091cd506c616f8099031e3bec0d8861117763acc78680d1256e058c0b3923b1cd92eee0c78efb0362184416f80b700a61b3435d8261238e08345dd8229177a034496592b70e66058c0b3883903fa1e4418a82e9058a48ec7314bbd81321aec11491f7031e02840298eaf1d7e3ab414581c30c863b041ee809d247e1c7c9318200977706c40c78efb0c2219ac16f809901521b4433986bb17763abc125818903fa0a043148ec1247e15fc5e94bbb831e02dc13080a900a61b3435d807301a24b2c95b87350e66058c411883903fa1c843c88315050202741748629058a052c9798bbb0c122ef20d8cefb022202640d882df031e014c7558ee501a24b2c97292b70e6639840b18165107239f43c8927504923b6412e9213858a0ba277dc111013206c416f8efb1d563b9490981651cfa0a74771521381323aac05b818f00a61aec93f82c524254b9604c8eab00e60b7c05b818f00a61aec0b381b924fe1d3c16288231db21c54114822f006201f293fc0d100e649fc0a74efb822202640d880b7031e014c36886cd054a3acc0688efb02c6061c0c492e50372011418a874d0e9e20e441187070e661f3c08c843f09de13ec03280a1006a3c94125809105160eac1e0862f22823ca277dc099054a3acc0399293016e04440c780a100a64c340178031006a39b4792808d011e48ec11783c1248e3ca4104825507ae46a216fc0b7022202640c780a100a60be416f82f11df60a94759807325ca4a4c986802f006200d47368f25011e48ec1e092471e52082412a83d7261f47cc034530d81323acc0688073016e02a402986bb00ca1c0c42486e9002e0c641d48f29063e3c9a949c6bb0382070c94952e5816e063c0b1930d03761d3441c870725c94c3604c82f1054a3acc06881110362063c02984fb09de10fc08c873110921c0c972c6d1013206241788111016e014c0348209255a491a93fc73f0e7a20e442587330e9604640dd9253887e13ec2774efb85f20b7c17880b70132063c02986d11d563b9403980d105ba3b8c77d8163030e053c08081350e7e1cf46138eed1072212c399874b023211bc0dd4efb81323aac36886cd129e05940da8e7d188604d428c42df85f202dc04c818f00a60b7c0fe8eab00e64b2c39887351092208c38787030e423bec04e80b70142014c9298063005e00c4730923b011a3b74124927ea4a70264755807305f202dc05082691dba48ec1438e61045e482e018930c9df702a4339866b0d760f7493e8ef31dde18b40d78ee505fe3b74972857a83fb02dc04c818f0152028436886cf0d763bec30881fd1d5e1e1c92d8ead04b6471c106828d1d7e190c7609253250507f60c78611016e014c03992cb0e6a208c390875903fa3b9a308c0b7041209548e341fd80a6063c965873510461d6439888490e061c3c77d80b701521aec9058611238e018c131800525e607f4781c5550c59184605b80a100a60834143828d045e4c3c308826325e6190c92d8f02a61f01cc35d81c1000a08b4731930d82ce01f2308c72100e6063c04e875901521aec10085550c5a4bcc3088de318a6052c4e852f3a4b63c12905c053031e4b2c39a88230ece1d643908073016e02a405086bb0386096c04e82010aaa0a1c316822f043a086c97a8611058a06bc7984efb816e063c0298efb00e64b2c39887351092208c38187210eb24bcc10492ad1dcf063c05486bb25de070c12d809d0402482c2aa862d1e2d0b7e17c80990da2062416f8efb00e61b4404c818900a6063c77d92cb0e622124381873510461d6497982090e6620e439f80d102c63b9c0a8814f09524ab49778f15042e06bc96c52f3816e063c05480530d76471c031825504b6098c00292ef03fa4b9c2aa862d1e093bee05b8099031e3bec8e3825504b63abc9738eac9df7026410493089dcf058c05b8099031e014c77388230e6a1d3c965811b037610fc27d84ef1d6e113c75e4ee78da202640c48163016e063c02987091df6018c10493091dce03449795309a55a3aba77dc7590e421b4404c8189016e063c05480530d7600d498483a50782022c799822907b23bec12d809ca6130014986820926114c3605b818f0152014c35d91c703fa098413185551e5218b47914ee78da202640c4818700a6018c1048ee726134ab47884ee781521aec1d2808b255a08a414e920525b10b7e36880990312058c05b818f0152014c35d8eab00e6034496587310e6a1ccc424882310721c0c390873f029e054416f8eeb074a0f04773928f806a) (q (ReplayFast.packedGroup 6 0x6ac17e83e987d2098c1328ee487d33bcc1308f3085fb02ec16f81ab03f21aec17e8ef31dae3cc47a483e923c23c121f4c0991d8201cc0c78053233a027438e884b0ec61cf405480a10d760b140e1821b045e46840a78153002612a47a283a51e7a0eac8ee42fd81760b7c0d581f901320bf47778f2d1d7a496c78082c507d20f9c79d43e9a4b63c040e180991d7a01cc0c780a900a61aec04e871d0e3e212c41c87630f6608842e18f4107523cec18c920e85fb02ec16f81ab031e014c36683e91c5e0c5417e88a300e6027438f88390f6620cc39b8ec31dca3bac7358edc9cf30bfc64f47379cf21cdc10492ee9cf31b340d583150d760704949822d25de3b1477f8e6b85fe12a464f473787d2063c02980730d9a06ac18a860d0aca3c9c73587371d9e12a40d84e6b8e6e0bfc73581b08e6f01cc1f48c9f0e6e39ae2548f1091471b3416f81ab062a0fa404c818f0d763aac7598ea91d5e3ab410482ff045a228c0e0873685fb1b3416f81ab1c5e0c541f48099031e01d417e8eab1d663aa475781c304120bfc39b4e2f87d202ec04c818f0152014c35d8e2f0f0e496c8fb9283013a0ea438f923f1d6e0c6441c92b09c5f0bf497d83e90176063c0298073013a1c7c41c87b305fa20cc39088230fee1c6c424870f0d7638bc2548eff04524b9c117920b1ce138be0c7850309c92ef677f84a91bb920ce05480530d760ea40158319045a3b649078efc85fb02ec05486bb05be06ac1f4818f00a601cc04e872110461e4c17e83a906321c7c41c87b310663b0c9078ecc90670b7c35d80a903560fa40c7805300e6027439088230f260bf41d283ab0e3621243e48832948f140c62148338a060fe217ec18f0d76291c17e88331e510bf635986bb058a0bac61d82ef18a60bf425484a7094617042dc8eeb1c5e0a9c150911a948f1aec7658ecf058a170c2548c3685bf00bc35d82df23c23a52306d1b503f50b7e01781f91d464be4749860d01323a3c039818f0152014c35d825b05be3a9c3168555148e07ec3ad87f90e462eee05d809c948f08241068e970eb23a9216fc02f1d26096c0fc8ea325f2026474786bb05be3a7c419c4a90b86378a16fc0991d1e01cc0c780a900a61aec1d48e9d063215941b687b310721c7c04e80b71d2107e60178099035e06b474d8e8f1d2607e492d8e95058a0b7c0fa8b6485bf00bc0d68e9303f2082474b820d1d4a1d6404c8e8f035e3a6c92d8e95058a0b7c62747918ce619ac35d857f18951d6605486bb25c50b7e339866b0afd07e601781ad1d2606bc74d8e910cd602a433986bb05be0bfc74b81f91d4e1c5e31687590c5107e630680991d1e01cc13080b7031e014c0fc875b0ff21c8c1ee809c83f309840fc82dd14350b7e01781ad1d2618340d78e9b04c202a402986bb05be07ec2aa862d1d4e159474e460d8d7607040e1822d1d290b7e029802f035a06bc74d80991d1e3a4c74880b705be01cc130818f01521b3435d875b0ea61fe442487230eea1834923831504fe4a4431790f90c523a9a306c1ad005e02647478e93035e3a6c130818f0eb61fe43ab88390f221c5c3068e95058a0baa306c099035a3a3c0398e91016e1aec11492e7045e482c72d42df80e609840c780a90d7648443ad87570ff220e43918791013a0ba41628e95045a00ac1d483d71d3d00be01782df0c1a026475482a525f60b145b2460d805e1834765477b81521de635d86290c5a19cc33587598c8615ea39bc26300a602e404e871b0e3e212441c87750eae09fc0fd860724951bae12a80a90d7618b431485550c5e07ec8ac827e8c1b00bc39b8ed30c1a0b7c05486bb0dd60bc43ac825504b6098c7638ec51dae46e414086288eb302647548073031e02a402986bb1d920c2476380b90eb23b5c31686290aaa18bc13f877910721d5c0fd9215240d1d9e1168ec48eb33b1c1f4926723ce3b12375c2091d9247a4763460d805e026430687370dd63aa239bc1af1d951bae039860d05f20b7c0178ed30dd6082410682f1031e028402992931e1a3cbc143828d24b64ab43219303045e3be47368f3104b602bc1f492688dd70444017860d1da60be416f80a90da21b3c35d82f10dd61cdc12a825b248e3be411692e7005639b41d483cf1e520ec42548a468e6f4a4c039818f0152014c35d80bb07b6027438f88390eae07ec2aa862d1e62159479346f1821a10ea377c851106619a2375d293031e014c37786eb03f11bbe05486d10d9e1aec12a825b1e1a3be411692e7005639b41d483cf1e520ec44f946eb8eb61fe439b92ca8c1b0be416f802f01323aa403982a504c2063c050805325961cd441187590ece4c1c1048ec725f60a1c0e182c5045e086a16fc02f1d8506c65df82dd187500be16f81b1005e18348f48ee28c23140c0df460d836206bc16f802f01521b3436786bb1dba4814375862d0c52194c77781110da219ac36686750b421454774846b03fb140c2278ce6805f06bc05b8099031e02a402986bb03fa1844377874d0e9e20e441186f10e0e1ccc3ab87210ef600bc031820903e607c47578f1500e6034404e801707c20c64975402f816e063c029800100060464017820903e64bdc78a402f805e3c542278f0e805f00c40028001005e02dc0c780a900a61aec12a8e6b04fe02740fd81630c5e183431491ae8ddf18440d780b7031e) (ReplayFast.packedGroup 6 0x1c8441187931e0a1b343678e27265e193c98f8ef4a65f47b48ce82eb05f2302436686cf051a19242d091949c4f47b49828073033a014c8ce809d0e461fe4412871f10721ecc7828e270d660b0c15e9327265b15548ca53278c364c9c30c53299daa1aec97991e126514cae0188080a6533b549828073033a0b6c1f48053013a1c8c3fc88250e3e20e43d9866b0d7619cc2bf84a3094e1acc77e8e271db2159470a8c4f0c320b0c15e93278bb6481e029930706de0c8c9035325813a1c8c3fc88250e3e20e43ab860d03fe18640e382a70c66446a991cf450ce619ac99151e78412479a991c57f2643490c62751cb895200bc92d8eff25ee0b148e5531f8c6e31528e5c6d10d9a14545238ece9dab1aec8e58ed507da0e941d48f3b07560c64988c3d901761aec314862d0c5e15541fd912d260d3b568e58ed524b63c04988931d83223b4a988d1cb1e8200bc98a9310a6330f5c029831f06d94c5635d862d0aaa0f5c05d807300a6097404e871d0e3e212c41c873d0ec61ecc3b38f3b260f014c1b64ed5a3963d0476a927b1e593cde1848f1e9dab472c79d831f01460f5c05d8ed500e6014c35d819b24b63c0412e809d0e361c7438f8849109620e43e487630f660db42aa86250c5e0fec1d5838d075a0ec410f8f371ce64c0e117922ea3bb0e941d483ab06324772980c09d0e36212497ac7c907f5485e104860ca39700bc36886cd0d9e1aec8e586290c5a485c1d292f50751485e90b9302a4f700bc17b51cb9daa485c25483ed1e7249ec8e55217805e1b4436686cf0d76485c1f683a5075218a431692f58056009400f8325260e02aa90bd2f504ba4c54254819d1daa01cc02986bb2522034405d83db013a1c6c38e871f1092212c41c87c90e7a1d8c3d9814f26320f6c05380a31e72485c980821aa5eb12a435d92eb25ea0fb401283a8a63739c412881f9846607e298ac05d1daa00bc36886cd0d9e1aec97a825d262a0fb41d283a9015618a4316802b003e0c94983d30707a54c56254819d00e6014c35d80bb07b6027438d871f109220e43e487b3262a4c66314862d0c5e155479c931787b602ec02983ff09b20dba98ac073095202ec0ce805307b6027438f88390f661c7442587630e7a1c6c424870300ba028c79c921704364c040a793138006019290bc053038200540e1836d242e3baa980c1630da21b3c1179301011a024c02483c8a6031b4436783cf1ce201ec60c52f589524bac97d92f51df93b5676a802f26024c4617b8f2ca61b00940554ed58d9e1aec76a83ed074a1b441d4832507a6007c012802b005e1b34314862d01564c1e04280c50ca616640f64ed59daa4c0e254802f25ef0bdc7944ed589521aec16292f700460094053822d1da94c0635d82c523c23c0293dd27b1e514bde35d82c525ee478477e52fb8d764be6116802b07da0ea297bc2c525eb12a401786d10d9e1aec97583ed074a0ea41d5802b06320c941e992f523bb01cc05d91dca5eb1aec12b80ab045a031477a52eb8d76478477f52e59e92113c75352758cea19ac2359274a5c70b140aa52d3800e0192965d1e91ded4ade1628c3a8e4b1c9404e52b1858a4a4e35d8e2ea5233a8c2548e9e87170e2c8f68efca51f0f7479e527da33a49f293fc3db1e7549f677c825f1e6149d674a8f0124cf113c6d7524b98760b1474a8f01089e13a28acd1590751489e1d583a4a4233b140b28e7ea41f0eac1fc520b80a60462903c44d223548162aa8206a3d7007410251cb8cea135c335846b187630c4254844f1d3d46d63c392831d8146be2e18396a34b0b740dc519d84ba4c028acc71f10721ecc18c802b00a6485c1b6512ba51e3ad287cc25d1d893bee2548c3a9dcf1aec3e687d310721e543d9872506da027418c831f04ba3b561d48efe9d9347dc756825d1cfb140c8954e6ba4a21f32717c5c318a5228e16c911a8ecf09741628013002a05541c882208eb3113c08e42ed84e209cc516402f85da00ba39bd2271e7a0f7c7a246f982ce0bfc4b342fd8e3602720fcc2ff058a2ada04cd2db04ae3be2017c02f1d8602dc04c8eab00e61cdc0c7805303f23bbc93e86f8805f1aec17e81f900a600bc3b38ed3016e1d643bd8f1505fe1bac0e081c311451d663b382fd03f208241068f150eb23d1a451c22d1e011d9e39b80a90d760bf431685550132063c02988a30ece3aa405b88331c5e08b401581c10752183403b8eb89c5f47dc75681c30c1920ce1f28eb68ecf228c39b80a90d760bf43168555031e014c03988330ece02ec30683e51d991d9e35d81c103861d9a419c0a90d760bf431686730cd620cc2c0857a906702dc03988a3005e1cdc05486bb05fa18a4317818f00a61dec7178833013a0bfc8d2827e9c5f1aec1f28f0f05fe1bac0e081c3045a3bf2451c0a90d760bf431486050412083445180b707b620ce04c82fd1c5e01cc30280a90d7618a44518737031e014c37cc6f9106538be75787591d7d228e76a8ec6906702a435d91eb05f90b7e1628c32805f1cdc05486bb05fa18b42aa82df035607e4017818f00a64a6c76592931e5a01cc05b83db0c1a08241068f0d0eb23cba39bc2fd05be06ac0fc802f01321b44366883304c2095412d929b1d963cb477c8f0d0eb24b9c79781891cda1454106873690670b7c0d58ee504ba496c76c473782ce140c47c42fd85be)))) (q (q (ReplayFast.packedGroup 6 0xc418f83b100fe1c4c388883910961ecc3e591e6839302ec0e44753854a10062e18b6085f7017c05541c9829200bc17d825d058a07241f584f525a64ca420092530e0f1b3436786bb07ba4c9c79e44018d7605241f583a9064a3ccc716802f09ea13ec18c83a5075601cc3598ee9251e1de47878209038600d402980670e061c143838849109620e43a987610f4e1f340fd822104360ce419d84010a42178411884b70b061bea994c3d925a7052401781c907d613d427d86bb074a0eac17d825d033601cc029809d0e36212490352538d760ea41928025074a1b3c05580c5227907260e483d91e720f5c0e451eb85fe2fba712c0691147497c0df41c985f6072445192b11e71228e0e482fb04ba01cc0cd8053013a1c6c42487c90292087c79e8717805e13d427d86bb0c5218bc1ff42c3833601cc161421f87de3cf20e4c2fb04ba072402f80730336014c04e871f10721ecc38d88490e0618cc0e5c05325a5072638b860505f60974039819b00a6027438e884b0f761d8c39e82c52646181433586730afe0b1412e819b00e61acc35d84ab094a1d9c2e183950442312c10f85ed0022070c0e581c90ac2053c71288a28e2f052436686cf0d761c5c92991eb1e8a0fbc993c6290c5a15bc32952538e2e0bec16292531dd63c441048a1a8e2f0bec12e80730336014c04e871b10921f240a4802f0d761c5c8f58f4507de18a427a862f264b13ec1ff51eb80be0bec12e80730336014c04e871f10721ecc38e884b0ec61cf438d88490f920b140a4802f0ece4c648f3836b0aaa0eac1c683b1087e47ac10f84f9045e028c1f780911ce91c5e0a486730cd61aec9298f4507de1c5a929c2fb04ba01cc0cd8053013a1c7c41c87b30e3a212c3b1873d0e3621243e482c502921d9c017805323ce0dac1c6843f044213e40e183ef1de5479e029836b24a60fe217dc14905f6479c98e92fb07b24a3a98ec3d91df9479e1f586bb075200ac116802f07d613d427d86bb07520c641d283ab1dfa44bc8f352078f920fe217dc2fb07ba0bec132819b00e6014c04e871f10721ecc90391ed1dfe483c77e51e7805e014c8f3520f80be481498c520785f63b5692d8ed4a3cf13e421f836a9dab0994039819b00a6027438f88390f663bfc76c8efd1c63159498c42fb82924bcc01786bb07de13d427d8e3123da18a477e8ed50c5e0bec8e5c7af10921f241ff4e3185de3b3476a8e30a38f082479bc2a5238d3b561ec83d71e713b3612b82611db938c617783ef033601cc02986bb013a1c7c41c87b30eae0bec714cf030713014c35d8ee91dfa3c3c1168209038207ea17dc02f07de13e421f805325d60c7c1b542ef87de1de2161c0d1037b0a9408e41499daa06f40a48f3b071202ec2b18f2d263a3d24177825f07ce01cc02981c30586159417d860c8ac702ec039819b058a3d242b18f150b7f1b3436786370c9e31522b1cf491e760f9c12f8053013a1c6c42487030e3e20e43d9856300be1c8441187930b7e18ce90293068b7f1aec18c83a901464cba2b1cf491e760f9c0298eef0aca157e969836c871306f492d8f0085f7082478a4149837a052405b8ed285d7159462541499daa06f47a48f4102923cb492d8f010b860bac177d1991ddd0bae0de86bb05863c541048a98858700bc79b82f282933b540de8f49029247b49588f0082933b540de8f4907c601cc0cd805304ca027438e884b0ec63bbc0a48f010b860b140e18220829306f47778ed51e920f8c039819b00a6099404e872110461e4c25284ab1c621acc0a48f1504120e2431982c305de0bac89b82a705420bec2df911a858718cc039819b04ca0b0c15e93250ac6157c88d438984ca1aec8d3822f22b9052638e884b0dda1c6c424870f037a01cc02986bb25ce08a41168e73045e0704018932b00fa0e240a48016948f18dc3f68616837b46640de47ed80a61aec25386070fd9129e02986bb094d1fb61ff83fb09b20eac1b58319074d18c633586b30d9a1aec30386311a3a446c34086851c56387c6d091e909261ab2253d30706de0c6426c920f074d128e051828c837b02ec8e58ed5265219ac339857f260a067403981bd148e4c14039819d1e62097c029809d0e461fe4412871f10721d5c3d9871b10921f2425184a70d661fb42b29215262e313c30d82090bb60b1c15f8e29240d1fb677287ed1dc5291e7938ee923ce3c3a0deced5260a01cc0ce91cb26523cc412f8053013a1c6c42487c90cd61aec339857f0da21b340de8c4f18a6181c9998ecd0a2a291a0dec073033a097c029809d0946129c0a582c7057e06f498f4f1b9e4e0bcc1848f1a837b1c6c4248749005e4c9c0de85031d994c7e0178ee5263e0bca993c7230ff2209438f88390f66097c01786b30aca4c9c17b8e2a837b3c9c17982f9037a3b32994ced52396067403982c504ba4cc405d930500a6027438d87211092208c3e4879326520bba99ac325018a0f4a994c66b0ce615fc6279305266a4ca477453358d76314c30393338aca222c761533181763bcc12e866b0ce615fc9828053013a1c84411879326614c3698683a8a663313c177932983ea286a8e5d25b23954c7e1848ee29e633c8c79851cba39649ec77c51dd8a6e07b28e5d1cb1daa02ec99491ed1dfa47b48ce84a3094e1aec71380a323b9389e8f6930500e60674029919d013a) (q (ReplayFast.packedGroup 6 0x14c04e8e270e3a212c3dd86331e5a3cc41f58f29063e48f2319c2df23da472c93e807300a6027438f88390f661c74425873d1c4e017c0a4928f058a05540098632a51f47b478083eb241f1c7c41c87b323da483c77f4e27a3960b7c0a48073005e014c04e871f10721ecc713820709ae19ac33a846b24ce3a6a713c07300a6027438e884b0e7a1c6c424870301460524947872110461fdc16f814909d2139422484fd1c4d081e02f8203040e009c2aa8123087e0dba8e5c2df23da05241f7921b23964b2e7939293a56e3bf290dc19b033a3cb2902c6d10d9a140c90d51ff82924ada8e5c3ed07de0b7c8f6807300a647fc8e5809d21f343e476551ff85be47b40a4807300a61b443668515239602746e985031e5a097478051cb85be017c902855d8e3e20e43d9871d10961cf498c93070aba3ca276ad1ff01390b7e93d82de8ecf3cc48e58ee485bf3b543b38ee505be052494987791e623c9c8e5c6730cd6472a949c14900e60fbc1f58f271e623ca42b2831f263248f43d88f4790961eea3b3c7671dab0f541ec83dd0ef23cf23b3c2df1daa1de41f4802f09f210fc3bc80730336014c04e871f10721ecc7a3871d10961eec3b1873d0e3621243e484f509f61aec79e83f907561d9c1d28f388ecf05240398767076246bc73792e71df93d1e0298f469dab0b7c1f783e907de0fac039819b00a6027438e884b0e7a1c6c424870302924a3c76a92f2a51f0b149898154a497014c04e871b10921c0c03380050c1916fe14180aa85bf0b7c2df8f26a47b46bc1c98ef907624b9c73645bf85be16fa90dc5151ba54846024808e8b7f052461d82c50b7d1d9e0cd80730ece16fe92d8efc85bf0524339866b0b7e1de42bf82df1dca44dc79842df8b7e1de41f483d900e6014c0cd82df0139479e76c92e71cc10b7e1ec87790e3e20e43d9871d10961eec38d88490f921c0c0a486bb05be479c1d283a907560c641fd923d260d479e1ec814900e6072c98392430aca0e5c7778ec30c0e222a16fc6cd0da214540a48f491dae4bcc28182de9e8f0dac1b78319063e18c49218f448b7f0524339866b0b7e3cb4772819d1e8e3cc48e5c57f226f15946ee4f4787b2052403980530d760fb4794831f1e364c642aa855b0c4a190c7974f1b8f621ecc42588390f761c7c1c9809d0762096c73692e71df116fe1ec807300a6066c78d83e9013a1c74425873d1e8e10fc89b80a7029200bc2df513780e6066c029809d0e42208c3fb814924b6492a7a3c71f10721ecc38d88490e060f64163c053058d3cce029871d0e3e212c41c873d0f6615741b54f1b87da066c1ec814900e6014c36886cd0d9e145478d809d04ba09849758eef1db23b0c9738503079e39841d88d409e370fb41ec8149005e014c35d871d0e3e212c41c873d0f6615741b59307087e155431286431c623a96752855b1dde113c7494ea59e8e113c7524e31814e16fe091819b00e61aec01380cb01ae08b40aa8151058a48422aec19b029201cc009831f02aa0b149754149817605220e4c09d240204620a4c1c9029249ec793439f813a1c6c38f884910721c0c3d982c780ca001c1b542bf8d9a1b3c35d9326829346641ec855d029200bc15f84f509f613e421f81c900e6014c7188f311bb616fc0a6809d058e0e7a2dfc66b0ce615fc2df4e3180a61c42716c19105ee3b2a2aec02f02920afc27a925303924bdc0e48053057e052401784f9087e13d427d855d0e223cc41ec80730da21b3435d831f06d61ebc3d9884910721f2438f83f907620e34716809d029a300c24185189c5b47b412f8e63018a0bea388c3d90d7618a4316862f0aaa1c42318c6bb075115760e482bf0ef23cc41f38149005e13d427d84f9087e01cc0298631073e15742b28e2d04be02740c88ec28abb014c15f8149005e13e421f84f509f607243bc8f310c620e7c1f3866b0ce615fc039855d189d38b635d92430aca0ea476c802b04591c468e5836e873f0f9c35d871b0e3e212441c87c90f660fe41b5836f07560c641cf92428c63072415f87791e620f9c0a4802f09ea13ec27c843f00e6014c18f836b0f5e1ecc42488390f921c7c1fc838d226e15760a6809d04c64c7a15fc1c902921b3436783ef1e620afc2ae8f0f0c9e466431b8ee904122a722aec02f03920afc78d44ab84122a5215fd19902920fbc36686cf057e193c0e48f310e22097c1f583d500e6051402986730cd61aec2bf84a50b860b1c04e814d18a512960298f111dd6490c104921a858f1c7c41c87b30e3621243e48053063e4c641b58565087e3b74277863726490afe0e4814907d60afc79491e91e390afe15f81c902920fbc79892930e210afe0a483eb039200bc97b83d500e607240a483ef1e621c4412f8053029a027438f88390f661c6c42487c9057e0b1c25584a5063e4c641b5855d0ac210fc27784fb0c620ffa388d19902920fbc36686cf0e22193c0e48f31028a19cc335857f24b61d822dfcc4f0aca16fc76e4ddb84b2098c76e476180a6018477a8ed9041215946ed471183921c448f692cb1df11c460e4814907de3cc41f583d500e6014c339866b0afe1c4499087611c5a4b9c76c82631c6249b48fd47618da21b3c03c83b1079e3062388c1c902920f54039802f02961d843888e2d25ce3be417983091ded38b692d8e628ec305241f592ea8e23) (ReplayFast.packedGroup 6 0x38a2752c14907de1eec1ea802f0d7644dc8d58161004e08b4752825d234f098476c4ea5863e01dc05d80530d761c1c04e85550e3e189441c86430f663a941b5513782920fbc3dd83d501761aec75582610e0e15542ad86250c863afa16fc0bb029200bc36882df1d6605740b0802101b20e440a4929b1d664a1c3c3805307aa0fb41f78f291e5a44dc7934dd982ba058401080d90723469c05542df81760e440a4802f0da20b7c6ec8eb702ba058417d80d9234d376605d83910ef10b7e35d80bb072218a4317862d0aaa0b7c12e80750292014c1ec87110f7602746ec871b0e3e212441c87c90f664c5c1fd92271e810e460a483ef0f760fb41ea80a705be097403a8053013a1c7c41c8733072246bc8fdc149005e3adc8e5c161004e080a8d7c149005e014c6ec8eb91e8246ac0b08e9f0196389a1c8c2df00ea09740a483ef0f760f54029809d0e3a212c37683ed22b201d40a48787005e014c75b8ee91e7205840e183910196036400b80331d0945660a483ef0f760fb41ea802f1bb23ae47a08eeb1c5346ac0b08e9f01961d66152875885bf052401786d1017638a48f68ead05be05740b080d922b20bec8d3c0c5031945660a48ead23563a54017816101b239fc019878700a60fb41f78ddb1e0238b489bc3911e67113c0328f2586d63b9e8ef87029cdb052401786bb1d66483477c4e298ef202ec0a483ed07de38a47168ddb0f7609841ea8dd89c5b052401786bb1d6e483477e4e29829200bc35d8eab241a3b626edc149005e1aec75c920d1dfd37660a48787071a1d823ddc19f03463a8c8d58ebc8ec301dc02986bb0e0e02742aa871b0c4a212431792f48e0f014c03b91fb2631052605d81488c673b9479886730cd61aec2bf8f270aca37622aec7a30f420c1a1c5c2ff17cd0e260d88c9e840f49747794149840e0e241ea83d90e0e49ec78783dd07b20f5c79e81491dd23c9c79c820925f6157498e43898c66081c36686cf0712193c1c581490e2e3cf2319c20707163c3a1c4c02f05ee0e2c0a4838923da4b2a1c4c38b0c660e2c7938149256e081c039805307161d8412b809d0e3e20e43ab83890d7638a21c4c207029201cc02986bb07de486c7748f2704c2082404e871b0e3e212441c87750eae0e242aa86250c5e06c413f43899dd2014c90a83888ec3081c787438b840e0524339866b0d9a1b3c792864f07164664791857f0e2e44dc76e438b840e1b343678f250c9e052477391ed1bb60e2c0cd8e6c87173c9477391ed24fa05241038ddb071601cc02986bb013a1c6c38e884910961f243dd87611e623be431b91af07f6489c79447619e4a3b9c8f6927d00e6014c04e871d10961d8c39e871b10921c0c0a482070d9a1b3c3278ddb0ec20b147164ee7840e1b343678f250c9e0524039805307d23b9c04e819b1e621c5c7864ee78d9a1b3c327871b10921c0c799871700a63b9c7794f338cd619cc2bf8edd226e3c5a792c38b040e052436686cf0d7618a431686530b423402773c20900d10e2e8cc838a9cdb1c5c7984e2d829201cc02981551872000c008806704e2086a6edd2d918751d8678287178c6e3792252cf15089e3a5a1c5c20702920514339866b0d9a1b3c35d838b0c9e15fc38b819b033a3cc46f286371dba3c54977856507d637642e184a48e2f00bc17b838b0e2e085c10387610292376c71692b71dc938b60398053013a1c74425873d0e3621243818149028a082492580670aca000c79892ed02a9376e95b8f0c8ec30fa46ed8f228e2f081c35d81450716478433586730afe1b34367864f0ec23c121c5c02f07de0e2c17b921a871700bc17b838a8ac749c410c8c3a87170fbc103814907163bbc78a8f2d0412496c780855d858a284a1c5c6bb0aba47841c5455d87da028c103807300a61aec96d809d0e36157442485550f92189431783fb23fe0eac7728f291e1a0ec41d68209234e39b49818f2487170fb4103814900e600bc0298ef51df2095c04e871d1e66212c21f844f0e7a38c474a4207805e081c16fc3d507b20f5c93f84f524a63ce2103c02f040e066c7164207a4f6081c16f807300a6158c1c5809d0e3621243e48ee70e2e3c9c8f68149005e1aec79d84f51e7a494c77e82c5186e43e62e18f388e2f1c5c79d4ee780e6014c16f85630716027487c8f268ac7081c16f91ed029201cc01780531dce456493e809d0e3a212c3dd85631df23cc479691af09ea494c79445638e3e20e43d9871d10961eec39e82df23da0524039802f00a6158c27c84f5087e494c1b5920f00264b8a2b1c14900e63d247808563235e3d028acc2df23da1aec31486430e2245647964711805e014c27c84f5087e13ec38851598292018435d8f01262a0b148e58f409dcf081c16f91ed00be052403980530d763b9c93e809d0e3a212c3dd90f91df23cc48d791591e5143e639088230fee0b7c8f681491876139416285031d893b9e0a48ee71d96135c9024ee785be081c35d862d0aaa18a4321862f23da0524039805300c21aec77390f91d8a0274162855d23972ff41d283a9067e0dfa773cee71115081e93d8206a35f0c7c8d74e27889e0462319c19b1e4d081e1038f2705be47b410381492525081e8e582df029201cc01780530c66066c0cc921b1e623a6c1f58f29063e48f43de88390f66081a319c2df23da472c93e814900e6))) (q (ReplayFast.packedGroup 6 0x3b347878ee91bb61c1e8e38e9c85bf0a8410f82bf05420b7c10f87069c473bac8e38e9e9bb7067c0ca8e90946b02dc05c8ec68eb70c7c1ef80771d9a00bc0b080cb2356014c04e871b0e3a1c7c424884b10721c0c37687330eae1d6c51a8bbb9d26496408c4a35805e058406c80cb2356014c0e1801700663a0473b8209054a46b23adc02f02c2036477a8e7f248a3b62383c02f02c200848d5866b0d7619d431680ab0aaa02b4383871189f238b427a47079d9a052433586750f7611ac2dc8f111dd63a7c7a08209089e0a944fb45b987be1c1a16fc2a1043e052475c82bf043e052475781491d56082418f81490f0e19cc33586bb0c5a18a42bd85a126220e3451a42a1843e052401780530d76029c1ea83ef01761eec1508161004e0364116809905be3c3c79c8e8500ee027438d88490e0649141018ee885bf087c35d802f05420584013822d013203640a483ef0f76029c16f82050aaa16e204cd2db01323bd22b1c0bb00a639fc019806485bf1aec017821f05420584013822d01b2032c8d5814907de1eec05d83d500a63b343888075013a1c6c424870305be3c4477592451d0d0b7e18f83d5043e3b340a483ef0f7602ec02986bb005e0a840b08027045a46ac06580d90e2201d404e871f10721ecc3c385b922b20dac2aa81b10ac61292150c14907de1eec05d83d500a61aec7578eb91d7a3adc12b80770e0e0c7c04e85550e361c7c3128849107218bc3e487b307fe0dac27f844f1d763a3c0978eb0843f05243c3802f00a61aec16f821f1d664a6c7988161250e00a4150807504be170c79483a907aa0fac05d8f2d0342468a150ce6d043f0b7c01786d10d9e1aec10f82a123da376422683a507524cd417d42a1843e052401786bb05421d6c1d48eb70f4b00a40b0475b85be087c0178dd91bb510260178161019646ac0a4878700a601dc1f185c31db23a5415281170e6a208c390809d016e3b12153c1490f7600bc0b080cb2356014c7828f490ec201d4982873510461c84713809c85430b7c1f4821f029200bc02986bb177613e421f8ea5074a0ea41d5802b00520c6419281611d6a3b04755923f006a0f9c1b887af0f621edc424884b0ff21e94376875b06760ce411681490f0e177428f8e2300a61acc8fb8ead038648549328017041a0a9c150840923753a9610f802f177613e427a82df0cd619d46ed91ab1c5b121c2334ddba4b611325ddc66b05be19cc2bf83e9043e052401780530d761eec6ed83a900520c640b08ec1247e0f9c1b688df0f6620e438f8bba9c5300bc0b080cb235605243dd8ea725ca3bcc152811d1c4f02dc76b4ddb85be05243dd83e9043e00bc6ec80bb0e6e05247608eab1d7215943834dd98da23762226c14923690b0633586730afe129c226421f814e00bc160821f2396170210fc1490582087c3dd82df07d2376a10fc1490f0e087c1f590f91c59376e05d83d5005e014c35d85c12356058401380cb045a3bf47748e9d00ea0a9437a47ed87aa05243c380530e2201d404e871f10721ccc3b085c31dd6139474f476180a63a9c2728ef28e230f540298ddb1db23a5403b82a5013a480493045c182923ada2dcc0bb07aa014c3838ddb0abf3a1c27ec0750066468a160c2df058206f4053802f2395081e04e871b0e3e212441c87030f66157a0dec6bb005e0584013822d019646ac0a48787037a0fac10384e9833e3a9c74f84498b863a52103d19d01760f540a4878700a611242538075013a1c7c41c8733040e014c2b28ea709cb0a9408b44498cd619cc2bf80bb07aa1c1c775839188923a7a0ded1ab0cd619cc2bf86bb005e0584013822d233a032c01480bb07aa05243c380530f760fc41d383ab072206f493a8075013a1c6c42487c907f60fe42818ddd0c0e3b5a1c8c66b0ce615fc7a48eef1d46159422441bda33a02ec0a4878700a60e442538075013a1c6c38f884910721f243d983f90fda136475381bd1de5129e78285651db10e4633586730afe467405d8053089a01d41c8444d9db23a54224c2a517a50b0605d83d5014605243c380530d66388c7608265094e47b48fb8ead250617042dc83eb0f763af404e871b0e3e1c84424883910461f243d987930fee1fb499784e509d20aec16084fd089a112488d44a782923b043c386730cd615fc755856524b64a0c1f58ddd02923b0475585650cd619cc2bf826501760f5402987bb07e23af446f8391813a1c6c38f884910721f243d984a685bf052401786d101760b7c759815d02c2008406c839102924a6c759928700a60f541f683ef1e523cb4793831f1e650b7e16f87110ef21aec3148149005e017c17d91691d6e0a0c95e47118d7618a405d83d90ef21c440a487bb23da017c31780bb005e014c17d916905064af475e8ec91d510b7e16f814907de1eec1ea80a7017600bc0298e2d1d6e01d412e91ab02c2027474e80cb0e3e20e4399811723f60a9477442df82920fbc1f682df0cd619d43b08eb91e8246ac74f846b24cd1d8671491ed02920fbc3dd83d5014e02ec01780530ec246ac0b08027019608142aa93190e0e1ed412e88231e023a5439a8e268ec338a48f6814907de1eec1ea80a30176099c35d8ead04ba1d8438383ab075a0ec42aa8eb51cba1894024809105024c22714c14907de1eec1f683d5017600bc7528eeb1bb63ae47a0826100ea) (q (ReplayFast.packedGroup 6 0x3b6474a82a5037b19cc3358efd0afe129c5e94149812e05247598eab1d1e0a94335867505de3adc23582a11d79052604b81490cd6026c8fb8675243a1de417783d508d606f47948ee51e4e3cb474d831f089e12a45d58a6903ea0dc41538f1a837b0bbc3bc82c507aa487461d9291037a03447758f391e820ff43ac41bd87aa12a49488eef1da6034415280bf0de9052677c8eff1db23a541528e950cd619d41778efd08d63c0422784a91755025e0de8097236a129433586730afe052436886bb09563ca47728f271e621d9c2b285c31896052c91489ca89570b1499186d10d9a0afc27a84f908b6146215fc2c50d7638bc15f8f48894b06f404b8149094a04ac78e44a58cd6025c33991f7037a05242bf809b0d7612947728f271e6215942e186331896052c91589ca894b0b1490e92b107aa028c7798ed7038602fc04e871d10961cf43b1821b045e46840a780cf024a3a320a4c02f0ce619ac35d8e3d1c8a392c72982c50b8615fc1758e48812f017404d802f012e38e475480c70291025e04b8778889b031c0554097837a026c1f78097054e0ff415f80bf1da50ff605f8ece857f0b1477d42a7817e3b2a10fc02f017e38ea0ffc6730cd63bf42bf84a7177906f60de91f71d8a3bfc78283e31db2015c04d81ff017e02720ffcf0507c63b6402b871f10721ecc77e831f094e0db20dec02f1c7e031c02e809b1d8a052605f80970155026e04d825d04b63b9204dd1a71df1025e90e83ef07aa028c8fb809d0e3621243e48097013605243c38eb31d723aa475e83890a060e341fe862f051906c62548f1e82930f5490e809d0e3a212c3b1873d0e3621243e483ef01460a34143862f045e05241628ecb11163cb20a4c21b0022070c0aa8eeb09523bba04dc6cd07de00bc1898149005e026c01782c5025613cc61d4149825638e204dc12b1c89025e39088230fee1c74425873d07aa3be477f8ead1e023b14254850309c610fc718407d81de019e411872c805f49ec0a4802f00a61aec10f80671d663c3494d8161146a009c014807d1e520ea41d383d507da0fac1d58e6d045a49f47988f2d00ea0684252809c80fb05240338eb3005e0584010802700fa080c772407d8292019c94d807d03263b2a03ec21f00ce3c340a4929b1d6600bc0b080d91d0628d4922870310921cc438d825500ee032c029809d02320f541f0843f09f23cb2033c21f029200bc02986bb00fa019c8f68099036206f404b809b0f760fac27c8631074a376c21f8319075646ac7578eb71d820dac22687ae837b1aec0a4802f00a619ac36686cf0cea06f479e8f0f1d6e3bf405c91ab02c201d401483a9074e0f541f583ab013a193c79d846b0e3618dc38b88491b961f2426c83fc837b1aec01780530cd619d40ff81bd02ba058451a802901b20ea41d383d507d60eac23582a7057e129404e80751d2a230478044a58e36113642487c9081318dc1fd42bf80a63c1427e8e8c854f058c0a487871e2a3a5c2528e811dea4bf4019807504324b3c591808b1ccd06f60a4802f00a63abc74791f71d8202e41f3809d0e361c7c391884910721fe43e487b3104a06f4318831906d610fc22784f91d7907fe0a4805323563abc8fb8ec101720f9c04e871b0e3e1c8c42488390ff21c0c3e487b3104a06f43188325225506f60a48ec107ce3abc05c86cd0d9e0fac3278ebd148e1c5a0d8c3ed057d019e03e821f029200bc02981b1012e026c3dd83eb09f218c46ed843f06320c948d58eb51d5e3adc755803504123c9403341b1843e3b340a481b11e1e3adc77480b923561c1a0d8c21f00fa3b340d886bb005e07fc0b08029037a0ea2150c44f176507fe76681b10292014c7608eaf1d5648fc1f380b90412492c37b800d03f506c60a4802f00a60fb497d863100520c940b08eb51d5e3adc75591f7006a02e410480670e06212438d83d9013901f61538f39054201f415381490f0e47b479e85c31df901f615385c1235601f40cf8e9c80fb087c15082a707d2170451a91ab00fa388c787407d85420fa410f82a70b8210241eb91b9045e01dc0178161019605740b18a352356014c04e871b0e3e212441c870f0e661d8422681b1261601f41248e60836301dc029809d0e3e20e43ab871b10921dd4387822f02921e1c104827b2352181c0d8860d03fe0e3400282a50102092472d444d80a63a5c2728edc8813102479e42a78542087c0a48787054e47b422691ab146a0b04274844d005e058406c919d0e6e014c255855f1dfd12ae8ce805300ee027438d88490e921c0c0a48787005e058406c815d02c6158c2e18ed708930bfc0dc42df88923a9a160cf111dea170c78b42a78542087c16f91ab1bb6087c15083e905be00bc0b080cb004e19ac8d58a350cea12ac38882a107d2087c16f91ab146a00bc0b08027019612ac39b80530fda027438f88390e662eec150821f07d20b7c8d587ed005e05840658a350e6e0a9c16091b9045e1d6a3f6c6750cd611ac339857f00ee3d1474f8f412486113c463475b841219ac339857f00a638a48d48565189e0b7476a42c19e22491c74b84a500ee0472153c2df235628d40178161004e032c255873700a61d6c16082a71e2201d40e19243242d12ae35d822d0fd90b7e33586730afe05247608eab0aca05242558eae8543087c15082bf043e0b7c2e091ab146a) (ReplayFast.packedGroup 6 0x496c71f41c180ee015c01786bb043e0f5c04e871f10721d5c17482010382070c1168e3e85d300bc35d85550c4a190c728855b1c910b0e0e681ec85830484233421b817e02d472f41ffa3de088204bd199012d054e1ef927e812f054c75c80971d663b3475786cd062a3aa417f81ff04363b0475786cd0d9e193c161421b9d663aac3c3821b071e39e210dc077043602f40ca8057013a1c8441187930e3621243ba82ff0d764bfc8fe822f058208a475642c184163afc0178e3900b61e1c10c823305d22fc472e81f501860bbc5f6421b87de1aec317862883ff025c0a98eb31d563b347578ea9017a3ae403b819500ae3af4419809d0e3621243a482ff1d7a3aa405e861082a7054c04b8f2900e63b2c0c881ff251a3c347658ee51e621b3418a86cf0d76193c31b91e1017a015c12a809d0e3a212c3b186bb1df2070c2e1821d25722a5a0ffc21b03fd0a8602d804100dd086e1f786cd005e391402d86cf0d76086c050862d0c52194c020840084371b4436682ea83ff3b2c79684a9240907e66f186071bb9054e3668097062a054c7888ecf05fe0ff40fc8ecf0da239c40c482c082a7496c0a941f98d76487a0a9c6cd012e0c540a98ecd033601cc36781ff054207e4327921d07220b140de871d10961d8c10d81c3094d086e061803d0da21b3c10d8221045e170c0488ed707920bfc8998bf10c763d2a1c8cf051d8a0bfc161c637197907e604b81530d9a0c540ff86d10d9e09440c482c303f2025c0a986cd062a07fc36881890586070c02b8ecd033601cc1c8884b0e3a0dc21c8c2c500e61d8c958821b046639d2161cec50df2398a160c16712cd0a8601786bb1ca638fc71d85c3058a47aa0ffc6bb05824b646294153a4b6025c0a981ff1dd63bfc0e180571e2200bc72586bb015218a431680a1014a1b3418a8ecf05fe02f41c886eb05de082c7a141ff8d76054c05486290c5a028405280970d9a1b3c18a82a1035a07fc16182c5094a00bc71e8e411c7638dc17f82a5169d0bbe01e8400858706b476682c283ff054c05280a101521aec3168629054206b40ff41f99d8607e473042a18d9a025c18a86cf05420bbc252c03d0ca610062d0806e82a7025c0a983fd9dfe0b1478886cd062a3b3c17f8bf487233bfc78886cf26350e2e390809c85df1b44367825103120bbc162838b072212a476981f91ce50e465f38ac105fe08cc72f438b9d8e399c78a816709522502177cef51cc63b14780816705fe12a44ac42a1805e38fc7208e3b09e60b141c5415382a63b6416280971dba1b4436683151d860bfc5f384a905de3bba0dec3d724ad054e04b81bd1d9a1b4436683150542054c177c3ef05d713d427c84870a31054e0618057033601cc17582c503860dc438e884b0e7a1d8c10d822f245a0bbc0b18153029e0344948437187ae027406080bf1d8d0bbe061923885d71b3436885151dea3b1478082ff0952140c64b42a18d9a025c18a86d10d9e0f3c0c482a107de13d427c851908b607fa150c6cf04a21b44366851505420b1417584a91282303c6198be7158201ec0da8e5e85431b3436885151dea398c7628f0107620bfc2818c70837b3b340cd8073005e38f471f8e4100ae03041eb809d0e42208c3c982c5033600bc36886cd1c760a8417f83ef09ea13e49098519054a116c71b4097812e06f43bd925b23690b0e05080a5005e1b443668e3f1d8a3b6474a803d07ae02fc161843f09de01bc15fc49b0a3107fe36886cf079e062417782c503fe0dc41528ec3057e39821b8ce91057e396a177cec51db2398c74a83b102ce0a9449442eb9ce63b4c15fc167076224ea150c6cd0da2145401784f31c9e38ec2818c3283ff1aec5b08b59071a2d4a0dec09701521de40de8f291e6207fc2e1925b1df107fe3358ee501521de47988f270aca00bc72286730afe1b4435d86331896052c4e58f190262061a0dec66b012e02a43bc86730afe06f47758f4524860e4436886cd035a3b3c28a8f410a0637da0dec09701521de433586730afe07fc150807925ce0afc0de82eb2562479a175c2a505d60b1474a41bd8d7606f41628400857f19ac339857f005e1b4436786bb1ca63bcc7538f3d25da0a945b08b5916be0e342ad8b531e962d441bb83c8854319ac339857f0da21b3c1e78189057e0a847308ec30762059c4c842a18d9e1b441e7837105de0a8215fcef31d4e39d497982a507620b145a941ff812e02a43bc81ad057e496c0ff8f0086e31b3c36883cf054a396c74e83b10aca3582150c6bb05422ee2177c5651cde0ec45cd42a1979e0e345cb414d889e34d204bd25b012d05269188080812f19cc33586bb012e05248da819b1e523b9477c8f310b8615fc79386330aca0534625414982923acc17787ba82930bbc90d4097854205248da866b012e00bc33a83711c8a3ca479885c30c6612a47968f19026e119c95943718cd60524339857f054246d404b82c506e23bac74f8f4524860a945af4371854205248da8097057e0dc433586750e210bae35d82a51d3a3a9c16f82ea86e30b1435d8371186e2d642e184a51de50dc6162837107fa1294253d2b11de512961528e9d1d4e0b7c2b2879087fb028c053866b0ce615fc36886cf0d762d845af85c3071a3bcc79e8b530ab60f3c1e48f4b007a44c21b8c02f0d7638f471b87531ca50a860a480971df2))))) (q (q (q (ReplayFast.packedGroup 6 0x175e42585d6802f212c00b46f390961e9a365c8590d951bb642b86ca8dd7213c36546e9909a1b2a359c8550d9519a642986ca8c6720dc3344611906a19a22f7c8310cd1175e40e85ee802f1bb400b45d58dd2005a2e9c0d100aa47921b8c19106e1174635b92c88b8b1b6c8b545c1809e44ca2dec6bb0ba5081602f82048ac71aec2ea412380ba048a2afc6bb0bad13f635d85d080df016c03741b1870e06c2279c041226913a60178e5289cb00bc72644ab805e392a253c02f1c9112960178e4688cb00bc7204441805e38fa200c02f1c790ff60178e3687d300bc71a43af805e38e21c8c02f1c890e3e0178e5087131d340dc437180e6033c0b2814e85df142471242e98a6600b216fc82f0ee1070603a819b058a07040a742a78dca443a151c6030791086e2a783608383088495a8740837b1b5418841b1812e4a2c92d81bd0f0e025c8f486bb1bc6025c17b81af036106f604b91e91d62025c0de91e905ee02a417886bb1dee170c7918629050230ec10c8b2a837b025c17b81af23d206c20a9c125053d02763ca87be81370cfc1e4409990921cea04bc0991e3a026478c8097013602640b9809d00b605148d587870d9a0c448cb821a813b025c1fe805b013246ac36886cf02a6028403781bd250a027409e41bd8da21b3c1e74153812e0ff402d809923561b44367815d02c203640c6813d018601bc04ec3750791026604d8097028a00bc15191ed0132027494d8e451e523b2c7868055032604c403b80bd1d06033409b8f2b037a06a4796815305d106f604b814525363b2c04d8f0d1e52064c02a91ed013206f40ae409d8d9a026c18a8097235600bc368866b0cea02747258f111d9e3a7c09880bd05fe04dc79f81c103523d042898465088a140464641c19e7e46ac74f8e87019a0154767926f02ba058c0dc874d10721ccc08c843f088a4acc7a0409d81360a8c8f680990d9a0c5404b809d026204dc1538055033e0bbc0d48153038239ec7688ed3019a111416f41c18cd646ac33a84650d9a1b44289819f038202f417f805500ee0bac0af816323a5070678981c11e290b7e16f811885df025c0b082eb804e080a16fc73510461c84175420380be080a153c077013647b404c8097235647e416f83df1d39027603b91ab005e39049268e371c7601540cf82ff054e38d406682ef0352393c1f0809d0e361c7c42488390e921ccc0df811909b20e22177c02f235638dc02a807702ba058c0dc874d0e9e20e441187330e42046404e843f07aa0f8427c8e4e854f00bc71f8e410d9e4a14719825104662b9a151c09b012e46ac0a2802f05de0a8c94d8e451e523b947658f0d032604c403b80bd04aa3a0c06681371e560a9c0ae81a91e5a0f6c174c44503910a9e7958ecb1dca09540c982ef037b058c05e8077037a14248eb871a8547025c8d582ef013600bc1538e4b1dd63c449378ecf1d3e04c415280bd05fe3a1c15181370e623cfc42487490a1206fa153c09701361b3418a8389028a1e1c1c782a7026204dc1c691ab05de3b3403b82df033e0bac38d871f109220e43e4873306e206a41c8816305d203347408e891d1613fc1fc80bd1cf50e460cf91ab05de057c93580cb054a046477684451ddd0dc68d582ef02ba05840b180cb05d10bae03b837085d3067c38d871f109220e43a48733022e0a9476e8ec30de6112216fd1ab1d223a5c0ca80bd05fe027438d88490e9206fc0dc8ea10a02058c75182a983520572153c389028a1e1c1c780771d9a46ac177802f1c7a39049268e37054a067c04e871f10721ccc93982a3819a045a04dd1990135070628084451b7105ce0178e428137025c0e08f29005e391436886bb01364b9c116802702be06340988f18813701dc76581452536064c77291ab05de1e1c04d8ef90b7a171415383d7013a1c6c38f884910721d243e487331e320f5c0c9802f1c8a38ac3598131026e3a0c79580cd0a12045c08c83f903760a8c1548441075e05cc88d421b85d60e220e0c0972356070417483e9018e05143c386d10d76086c973822d004e057c0c6929f02620a3431783911e39086e04b82e907d21b3410d831305bd0ff601f83fc85bf070406381450f0e46ac36886cd0d9e0104146864922660f2416f8f1c87fb1b4495142df87120b7c1c683fd1735086e36681c1026e1b4428c8131018e46ac33586750566119c27783f1050e092c6ec818f028a1e1c8d586d1043606340af80cb08023bac7678e9f1d0e39c4152817112691006177807705be0f5c04e871f10721ccc08b83fd854a3b642e18ef285d3025c8d581c1028a1e1c36886cf0d760ba4973822d079e009c0af818d253e04c41c48f1d05d70e3474c82eb17350e4603b839085d70a9477142e9812e46ac0e080c701360ba403a81450f0e1b341758313051a4ab43178f1d0723086c1c482ef071e0e3474c819f26010bae0e08041018e05143c391ab0da21b3c33a8131026e0acc21b828d050e0e24956862f079e06340af81e700520d941758eeb1d3e3a1c79f8e711e6a0a9421183b7171d0bae177838f071a0baa177c05500ae3a4a175c21b0da20634924930085d346ac77f8ed91d8a49b474a807700ae0a941eb80bf013a1c7c41c87330eae045c02b86bb019600440b0820101523c0a0e0c1450f0e46ac0178e3d1c9638ec71b8261032a0a940e08e530b86) (q (ReplayFast.packedGroup 6 0xb220eec1db03ba19fa762c07504a64a72761c327081e0d942ce835e9d8315941b74ebd81a2072275dc07707c20bf275cc2610346489275bc3ad076e3f6a75ac0c5048e0242759c2451d63073c1124eaf8bc63a0a756c51f222d3aae2c78ea98a8e3a9e88a869e9d4b0ec41d68fb09d471a04750d10305aa4a9274fc2d504e6449a74ec63d0dfa210a534ca6906d5157e2af85f507411ca6077872900c93a6e23c871f0e193a6601883b100fd0e4e254839290a70f5c429476b8e461daa74bc19901a2053a74ac0651cd60fea749c685224d1fb601d87ec9d2317d42de4e8f819a03447d141c980aa0722746c04f00593a2e05186289d130f9c2ab836c9d0f069406f81229d0b03140484e8189a6022c0c646c18ce21b048be4e7b893a456a73cc4c90a311b0673c86950d0e19c473a81070d823a0416782d305a22554492895712120a4420281e711de25742c38e7a9d03253c16b8bf48d8724f416b8be28d831b0416c82d3159e1a5473c82b7020e1b7c36082d30d86309c0f3831701d61b1c1408e85142230b42c38e811d053a1636486c71cfe315450d8c490fb616443998e838a3a150a740c6c9101a1d146188e7f880a11bc21346c38d820b4c15b86df06260bdc0d78e7f18851b0636f8671056e041c73a8e7901d61a543438313062e0bdc0d78e7f129e0b444d586c1132a24c448a84050522079c14088f9136e26f42c58e7a8d83267c16886c90d861b04202846f124224d421381e705221f544e4851d0bdd39fe24e85109cf71b1c36186c10a3a46ea73cc6930ce239e41698e75139d39e63498c4e9cef0adc1894e75856e4a5a739c6df0db139c626486d89cdf132421a4e6d81b20562733c67122f9398e2f886d89cc31b6c36c43678bf2194a1aec35d003e0d9a72fc04907823976192835e9cb71d143764e538dba1b62728c4b50a15393e3eb88070a821994212423f8d8a1b240388075047d39362d385529c970d5c21d4e4986a2391e20784389c8b0d4421e4e438dc21462720c6b30e76172a71fc6790aa6013c193835e9c7b103c21b4e3b8dc21b6239ec73d0dd938e61a891609c6f1d1442286a09c6b1f642134e338dc61b62718c7fd0ffe1f5c41f84270cba1a82717c52b0a5200b2711c4c11c4538b639886e89c5711d4212833107a52ef625b8bbc9c534aac181423f84e608fa713c135030d3896952869c9c4701cc0388ddb85ae06d40bd4dd98ba2312e3f78c37907e1a825e7c6e50db12ef620384b09777015c3db9221236e489400681fa87c701dc1f182fc8c23159c39b861097730e941d4832522792eae92087b096c30db47738062829314b427e40b381660ecc01c814896bf13340c64b59806a0db4534cee700c9291e01e808e946b069406f815887a3180c1e845178936144628b86d50a21272e072815892c7031c2e0493b8246116c0a148c783da0a5414f48c1816a00e41db8080902717cc409488b835e13da174c53505d1216e26886d890b301d412e91da83ff01d412e82c503fd0c3618686d890af0a2c42ac6e30625214e1ee8fe290a30f6c17e484f80ba06ac055484d80620edc032884ba59a01fa424c5f50ac5210629385529073190c145483784be489241ac5fb0db120ce0a791b10e7d20c612685630cf60a7a417c1af2291209e23f840f0f09209628483f890470c6c1b5481f81ae048a40ec1bb00fe49043a5481b86520d8a40bc1fb002a0db240ac3ef0c55204e2938562902314b42bd480b8be2158a404c3b700fd200e28481ba900304648e482008ff7028417947f9a4aa1ba23fbc2fd23a91fb621180f08fd3046497881508fcf4a7438b86168fcb156c3f0c31b06d91dde129877704391f762f186ea8fa717d436c47c7a2a215123e2c72701dd1f0e3b4821c8f7f1b2c3ad830286530ca4193867e849f011c12783c701211eee0ce82fc85df014c177414980e20522306c0570c191bde02c86f688d3040c23441c184ba07023d9c0bb07f11ebe1ed888a8f5b095c97f47a7819e4b7a3d1c071259d1e860c9920a8f2b0f64983479384b648da031c05300c50196029806480d3014c03445cb8d6a172a2e4c6b50b91171e35a85c6895b1adc25645458d0615120a7c073029d02060388080843b01d410e415180e605420aac07302a90db602c836c872b01dc1ca436b80b20daa1b7c05906dd080602b820083f7015c0fd411980aa046208dc0550235045e02a8116872701dc1c9407f80e201fa215c685085510a63428428884f1a14213422180ea08821cbc077072d1a7e340869e85931ae416444b18d6e12c2257c6b7095d1e4635b9108859b1ae416642cb8d720b2a351c6810d45109634284248f1f43fc4b1478385aa43c22a3c6830a8d150634185408a871a0c2a1477b90821f823b9c8410f051dc642088088dd72144375476d90a21f0a3b3c8510ed91d0e42887428ec720e440a476190721f92395c8390e550bf642482fc8bab21242ea475f9092207a3adc7a30f411d663d1878e8eaf1e8c3b947538f461d7a3a3c7a30e8d1d3e40188008e8b200c3ee474190061f1a39ec8030e891cee417881a8e6f20bc4094735905e1f12399c82f101517be42d85ee8e63216c40b472d90b62042391c795104d1c863ca87fa8e3f1e543f4471d8f2a1f4a38dc7950f591c5e3fc88248e23208c3fb470790461f9a37cc8230e9d) (ReplayFast.packedGroup 6 0x1a2c93b529f8bc64a7a715c4751c561a8a966c34d23414b2e20a802ca5934b5c35052c38b262a6295ec33123414ae6346869e9c57134c41e87d71c554ade34b84609c831ad429086890dde4a8a332c4290caf1d1440646558cca195432b85cb0e7612c2332c6e91c821fac332511da23a2ef295ac41700594ace33c866d08c14ac61a68f24a55711c477d52a3907a1a7a94fc58f25371bac41e86a2a0a3414428190aa99ab11cc66a49c7882e19fa4e0c0c1260123ee4e388fb13823ce4499529388ea10aa37bc6f702814a462ee8eaca51f181c6ce528d8f3245ea945c34f07a54a1e0da92859c52440a941c5a7069a0dfa915c2812455390635a8e40a4ff178c3654ff5907a1a727f6cfed0a063fd20bcc1b502f149f623a846f19e149ee2ed85dd138949de2398efa927706b449d4859833621620ffc19b03fd0bbe05d82eea4eb02ec91e48bf8b0a22fa40ec0b110390b1e05d82c69e73163479c4eb980ae3ae2939c0b7037516e605d85b8a31b0b4c8c64155833a0552760c3e71d81202605a8808a4e31b84329526f8bf6194a426c0b510991ebe05f87ae8f5b02f43d647a380621e8a781c4c91e0548e60279238a45306a4914526d8352056a8f3c03723cd468626991a0a4d71b8c8c04f3185723cc27a4c5db1e913abe2c18eae9cff12f473f513b8dba44ea0aec15f00521aec0ae80a90752069c04b52678d76029401280a707520bdc04b40e78352039a78ec6dd1e391fc601e87f0a4cb159400246658cca12c2625c68b189643d2930c47f086949762458462a4b7161c2f58e82873f0e7c000800f14d149662f185408abf157c2de51c5819a00cc3d091c500c91bde40f81428c4f0fb42e78626800b001437b525787de06bc27a420183860802361c6c3059e0b4c4aa50cf93560b4c6184983896e260a851d0cf21b6170c8515253a4a6495c2f285e31aa9495e9298e090bd2358a929c5db0bbe17746ab524d962a179c6cf4983898a130c4c1524b899210da924cd170c0e3472923d2470b12165451c5247947e162c68a5245818e0a32921cd0d0b2a28da415c5e30a8e20ac31e523f80b6030c8a4523d8a120ffa523c0c3148d48e6122854f246f073c0f6518d89764632919c67f065248c6298802ca45b12f423a8ecaa4571b8c32740e781ce0582914c3eb09e9489e36d82b70d55487e2fa8533073a13f290ec4cd0dc246ea90dc1ab05e9485e024808c9fd317a42a048bf8d1214747f4869e916f22fc45b8473116922fe23a8471117d48562f49116a427134c0c6520f899e10ea762c4b7080e109240ec03710391a9e35385b48ed34b0c3b48ec4a41b0c2417a520b90421862902c09f051548063af86188f3f1d3c3cf51ffa40604628fdc05d027d47e60d091f7889e04628f7c27305aa0c1a8f6c41b06bd479e0b891e6a3d7092404651e7816201fa40ec1711039479634b857aa3c3210c35151db843243da8ebc4d91199475634586a0a3a7113c1048872a397070c30651c784b648ca8ddc5fd0db146e60c981be8957027c14641b1836212aa777c4b71ddd071e09a9060838b071c0e285eea36f1ed49109155244a002c08c41c1838607028dac51f0bba150a8d8c6790cda119a44fc86b036a227a2bec2611e6d15e62be866d0af146be2678e3ca35b064c7d051a7832640828d1c05d00b603ac09c4e4b881e133c72551a18c06022c1e946f189a21bc275ec1991d792d8625e850a800b00540028b60a33b17e42a95197806a019419d86f30e0945668ac849f114d46061408316a2d72eac03f5161880a10928adc3f710e1456602e805b056e050289bc277060d2d6618d8b58a26b231444781f510e544ce05380a509e94366864856521b144c61228286a25714942bd42c78e121ed416346f78dee07ea884c1990336460287fc9a508e626da87cc01f004a00ac87e84388f7b1ea43de50f1814618b2852c3c120ef0c941d041d783ae080a0aac4a902a9194620a832d865a19fa100c25b0401193632686d30ca1403e0bf8e6ca01b066406881650fd11fc6061806e8e771cec3f84fe9907a201c2a04fe388220d827edc51f0a813d2e26685149e4b14947924e5d8aa6013c72e4f498c0e3d1629085c69e87180c04582509e830d0c1aa802c9e7f17ac16a826f04853cf602480949e7741d484485c3212120ae3b8882a9e7307d48474f358d263cce36f86aa9e631b7c24b86ac9e5b097c0e44f29a01e41ec15290a69e4f132c37287d29e4b16742a94f2389123b3a78fc67d053d3c762428ece8c6718cc78dc74508493c5e2618efa9e2b1d143194f138bf21b62788c38d21e93c3e26983ce9e1b18743254f059fda3fa40b38fac9c6338c42854f03891e10d2780c68d222d3bfe34b84669dfb132423e8e3c8e8f1a04763417d8d961d1c0be4efb986e19a277bc6811ded3be628f85429def4a9477ac5950d3d3bce1c684ac9ddf101c2134eed84320e34852900d054a41da775c38d0b9515ae2b5867e905b20b43594e2d8d661ccc2a045c9843238b42e44ec78d720b447634ee98daa49da772c6b91d8d3b5e3468ed69dbb1e243c04ed98dca146276bc2ad0d423b560ec88469da713cc18b4ed18e8a211488147f982961fe41654ecf8d2a1ab2766c6fd0d6538d671a86689cb7396c2124ecb8d021a7441e8ec9900e1bac33085429d8f178410c86e924aa))) (q (ReplayFast.packedGroup 6 0x33b2672ccd708e233929d3c407096e4e9aa13c6970aed5096743813aa8471a345ed54219d0e061a3c2c4cd06961e14208941f0da60f248a78510a83f133428c530d87da4c32a0ec5930b1e28f2a0dd38b0d39506625b84c31a89505e35a8da0a82b126c7215413880e12dc0a284af09ae14429d3d3a70dd150466f184b71b41503e6ee91918d261b7424c9190a81b1b7424c85189a93028c27c4d319a9212dc25c8d309a9336042618d489aeb101c2058d74a817134421b473b8e76442aa04c4751b2d501e16a8b3aa80b178459d540388e635ba93bc68124ed50063719169062d4ffe2369102a7fb12e46a753fb8d2e19fc918c52f24614fe62388db8a7ef164c54153f5868a10ea9f9c04f06c24fc601581eca4671a5c91951e1a3c2150a586c47308ea2c329f7c5dd27b93c062ee851f0b263c029f6c59314e928862c98a209bb311cc6ec53eb88fe38f23e2c59313d517562ea87c4a7d317ec1e953e7a55e0fe28f0c73323c14f9628f8f00a7b74f6c351476984a61da29f1c5850b2629ea9f0c59327b94f7e2f585dd16294f7634e93db907a3be64038ef8a7b301e479f53d785aa2aa29eac80f0ea643ba271c38b0e22138a991d3231b194f4e084808724254f463b88eaea73b4e746ff53cf897a12d46c153c989a64f222e2c695091217129e6c27727991abe24486aea79b164431e5363a6c6176c2f085dd166d4f2e25e8b0ea79317ec73053c78d6a45447ed479d8f3a0c026efc6b70d6a377a5a1c27716854f16290868f0c0e4f0e0fa8566824f049c0c353c186964dea9dfc3eb09e14ef61f6832d0751223639d85c68563015c158888ca5ef0ca41b047418e824bda96fc68325bd4eee19a8ec50caf195c2a3532f866a4cba3cec6fd0f3937663458dd8a77309bc87749f18b2a27c29dbc27715a14ed61c393b3882a0cba9d8c2b3252d4ebe1f583a4a75b09c431e53aba37a1ec29d4c27310594e9e3f584aea74b31ac16a8af698cf0fdc63353a3a726327a9d0c2730c794e7e2618d50a73b181c6fb539b839a15ea9ccc3eb07454e5e29292e4a55705140c34e4d8bf239326bcc68b255535066a08d78a72b4e542f685df16294e5669685e115f11e462038790a727101c8855391803a00ac1af4d799af24e3e25f84b51a4d35e669484b91af14dce35a9372a71b4e342ef85e115fd4e366a785ed165d493692685db0bc22c5a949c271047949f61f7857e99b309bc1804cd599b249f466a8ce0a1db12f49495071a0e2140c8764cd999b2340c2388ce6a7171a343448bd2a7131a0477d5387818a0a2a9c2c0a309e141a627f850920d1419e833850321bd2dd60c680c302752dce5bb8b751e922dca9c1c68d0d162db26f0c6b70d6a378264ec6b70d6a32729c0c4bf096a2e429bfc0f1237e06ea9b6c357064a0e8a15cc2b90d61482690485df0bc22c2a904cb470bda359a8bcd36d0bc2176c5a54d65828a45e26b1cd630bbe17842ed8b06965301549044b27964e377c2f08b28964f176c2f38b26968b2d142ef85e116112d165a285ed1ac94df62f085db15654dee2688101092a10f29bcc5db0bc22cc2958c5ff25614dde5da84b917254dd60a284b0a6e71adc6f15143893e450a993c6b7264d4dc63758799060d4dbe93c837ea6db38742f38b46a6cf12f425a8d7c9ac74d9c6b185ed16854dae26084bf13154da619283a6a6cf17942f38b04a6c74d8c2f385e316694d963468bd6a6c738242f58b42a6c312fc25a8d44a6bf130425a89b082f313040bc535d881612b29adc4bf096a350a9acd359096a12fc6a553599aa612e46e94dcf9a9a12e46e7535792b212d44ad4e258d0238929aad1630d414d4e1988ea6a6a3164c4815115a22a1a729a7c5f90a4a16642a9534d8d2e19fa9a5c5dd0bc2245a9a4c495086d4d1e1f6864ca6874d0c25f84c1130d4d169a28c71098e256a9a2c4bf0982254a47cc4c711f14d0e6a684c7136d4d069a08d53098e26fa9a0c4bf0982264299fc26f224d4c162fc9304a67b360c25c8d32a677177c2ee8d2a961f2c3c25a8b108cab178432a522b8bfa48aa99cd339096a12ec4ca53399af213044c953378c0a099c3274ea78bba3a9c7ed53358bd61baa997cfdb1e373c6c4064dad880a36b288dc4c5265d14ee29d911aa66712dc25e8dd0a66317a419a8e5aa65f12dc25e89aca65712dc2618d4aa6531a2477d5327880e396a992c3351c9d350625b84c3097a3502991c4b7097a374a990c6db0b561ac298fc47517814c761f68648a63716ac98bc49f0d614c56143864ca62712f4498472d8e5a20ea944c51d0d124a2272dc6851cb54c462d08648a6171a3c3418585255137be3448deea613011c04a432d86560cb2983c1f51f994c1636d85a50c914c0e2cc92ffa33215e297ec47108ea36c23a0c5dd0e814bee1338652a5ef4bdc2f585e916094bde59a85ed1aa91d062f085df16011bb603d86ed0e820ef297ad2f525ee25fc25f8994a5ef13042638d28a5eb130c25e84c513094bce63684c712a94bc60da87bea5df177c2ee8c72a5db177c2ee8986a5d716842bc52e7836a4b226f7c5850d3d22fe2f488be9b7b37bc2378dbca5cb1a5c2ba52e386f6010c1c149a388e2268a720c4071c814b7e35a851f0bba1bea96dc0a307514b6634b857ea5af052c4b9516fa2de12c2969c2dd25094b3e3c682cca4ef) (q (ReplayFast.packedGroup 6 0x5840c44efb81fe063275eca0d0986283a66cc09f050d129626684d12872129466c8d22894b17e425286d50b02194a6bac5990ca5336666c86811aea4dcc26984b318d6482460482cf253535d62528cd9099a134c26886d50bf2149c6a481cf1cba1604a1c8d2318d635d43514ea1809e154a6a4c5f90b323c32252ccd901f2473c252929701fe0a5ca1944a599b2473c26884d31a9212cc36a80f90bf20a740c2816122be4d3c6d686490b02473c0b084f301be04ec23684a49c830b546fdc2cf159d36b687882869b03028c14348098072202266cc6e301f233626a4ceb30bf2149c0e785bd0c86397266cd3b101fe0acc14b8185239a0c4a32ac32500591296691868109491526066811881f303e40f380470dc617e42a486d90ca319dc9d845498dc6134c04880a1018a0bdc18a44e583ea2902252d20926e64e2c6048e4105a23bea1fec5c304390fa6318809684530cac1d040f9845203e4268810d0876104420988a72249087e16a8cd881f308a43f885f90c5e03e471d821f053a05ca10fc4a507d200ec26684fb02c6087c0c391ab094e0ff41ec80cd04770ffc07791bd0f95060e0508d4881f3079c11d84e50106134c0238183045217e4453945101f2154c336867307924ef498a40f98306229c89284e50476079c114934f0bf216042a48047114e51449b993232872195404184d307920e1c1d483ed050e03e432786cd0ff6441c33f86870ca11feea2c8b4c8ca350e43288145264636b47204667889e3af22afcc5705ba2f72272c0470476079c114934f00f2024406290f10c9a1604a1c84e518d50b36340929a8477060c0f382290bf21aec2938553008e073c3fd839b03c6448c32082250abd03e607c943926464aac03c823b107a1a8c691423b8f2e08ec6138bbd187508ee3cb87890ece0b3c166866709622cac11d8a768ff7024405183a089cb513c69182d52716515435c92090d46389441e938f0ece2ccc6fd82190481060ea1c85f903ce00a411485290aa64d3c0c187fb09a6020c14383c906564dcc991865505e2139232acae71972322c65f8bf5196a0b442f08685265113961c384d30b021fc46c08655094213947508d229ddb178454c4ea189424c8c3289437028a0a6433f86871d4251246d6c2d51b593a8683790df05fe42c232ad32309a616043289373028a05840d2846b1c821a1c16a8dad1bce387ca2c86549b5b4dcc340869f1df620f42f087971bc62ef46d04d81a45219423fdc01f0052024405080c521e2058432786d50ca303fc0c341838bf208a40c181c189a60e741e441838d7600ac0f3801f0bf208a429485530b0200a49a787f102c6024405080a3018a1fec112820502c213d42de88130c821b640c181c10246128409d41c18d7616dc0e086510d0e31ac6ba86a11a4535d6421875d1a2e2bdc52093b9171907066a08299215607045998ca91ba638046a98bc70d6e1a042f68ea083833fb4281904f2046415c82080cf038124ee6ba8dad1b010c9e5be8b8308ea2e2a115c5ed14a908a62fc822b0b3208a437081e725a908a60249457045e08a4a1d88a7009208aca2b822f064e0d7c0f180830b32449407c931509a61884a2043279cbe08a4a2b822f045616642fc80490fe200940148347064e48bc05080c50ff6194c04b86d5127633540b08187053a50dc635493b8d2e119c919846105320a6c49d4229a8ae08bc11585250b3217e4024846d28ce13441ab8349086610b4917809f0142028c06287fb0c9a194c30e86cd04524db40c39469005a514406f867f0d0e15cc9ac8bdd18ae387c6b68eed1bcd4d6634086a1107a4dcc117920926b21baca35c2d105aa2fd2a1dc357069248bc04f81e328755196892945128c951a60138160a8cf08ac25086970a4a16640f182030af508ae2fc9457045e153c11586e125ab4b54329546581f20a7a115d457045e153c2a581e328ca397c1158813287208bc67193a51a3a345c5208d051a4612f435a85e10d121634712546586ae0d2491780a3018a193487883a1039d518e16e8c52a8c300cc032545f8bda090aa2ecd170b1a2902a2dc19303915156340822f2412314c5b28c430d6a4e3c75053cf940e286c16e8a2c845717e4a2a822a847709bc11d5323a79e4c8aa2cce1f0432315a0e7c5f90a4e158c0e79454a8af079c57b4e41959e2d345a38b1916562d0455a82910d023902a2ac2250ac5514e07c802ca8a30a5414b802ca89f2b3c5998b4d15ce482435c82cf271e5136340938b1df5512ea25813902420582a25c11f027151265998b2b09b22c8aa23cf89089e3d8aa22c50320c9510e2849056a88300b40558157030d50fe2ef8c70a71f12f49c751d785ba0b3c94248d191a6475c46850ad9f2e42b4104908ea87b055c0c2543b89a243f401680fb086d38ee2668e3aa873348c67184751a0950de85d90a905fe417a1cfc059073d1a6634c867e9e1f022c7874c29884a3b142028c28a86b133472940db81b6037433f542f89a206327c3d42f20f608347c343d189a60f42a19c161030950c636a8186a193038423350aba17a43248469033214242ac02c83d9018207fe0e181fea85f082c1078f769e2f1a042388f16a85b179477b542b899a2f3a99ed32b267950a6370941ea28f0064012805b06ca0df21ccd14717720e648a74ceda6a610f266eccdd08e2) (ReplayFast.packedGroup 6 0x11d4641551b88ea2cb2782c475155105b60b68f04aa3332d462782dd17a5545e5e68cb105ba3122a8acae72a272ad416e8aceaa23440c5e645698a3a15a2a87cc8b195211d465f550d969a2ccc23a8b18837302dc0dc550b89a60f22a84c193088e046a91ec3d92479528e1d694a2aa0f02ec1ff8e6b00c9541695783fa8aef18742bb550383920f34a1ac01306d542b6820908d2016421c7bb83db28e53e1e7c390aca29b2ea461382dd191540a66188bb305ba3252246c6db091a1ac415a86db0d7617c4324861d091a1aa48ca86950c3e45fc8a6943509f206a46358d17171a30244be8d0105ba052c8149038a29b1b6c246914d0d51398663582d7059e24e2246c5f10d76398424651a585aa0b5c485414f81a21c4c38787152406026437c85d3234a053a730c50d1cc15406021806ea9ff1274246c48d09dd0efe1df94bc9fc30e3403d8fe0a69b103c9a654fd899a5052a7dc681224d3c5e3458f16a9f310142388426a2db440c8b690f69ce31b8473854f7891e390aa7ac35121c953ce264848f1c8953c6247924aa35f120408391ae911b0e342ef888d095953be2fd9310a6e30adc35750358c06448a74fc5e71d3d40a681a855b205142be26082d30d7206d49b85081a102156c85754ed9ee6170c7c054eb82ce06eaa74c059016a488aa73d22106d953962ff8552a9c71ad42ef84c70dd524f6a718943097a24f2a71c4c1098a307aa70cc810982255288ad1151fb54ff626084bd132d4d5e4da84c11ba5325e9ab84c10976325a6e8d36127fa37429afd35f137612ec6e854df8d6a176c9c4482d8d02162441654dd85b2130437554db8dae1922a6cc3351fb53aae2f18eaa9dcf3b9ca47516b816a523c1d8916aa9af147471654d5817651629e3c5dd278d38a63468e28a9a71fc409d5489807652229e1c68f2785534616e94cf8d720b3c89354cd86560ea286fc2d121bd532e7278ff4a993075c2bf54c78d723892a62c1e70511530e2678357086951ee0fa947a9ecf014c02a80591ecd4dfe0cc81911ebd4ca602980b904a60e2a3dec0cd03264dfa19dc31d072a1ef419d5265807a4ca21f4c3e9064a025a930c40b1de542563468ef49fdb0fbc3144a8b8a5a3fb20b6d09502da2a2a875c6430c4d439e268843aa1cb103c93050978c3a052284ac1711515424e1f392649f83065405f87249c2f1a3c0fa94709c0b133c21e4a938d0a13143754a9195224254872856521d52a4654890930aae425a548c55b0ab2439a408c629102218aa545cfc502ca3f020b6c16d2045160e5428e0515162a6c2c18a92950b385c5488a890b122a12548c5850b1e2a4270bc58d0b2616547014e059c2e38342c58e049c2f161c2c88e16a9830a7418b420f841e01a2a5fc0d102310546068815083bb077411254bd87d641daa5dc19328f107560ea856f040952e634d85b48d4f153c3534fff832a3ffa1d7c15d075d52de37c81bea96b00c403254b38bce178c57654b18d1a1a2c5bf54af81c6048aa56c29105953efe03a80731f7d52ae84382a5216d1c6e38d8718a0d317dca1a4803817e200a833d06920cd52a60ea82029b1f37a46c784751c092eee5dd836d001e005430654a7894618aaa42c5f329090abe02a8057055d15a62c285689ca3136472854a58dfe4752a51c3d707f5121636e84848d5f1a5435754a1a8a200b407a829ea62f0adc36d93168a5f14bc2bd549f8b1e178c3418ecb0cb6196437d549d820e125421c549b87d60e82a4cc0ff16e939ce35d85f51ce515de2968576a92f105c233478d85a61baa18ac6e3062919560278654895f1e3425754958aca15648654a4f8bca293a204c0c1081115260d084450a91524e1f28822a9230f642238822a91f0f7c18f836aa91b14040cb9272a917037c93654898636108c19c54878b9e18a282ad05520a6113c80154858a4e16f2206c0cd081a1152a41d0c10aca42daa40c5cf074551fe0a585d0a69313440809348a8fb034c0668426a8f70a441555479816e06e4a3bd25f00c951d61a88e4ca2a345447f45355897a11d49aa5473889e29a2a38c29105ba0aaaa37c5fd0dc60a04325546d8bf251a61a88f24a8cf0e942fd8bb8a81b0774116417985ae05e273bc6df1ced0b1e1ec82c6890b1a542424fed8be23fb21e8c08b07a14ce6265940c9e971b947a552f9a2364ce291fc5cf25f13f6e2ee8fdaa36f06bc91f46f580aa1bd2884c191221139e63728e789063091441843cd80aa46da1e5c3cd0dae0f2aa32c1930a91516601a806494d30b1c8aa87a10026000c53454578082462299ac68326695156a288e74a89f122c1c14ec98d063b22a24c4b90cd1121624286a8a883201c2a3543b84ee449aa1bc04d06bd50ce248924a9c5338a434f450b836a130428553bd8c5a19229c7c0a90c5144662de91190afd4db616e8300a6b319bc33880e8a653030c04853278a520d242a94f0d81423c3298ac4b7264d15ce2b9867e81f3079c07c52d58bbe4a6e25f9276a5030e9c04b455f8abe32fa919c1eb28c9441ea29818ca1bf086411e4c5d98b611c462e50b180de04ea855d28108c9427e35b86b9187541be1a484110875413e8278c330972304260bc5ed0bc2305a827c4b5097e303a7f6c61d0b793bee2f685e118ed271e34b89c68467427c85482331fad1296878864c81f3129407c8efa9e1b)))) (q (q (ReplayFast.packedGroup 6 0x552433f85cd03fd552622f84f8aa8354fc39c80df1f4601cc2b9819b05d63e9c02b80291d1a1c9404e954723e2032c0138fb92a923ed42548155058a3ea411685b72a8155267d183a900ae16dc2e781ff83fe3ea2aa3c73901be3e8c0cd82eb1f4e015c03985731d1a0e2aa9fc7392a7d55162db822d1f5154fea9f8fbcaa8715947d9553faa7e3ecc7d682eb1f4e159402b80df1f4601cc2b9819b244a4944910812b19ce3d32a9fc3e71f6515ce01382032a7d15c62b88572aa830e5c18f8fb2aa7f3e9ca9ec2612a773ebc35382f6aa7307347d34e7d832e39f2a9bc7951f6554d61ee8265244954ce02b8fa900ea1c0c17e952f9f5e06547d243798a06065c7d983d92a5e155c1bc552f8a06065c7d9831b07b20db491087cd0f5e18d41bccfbb06f254bc7db47178d4e0fac22695331f7a3ecc7d88f4d2a6a155438b553587b21ce45ac553387d63ecc7d886a7089a0dfc32186a707d611347a683d90e7220542aa8b58aa5b1a9c90647b7816e01920e5c1cb040f065c7d241cb87ce097c03a81cb040e1c5e2b29200840f01d412f83e700b21ce410341cb80b21ce439287b905fa1c0c2aa81cb0f29186e14583d907d647dc7da93190f6e1c5c1228fa904be170c30d43fd84be0ff28fbc55523ee48068ca8fa6a3ef15542b288151f793a3e1e6836a905b1a9c12c844d1f551f962798faa8d4f1a9c7d94739817e3e92353d1991f4e015c0c780a907b21ce47d081ab034a06b47d78fa31f723e941308073017e489491087e51e9a39f4317882d0d4e110c7db91f71f7a3a3c002836d041a0c6c7dd83731f6147de3f28f4d23323e9c02b87391f423e9405f83d9034a3e8c039818f03563ebc130922524a248842b28ce780ca001c1b646a7a3323e9c39c8fa103563ebc130818f034a3e8c0398fa5017e06b47dc80570fca3d3473e862f07b248949108ce70d4e15948fb8fbc8d4f00141b6820d06363eb47dd86a71f6147de39c8fa11f4a02fc0d28fa300e6063c8cc8fa700ae06ac7d78261035a3ee473e862f01523a3e2aa862a905b46647d387391f4206ac7d78261031e06947d180731f4a02fc0d68fb900ae39f431783d9244a4884054882c8fcb1ce47d087e5025a339e39c8fa11f4a06b47dc85031f6e1444221812119cd1f961ec87391f4206947d18073031e46647d380571f4a02fc0d58faf04c2489491081ad1f7202a473e862f0fca3edc221882d86de3b042aa92008e730f648cc8fa7031e3e9405f8739089e3ee40d781a91f5e3e8c7478261054a54b23f2c37906ea3eec3f28fb08e733e941ec80bf14d23d343b18fa5088e0f648cc8fa700ae063c72b80bf0a1247dc39c92030f721c7438f874d06d60dbc76083f9247a11dc23c8803037e003c2f284c305ae489412a882ca3ef46647d3950923ee0a947d751f7831e06ac0d381af1f423a3c8fb8fb8aa631ce43dc836eaa5f110ca4984e70e221ed2a96c0730de954ae122828a8e6b1cd47a655298356048aa93c1931f4920061f58fb8801b002c0068800aa4b172c7d354cd8c6e2702a45c30922fd1dae21f844f0ed548a603680c89cfb0f6c73e444d80b61132905cb5f2915472e0ca825705f93cde03a825d24493a361ec8fb28f630ca47464613817e01641eb80770c263eac0ea91cb0f9a48940ca8197032606447d78fb91f423e8c3d8923d10411ec631b8fbd146a2d7c92b4613817e0f5c4b18ea50c26064c0c88fa11f4604b47db88250f9a4884a47843f1d0d184e79b8fb912c63a947d880bf063e01641eb80770c260db43d892211e8e1f349128395294616dc317860b1fda3ef2309c9631d4a031c3b180bf063e01641eb80770a1220943e587c90f9e3d1c17e86f9072a06fc30982f925d23ef279bc9631d4a02fc1eb850307f21f349108f36a40318ac7de51cba396064ca908fa0a397075402c807707ae02fc17e87c9063e48841b685550e6a02fc1eb8fb7104a48f4752862f0c6e0ddca808fbd2127028c31541d584a6095412c8fa91f4e07547de4f37a91e113c2218fa1104304b47db47c186123eb23b5c1231f410c8e060863b07fd08c62e58fa701821d7c3e4882124420f9c1ff932d07ce1e5498c836f04623ed426f83231f71185612f821d0ed61852306c3eb2999005602b87250c1a027400a83968ed301d48e54731a58a3e8a2e5c2630aca0f9c06086370e623d347d681371f6e3e9491e87cd0fa2488438b836d06de185418c831f0462110c2db8fb51f720fac2e583a28ec73edc39ac1371f591cc606082630412424a391cf371f41172e0c981911f423e8c909948a86470f6419188210ebe48843e4836d08120c6c1d594bd1f610c8e12c863701820f6430a85b706460db491087cd07fe13ec9148fa303223e92191c319229d08c600782590c6e03041ec80590e4a4c0438e872307fe185c25f831f06360c8c00a800f01820f6402c8e551cae177c1de87c10e6a1cc435985cb046247f4167876883f707ec1058597a3323e9a0fdc55704b218dc1ec81fb06da1edc13dc7170c3107ee31b82590aae0f64905831b1f620054003863704b20304900827b045e155c92892630ec6018c0fd85971e9a3e9c29b8043058548062ab82590c6e0f649008774aa473e940c7819505ee3ebaa90c12b1f5915ae2b6856aa0630594818551f8bd617a45854ee585a20a44772551d9942) (q (ReplayFast.packedGroup 6 0x54cc79b922119cd037e06586a705f63e9c7d9809d000a3eec3218fad01be0a048b483090046006402e8faf03da3e8415293031121037e0028fbb0c863ef432286471cb21b6408e8f4d22623ea40e58fb907b21ce404e83bf16b23ec2065cfb3013a00147dd811d1e9a0f5406581c903aa4ba41468fbd0c5e037c7d391950b4216641038fb507d63ee40e591311f51081e08e8f4d0e724c6491087cd29460fec7d883ab06ba10c47db923d1f49037e11783d5023a3d341228fa90396070c06f41d583920f5404e811d1e9a07547d38fa5016e09ec7de83ef07da081c7dc8fb5244201dc75c830d8f823eba13dc11d1e9a098c7d6824506123ea4a9781cb0b72184a103c11d1e9a0fb41cb41d583920a040028fbb232a15bc7de811d1e9a186c7dc81cb29523ea20e4c005013a3eec41c828b1f7a18bc6c08597023a3d341ea82631f5a0c247d28faf032a16e47da83eb1f721ebc13d87d0819700147dd8e5903920a2c6c086450195072612680051f7639640e440df8c2a3ee42e180de83931b64323828d01970c347d6409d800a3eec04e92e91f7a4cb4aa18fa6813b4cb47d380051f76027432180ca813b4cb47d380051f76027441c80cbaa863ef204ecfb3265a3e9c11785550aca0f648fb8fbd013a09147d4409d9f721ce408e8f4d00a601d412d81c30f823ebc0d18625253a16dc3e14005800a155490080050ab63eca002cfad000a54b408e8f4d00be3e9c106805d0e723ebc13080ca800b04747a68005041a165a002c09d0b024bfc900809d1f7a04747a682630e723ecc1f38004813b1a9c055811d1e9a0fb47da8fb326321ee438687390b2e047404e8f4c823b1a9c02d82071f7a199c2aa81c9023a3eac2e58621015504760e486670aaa3ecc1038fbd00b61a9c1ec80ab07da04747da87cd063e539a0e4c5971f6607547dd83d9018e3eac05680a30cce15547d2954104aa072417546679f6607547dd8fa5232a3e9c2ad8667014602b406395411f560bac12a83d9039307248d68bba8ccf3ecc0ea8fbb232a3e9c2ad82071f7a3e9402d86a70cce1c5c7d5822101563ed41ec83ef063e3ee41b6912d0f5d1c5e02d86a701c602aa333cfb303aa3eec8ca8fa70ab618bc2e5863b1f55172e7d982071f7a3e9402d86a704420a340558fb505f21ce41ec83ef063e3ee41b681970a0652dc3da420783aa3eec10385571f650de612c9224840f1d8c1bc88df1f6607547dd86350e720f9c02c8fa5247a1f3438e922106da0dbc18f843f0886111c7da8fb91f42081c1f5882d0e490de67d981d51f7607ec7d580c70c6a1ce41f386051f4a1a9c2bc82fb0b960de47d883751f6e48f43e6922106da0dbc18f84430c2720047da43799f6618140ea85790b963eec35381fb1f56031c17d86350e723e940aa837924423ee43e683eb29463ed22e5c1d51f7607ec3f245738dc2536a226c75f0ee90bae12a83d90ab60c8c3e6922124c6205a0eacfb305d63eac0ea95211f423e9439c876303430f640c984470342003ca8142eb889a0bac7de444d9f4a1a9c1108fb30c263ed2175c0c70542258c7d88fa51f660de43098fb90e2e3ed2110c3ed0899081e7d286a7032e06447dc8fa307d6482c27841c99f4a142441041a18326111c747415587b21f8208ecfa507b20fb41f78fb51f72184c28183231f75038e7d98fa704aa016439c83d5001a1a9c2e58fbd07da0fbc7da8fb900ee0c7c103922524421dac1b540cb9f42067c3914015832e3aea006cfb307b23e940068fbd0cce1ce407180151f4215cc065945a801b00347dc873901c63ecc00a8fa10ae6032c353811d1f563e940c98a691e9a11341f58fb500ee072208ecfb305d65492071c739002a3e84a93843f01c600547d082eb1f4e04747d681a11f5e3ecc2238fb700aa15cc353922524a21cd4110815504121d52110c2eb1f4e08847d180151f4201542b980270ed23ea411292c51d6608bc17c91a91f551cd60fa80690e69047621f811c834300547d0843f05d63e9c152811d802a3e842b980cb0dea038e0068fb900421a9c03b8fb507d6060c055400d801a0bac7d3400d802a3e8400682a501c63eba006cfb323e23ef42b280151f420684227857301961ce4006811c81c7038c7d586a7241a3eb28f8c0151f4206847d9844f0ae6032c39c91f081c700547d081a11f66113c2b980cb0182038c7de91f18392199e013807500ee3ea47da822d8b9e08b22e6c3e50ccd08862e682208eab04dc7a645cd85d63e9c00a8fa1033201cc7d9857301961ce41ec8fad0cce1bd47dc82a529163eba110c0151f420bac7d38221054a54ea110cfab01823a341104397a6323ed2110c0151f4201cc0cc80cb0ae61bd20ffc3ef09f105569068faa81c7172c7d94015802a54ea06fc3eb1f6902761068068802b0bac7d3805701be3e8c03985730196009c0cd953f0e72551c8f8801507aa0fbc1f687251f663ee47da809d0952055418f82c52a8a0e5a00ad53f0e72037c7d1819b05d63e9c03980e301c215cc01386a71cb207fc2aa856b1f663eecaa082211f5208b42e685b70b9e3ee47da83e509520052110c19b0ae600a40e182c50ed2471c1ef87551f6a48d41d485b704415506353820b041a3eac2268f4c8b9b08b42e695490cfd07fea9f95410e72037c7d182eb1f4e03840718e8d0c5a015c3538e590b6e) (ReplayFast.packedGroup 6 0x404a1751638bd24eea15fc4cb057d450e27d93caa263012c8c45111816253aa886c199297d06e612581b8830306a406c818102b543ae2e7915c9f7b18849814fbb899617fc1a683c89f7312fc19a847529950e7e083839e9f6f12547224fb58dd24954a564fb38d1e51ea7d8c6e3050a17e42d386529f5f458c8ea4fad8d263eae8cc912a9f5317440b48e50871310143458475097a1a849aa883d10761f5c3ef94f922c21154206803b032603bc05f872b07110e2e2d18f3480fb01f41c54fa7820a0d4c21c4fa58a4a3fb42ba4fa38d0a38d240fd4af103e10da7d0c34108693e7624891749d3b3a7434f4f4d832e24da79bc4c326491fce34987f29e2b14749e14f0f85b2179c33447f985221fe2760c2d72875145637084cb0a293aee198934e9d730fbc9de4ea58b46450a273c6e309cd3a362f392929cc737940a589d29cb3386c71086071c3d395e16c807b098e44441214e558d061a1466d4c4b8bda53725ddc52701f229a61a68e4c92c718ac27e493780ea49a2484d4432175237e2c593c49123101478a8e7e8e77466c14545c7871a1cec2e3488d829652b242ec2db2959214607f814290731ae414886ee905b09dc4f5471b80720ce438d807e904311cc9ee481788e64752100c46f0401200669187ef9a0a11cc6794315a2d20c523f2c6e30d4d1f861ec8a688fa3064c0dd47c38f86242416789068f870b5416889368f830b6416b8ada8f730ec47ce479d809a206a3c6c6b90f191dee1d483ca8eeb0b74635476ba91a497c3db4769900646fc3f6439387c20e4a3b1c6690cc2150206ec0dd25951d7e27585108eab1b8415991808e7b17a42ef8e0a89270b4c39e918c808b0114047445388a6125c24a8d2288a7114c24a8d1c88a7114c2678493071a125468044538992133c22984930bbe4dcc259846d0eaa341423f8db90d164e2426482d91666079c6f893e115051d5623684951a0212046258cf28e7329042c98d0e89271254669445393a21ce44e4851f12fa132424989d5099e26444da838d137e12cc36a86d708fe26ac20584d9111a0fdc302845313a64c444e747398992124c4ea84cf132226d41c689bf09661b5c4be847f28d226ac4e7840b09b21484229888c8927124c4be473585aa090c139826f15391cc637086a688cf122c233472580560892229c4730d16102c87a84d90fde20fc3bd869d0aae114a391c4751c491c5e013801b03d91bd635c82d327111bb62fd86e122191a9e35d8e628ccf165477a82772581191e37185fd0502194a30dc3351fd118661ac920e8c2b198488b46138daa0f4a2e5c68d177d170e3ce863c8b2f13144b7457d83524efa2b7c1a902c1139e14083108957103ca61439f890238f21cbc2d90bda1bb21bcc34b1c090c361a884390cf23932184c60529090bee39580f085e716d42bc427f8b4251ba13dc59314d509e6238820084630cc42a34207a8620c5a100c405066a130c21241fb85aa4cd20ead3f71be1072e35b8685274d07263018f0e8373031402380912476134c9568e33051505f605e8378829b12a40a641498daa063208ec1a70309038e05f885081bf189431583ed0ac5018e05b9472801b0e6c002c5f50291000e2cb953d1d1a165c001800d1f420014056811d1e9a014c72a8e5703923eac07182f900c61c0c384870b0df21df47d2827904fe064c0dc81bf0bce0bf426082d900e605f2031c003000a02b408e8f4d00c6548c00080de81c7038c35382f281bf000c06f80048393000c0718fad0612072c0068fa1000a3e940c980df815a047406f8f4c8007038c0068fa1000a02b408e8f4d00a608247d58fad06123e940c981cb05fa489438192210392001c00186f503ea54da0e5c0730e61072600280ad023a01947a640e3801a3e8400280ad023a3d340298faf033e07247d591991f4e0a942be820d01c63eea0e4c11d1e9a072c10495390391072e00280ad023a3d340068fa11f5e067c8cc857d1f4d072608e8f4d0412080c7d340e381c60bf437a870300060192071c005001a3e84056811d1e9a01d40058fa9022e48e48aa8fb10e12516204ec50309cd00362cb8fb301c6477c002809d001a10fc056811d1e9a0f64760948f06de3ef47da85550ab63eec8758fa904b60722071c5970e06001404e800d087e02b408e8f4d01c608347dd94591f6248e47d4825b1f660f640e4d523073d038e00280ad023a01a47a6400d801a1a9c09140c988e611d463f409d9f5604740028267019100167d98005013a3e9c12a811d1e9a082406086a701c60f64055805d1f42549c42e80df80a64c3a065c2990f61027602f86a7013a02ac8ca8fbb1f66155408e8f4d000a03040fd8fbd07da3ed498c87b90e1a083a04ec005023a3d347d983d9232a15542b78fbd04b218dc1188618800b3eac0658fb3013a00147dd811d1e9a1a9c39c83d901be3ed498c92210f9a07247d480ab05f63e9c0ea81cb0c5e0fec91c8ea483ab01747d0811d1e9a549c2dc8261061907267d9809d023a3d3406f8fb503923e9c12d95230b71072606586a705f5037e06f81c90519072e35384ab0155072606586a705f63e9c7d9809d03923ef4055805d1f42072ca438fa883970f6408e8f4d0e72014c7d683091f5e54bc1528f3724c608020e4c3d9023a3d3439c809d00a6098c7d683091f4a3ebc0ca952b1f52))) (q (ReplayFast.packedGroup 6 0x153c2da425189e604e204ac10704a2092c8ba81e7056645cc33e86710cf63cc409f84951282139ca37829720c6079401691ad049a3acc2de925309e6490c55f9195090211b4a19809505f204e4a948123146a0c4c0c786d528b20cc44088e591ff23f9481d900720e52046340941b107a201c2a393430f1a23ea128c4e7020e0acc0f2813f090212548b982970cf6418c18b8a2b0da61b540709459027219543f884fd23920942273c2b322e619c4798813f092a079c4a08abf232a139c05080a328022042273c107056645cc3388f31027e12540f3894109020a84273883181c204e2273cabf232a19c427388110c4a0fb4418830e957f19ec33886770cfa075c2bd4941a4d616d244bc5b50af504fe08382b3027e077602d91fa827f041c8b9867d086e0acc83190cb027d05a60ee8562827f1b5418b84f30285025673c91730cfa041c44b843b09661b5c21c848108da483c873949d18860acc3388f31052e19ec33b906302d207ac0f38553012a04fc2c08c07157e25046078ac105b201ec2f68e6905992afe34086b717ee2d5c606893f157e440c625883c97ef1a2c34e883d0f2e19ec33e90f5070e0cba0b4d1730cfa041c44b90e7087612cc21c848108da483ca4e8c430ce23cc46018581180e2d445ff8bf712722fec5fe868d0bd213646ec8ecb02d23eba601c2b322e619c479888970cfa527433d867703ae301c2bd8a0b16a23ce460048bf97ee0fdc60248978566041c8b986711e620a5c33b867d20c6013c09f8341180e0acc083906322e619f433b8671052e013c44b813f064a46b41a081e70662282c5a88bff17ee164c3468eab1d4e22fc6028c03212e300244bc107009e0acc8b98671052e19dc33e906323ba04fc1a0834917fd04fe016918900ba225c24a813ea3bb418c02791dca6ff2a8416c8922a1973e9ca50834126fd418e14a9172a03b0d34a724f9789a210f2217c4950619036e06d842f22613b5616e947b1daa4e9a586cb0d163611c45884063a1ae432c1f290cb20c640740318f96807f00fc03754db890e1442a66ca4724f2132c15154cb894252fe66a90d2a83b1d5c86f5243a97e50749218d0aa97f347c9218591147d3a3e068844f297d003ea81800f1d1d2ca60398b28a97f54c408c503389f2144200ac50300293f668308fd902ce40caa5bca9d169609bc65e54b587ce0dbaa57c4711b81524e13782771691522e34186851b29497e345925ea90f0f5c1d883f9255e02027e7c07500e201dc7e754818bfa49c2a39c48f28b7132421e5459a1fa10ea6e5cdcb192a09dc53a45cd80e61732a2bc68b27dd488e03a805907ce488aa21d23d08714066221901890431a2c41041cb85a6072a9bfd0fd29394ad69068415256947f62668186a38311d453151a78c0644f2836c03702e245aa825c2ff23f9263e4bf898f1302260c6bc502588e211d45354a2b85660c3a4f4ca9b13d209cc515500782ca033c058803723813ffe1ee863707fd3ff6839906d0aca412a1e2c3c5242123e625f88f89ff71ae462b4dc99ae637f46e4846f1b4508760e1825b043906667fd8191033240027fdd1a71ff93d769bf8f6903263d720cfcffb0332064c0cf90249ff73fec0c8819b200d3fee7ff8ffaa60716a43574d51a60626342608d50a5531a04954520787da52025d5d1bf175623023ddc0730f7500561eb80bf002a481a4e5c1a713954b2e965894ea87713646795431898e130c4b540f381e60612a06c041118d4fde1ee94cc90af02840d58857239d4fd64e5829ea7c346ac0c253dda39a06129e5d1cd030d4c3e8ab910ca42f01d41299224940b27ec502847513e90f3e37084cb0ca60f3c06292168c0318042d3930f03c23d02318c1a907d605840148630a42f0f3c90b83c896734f2c6ac85ed16714f2e2f585e91611171e205814b0b8d4f1e1f69076a78b12541bc512189fe448276ec6830bc61e3271ad2e91dba385a249c683278d072e203814b0d72072c71a85010925463e16e918f25d14f0e30e94eea77f0d3442053bb88ea3bba9d3c6890b1a1a7a9d0cd9f0bbe34ba9a8c9bf08ea267a997d35113914cb61f683a0a65317942f18d5aa61f4c3c2a95325842e2a2a988ccbd16f24254516530f83d238ba257c4c50296101c25794ac89c701cc25483e109c54b2e96589669cdf103c73752f189824bc2981c4bf098e26f297fce21153e09dc65f52e985ba52b2965c2dd12694b16a7084c5097a256a605cc0b08ea304294ecd2d0bb634ba949ca4b0bc62942934cd850bba3622931ce1d0bba383a930c5e30bb6382a130ccaf0bba32da12ec26104ba41d28e4c6710cee19f4a0651c7a95a0b2488691c9238d0386070952881cb03940af525f8d1a2eca41ac4cf106948f607b8105005944460c89110a473179c9d04f378bd23cda229c4d108a5483634b84668ed700d43b542eb84160baa0d0c0bf0341482e0c9811aa40302fc91e50df8bc2437a8fbc4b924c115a63448568a3e301d4994420f8172083a204c3dd08111e1624787849bb713046ed4fa7892a3e9a3f9c6df0fe546fe1ec8822a30b09248c251ad899e4fd2834c6bb20d146a605794b48a5f1a5c297518d8886524a724c47f1c9121062f98840a12f17c484b4fbf80e23efa8c4c05b28ad35e63428d788c671a1431942b180aa0ac28c0c5dd265d39e62488e78a2eb) (q (ReplayFast.packedGroup 6 0x17402d910308da462a005c00b181a22541b488e70d1a228407f805d00b604ec236849b09161a84423875b00a20c0416e80251199014634688a108da1a8441e87d705aa0b3c01288811d0222a445e81e71d8a0cd446140258d1a11b4350883d0fae234c25e862f080a458473f805119b23a0401284d9115609e40f388ce804b00ec45086a110761f7c4698163014e029402d80251f5e10340db80ef0e5e019c38e87092946019427883a11f3d014601d88a108da1a8441d87df11a6058c02d88611f5e103422a81b701de1c9c397806701321c743848e97294601947b68f8b0afa3e32005c369112a05a4450809f0d1e101408982b701fe21e4146887708e2475445b883d09361f5c4698e7f097a109401d800b05aa21bc740915a8017228446991d5108e1d6c0d9883b0fbe1a4421f8163014e029402e805b00a24b2418081b705c6002ca2384f11f19044e3478369112a027c14681631142017c02e805b01fe04540fa900920fa3dd47f78113088e00cc077907f00ce126c38488d3207e06dc0324115813e0a34202869102c62284028811508e222dc881849b107a20ec42388d30fae1f7c3ad84bd29f2109401d83f503e61ca40d980bb0017002c03241b385ca06cc18247298076017402d8f891ec6044c07793ab02a9002e3818705237a03bc005840d09ba0bf21fac05f00b641f47ba903f016e0f645ac411581fe05a415b809f051a058c02f805d00b622dc24d811520123dd481f8fef022600cc05b8728822b11b404f828d00ba016c08a8f631fce400c8098033016e083403290170e060dcc8ef8155202104560f981f111a6027c14681631142016c08a8113054a0fd48298ff31f1206dc019872887eb234c45088e310be0144227879f036e0fd410f88851d020fdc45843f5897a10143cc87d7084a39fc01d831b07ea47623cfcb610f3e0c12347c36900ba016c347918b093e122c465468f86d222540b4868f08da126c24581352206234c464883d097a201c43188c50b120fdc45488691d02230c4478e8290d32324450889500be4b3490288810bce3a8c89a8eda90c7218c46192b107ee22a2431c7671142163c79b88a91d02484c43993d911011a3e45b8369912a0da41dd868f10da218c236816900ba016c46e486391420b5c346809f00be017488192c9108e06d43ad88d30602126c146907f054a4052430c05d09ae140c82a468f86d221ec450827711c90eee60688e686d33034473889507760da4430805d00b61a3c2d0886311592186346862f114221b416b889e8d1f016c1c143698776225443683690c5e1a3c4308869113f2284028846d0936440c469883d108e06d49aa87430eb60c0c1838e2305ca0b8c1ed89c090d3106c02e805b181e218e1be83310276499c0758e790dda234a1b4c86d181a0eec317889502d2017402d887903ea23740b488a100be016c24d848b026a234c46581b51fd63dbc82280ed01760da474a486182d2228402d86c705ae218c15b928310d64a2443443bb91422184342889502d2017402d83bb113e237614e813a913f11b424f88e710da440c41e94e300be238446e861d25d50eee44a8169056e3b2c236849b0916234c44f887b1142440c41e87d70d1e006404f83ab011e130c02f81f50b1a3b440da8e3110ce169c8b08ef11f960eec93b4ed19142017c02e8e2926aa4b24800904505ca0b8c1f280c1089e003a44fc8d3014e029402f805d1196227c43c81f52002411422784f120913b2e1d5841b181d39e623a8ed121d938c645081b5113e21a4625c5e91f71303e02d83830b4e451a218c471294a13142184c0d856e05a245cc49b116f016c02e918a916b041c09d453b8a76396a447c8810bd6230a408c5e90a3a45420eec2cf25d105a60b488a11022077446988b9181a22d445b868b102e21143a78c0310ca06d4447850a9807017402d8c02981b303c45348b997fa229a0eec1691176229c24d81dc902305a4453881111722ff624a81dd820e07720b4c81111ce05a446988a71133017402d849b0281218616b82cf10c1223e82d805d200a113c718416988ea22844538bfd181a312c0b4888f0d42211c3ad8899059e39a616e83029c63228402f805d00b6219c802905b20823dc416b91d32591312e23a84bd00ba122c92e81dd09ae03ac7184c0d97fa228445381b5181a303e02e805b09160502606c05d00b6219c601c0ff02712ff620284bd08ea475441e87d72346109a5fdc16926a92fde0cb81ba96af51dc0dd4941821a3c7c87348119022229a47dc6930d59204640885ab013e0a3445080a500be017417a88e5112a21ec13b8f289023229c35780a500b6127c37b44e78dc2193a229c5dd1df10cee19d8bbc886311c48b041bd899253da0b4c68b0d1a223a09fc62b0b79025604a9173052e19f48318107056604fc21d804f005a41bc463413f837a025409f91730cfa19c433d867720c61b5c26784310aa607b400f816908a50c4651f8d150b0e34320b4c16907420fb411285bc837b02548b9867d020e0acc18881bd08750c46027854f118d06f61598107027e12540de91730902038412886d5062d06f608391730cfa0a5c1599063037a195421d86d5062506f68318107056645cc33e86711e6204fc24a81bd04060a5c33d83110b6a16c4321857e8623153c1979124837b06f4188843b0dc6) (ReplayFast.packedGroup 6 0xb222e1d2d719ed0b262e187751cc21fe42cb8e610eea395422a88db107a21ec3c486eb0592178c42f8c0519fa22344bc45978b2e36dc4b5485f97122d4449389c11db90b263ba8e5519b6342c6318bff170a33dc42f829105911fe672a845519c2343468f8b8b180e33fc4bd85970bc61fe22e1c5c308da03fc66c94388b871dd417892430b6a170c21f90e1217e04bc09b813520d6407c7cd8ff7016e47125abc4cd030e46ac09e48db8d3e1a345c6488f96fa12dc5c0487b907e20f472a8455111e1bac43d8cd7004a3302438cb7d171221c45bd45c38eea0bc42da924316ae170c46b8d23217e11b4730877505e2317492f869f108e1d6c181829d0c733fdc0b881651fba40e43f88a350275170e2da924316ae39843ba82f11e5e39544be90e11b6e348c2508d0711b613ec2e1888f1102211c26591390eb6143c871906b032e02fc1ed83f90f9e1be40df83010c7234825abc77505e22d5c8708cd501fe33625abc0ff16ad220644094b31a15235e46b896a9b6f131425d8cd69a0f1154375883d11b6348a3bacc0f0eea2d9a66cc4cd16be30de0c387f117bf46ac09d4b5782c60bc425084fb099a2d7c0c387f123562e343ba8f9b1fee407c83580b70066064c5ab4775981e1dd45ef4c0f98120b745c644b1843212c2606d3d524b5300e66581f5145d2ff625c8cc689630e34205814b259e12c25fdc4c1255122562398894975716346834b618bd64e22576c4bb098e33124b4c4b912d128e607486190059270649384bb170125c64b884c70982331a4b8c971097e25a24b6c43b12a3104c20881e511cf077c01648e5853e07940ef867d235a22da447c5c3111e3322471c8e307620eb47e948e3a1860edc7ea415982b20eb41db8f5a91c3134421b843d08220d84024818c91bb04347cb924b009e3f8a46dd4b10d39144e6868c631c522e12073c4d11f3a0404248851301ce061a46bc97b08e225b2469c68b2551036e06280928017002c06d48d180165162467c00b2291233600594429197002c95a409580160252464c00b22612316005923c8c03002c30040dd80160372461c00b246122f600593fa862b002c18a47b180161ec2065c00b0195195600586549177002c71748b98016515245bc00b294122d600591069167002c91948b180165142457c00b280122b60058f408b7f002c2df482f801620ba455c00b22d122a6005914a88d3002c23448a7801644a2055c00b015500b6005802c9143002c87e489f801636da44cc1b523dd225626c8fae911f17a42f18cce910b1a2c2388c36910746944a882d915a122062f585e315e521ee25b84c3198921e613790de90ef177c78b48758bd217746664873898a130c4b4463384323a3229dc68b080a0a4443985398a7614e429f863290e71a2c2028e250d3a20f43eb88390a7a4582438c58f0d920cd4434865b0cba3c6c92c486f9cb619749c4486d81fe3a02435c4c3066a312c32d865d1e363fa2434cf371fe9020e26980831e19219e04583d103160e1c9ba4865811a007c8a748638a5a44622cbc4b70b2d21862698e7290bf115467b8c6315da2e1425b82dd1d3d1a4634891b48fbf20e429e8ec48f7308643c1479f859e0a4416e868d28e235e48e382ac8e0312dc94f42cb8d1a4aa2164c2cf107a211c3c4875b05960b24180814b042e099c7a189728d235074407468f8b26161451c45c38bca17a468544558d6e34021b4c00b22490d162c693b885d3002c174430b84ee170a184c21706110c162fd913c854b1adc88f424d868a1c020d9c44f17550426005810928a5067e370864882b31ee47ac400ba2b2002a053c31b067102962028fa2813f0acc02fc6e50625002e005887a80b71b8c1b34023a18e422c2b290d4804317a401240198dca0c5a005c8a7014a008400582b31806056404f848b06d2029c27b88d100321b5400582b3062e027c245846d17fa300c1b488d300be016c8468f95041a48ec7ec8022813f002c15981b280bb101441c401980160acc00c402380160be4435886510ce1a2c351840517f620f441d87d70fbe39fc22a8033297500663cf86910d1e00640528369014e13dc4698305041a082482880a506d2029c00584f70dc6234c04f805d004248ec185828b03ce05640cf80230b5a1554152824d0a064012152c0a5004205647ec886c849b017c44a94ab054a40b41f28e8e8047017402d80628033002c933809f0032008c12686d8860b017c82080b700ba016c856424d862e0934182828a8f3f1a441b488d30016029c052805b09ee0acc394cf710a063e52348c05d24ba0da4899468f80160acc601440d8bf638ca1fac3b702990eee169949e86d32264159800a860b3c4c0f641b380ba016c0a041698c0e48e208ac3d906d501462c48050822717dc36c40518d12176c3038e9c8017002c45340258d6e5122005c025001622ea012c05d00b6125445a400b86d20094a7e836901fe00940058267013e016c00c802300a207b494185a70bf202440a4865280a30eec0f3805111b6164c43d405183ce22541b483bb11b61a3446984750d4220f407f8f371d0222ca012c89507761a34450869b00160da49338025107a01444698475022621dc137888303ce235c2c98f37115e1b9c81a411388ea2284139827710de079c43a858f1d563cdc19891a110e1014645c8368804b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29fc25e8a629e7343ec4f34d139c26178459f4a3d8d36491c51e858d1a253cde16889da9e6335cc2ca8b85a04a2e12115c22b13d53cbe481858d139d3ca624183829e3f437c16f87da8b8f14842e34f1b918a50ca786c01b06b6223e2c093270aa619e4339866d111d3be607d90e69a6f11d42388d369db7160445688bb0aa53b461a8937a9d97187c83b4e979bee1634541452b86a212542954e578d72309a4d1c68108ea11c44d18e571a6d3a566ce858d14cd306e60d8473183d3a3e3458d769ce736342398d76819303246468471190139be9c684752729268e4d18994919b0f2c3bd8d81268d1296046923b094914ae2c093270aa619e429588cc9cc302542504e558b0200b445d8347233938c63bd931d0795016e279805a9c5f16043234de98a562312255c481095536de16a82d7122d363e56e82d117d52fb656f82d117d9342623a8d091b1d35e62c2859327c632ae23a8a5e91b732ac2c68a248f871f0c46d8d2b85a60b6455b4d0d8056007c0f64d0b898e34aa684c58d14b9341e5a082d1189d28de51b8a7899fb33dc546858d1c0d33de2c28bab8b262a5251bc58d1bd11a3e3478bab146d21962fd8865079d33a625e84c31491338625c899299af02849c245758c4215d2664c5f10c3a1922660c67f0da210da631c1b1215530ce39e8d5a980b299c2c98d9684f709ec5c2859317ff500c6c24b8594ae11cc52d427ba5fa11c423a827a8f8b1f1459d4b5785aa2b0a4b9ca2d0b2632c24b5d3ed1b7d22562678411114223141ac843c90eb225443a8d0892d3540409d492791da164c4a248e199d211c466d48db85ae1f0a457c4b7097a30ca452c6e10bf6192244ac8750bbe3322325c6d70daa192a447c8c9087522363108578910312e469b487b835e02aa29cc4c50a7121ce25a88948ee71dcc438c5930b1e2a7229cc4050a71219e35a8d7890bb17b472b47f9898a12dc4d747df8306145a3cfc0fb11a11e2e35a8e0a8ee7383c2ca8a8c8e034ff426289b68c73364c2ca8a5c8bab0b5c5494415882a22f22e1caed12d225ba2bbc8732862330219bc3350a8d0b260738d22838b11f473740e7971a071419b80e71812081c04a897d1a1e1a343408ce3098a0b24a1c86a10dea20f43eb8d010a7b101c3ef45138a7a20e2164cce312fa343c164846d08e233cc0c4835d19a60cd4289809f05661d7c45781a7205d0b2616482db013d0b264be868d0aee20f4164869c8aef1e2428994ac866f039c0e28775066e2e347308c091a1e25f463585771a0a06d42e1457792fa1a3422a857708da062466985e9098e0b2495445c38a26463a2bbcc6b12fa1a348819285107a12443c48189295a334c0b585e90de906263708188866f2e34346833701ce398434081c508aa30246878ce312fa31ac23884c519e6144c974878b0eb220fc3b986cb11b637bca3885dd0b02345c0f78d1d0d2e15da289c14b1a010cde0738e610eea07145c6833712fa31ac9438d04866f2e34370868d1cc21a0422a8c091a1e338c4be84c50dea14ec2f48cf319a6121c0c4c4cb0a31039e0c4809501cd0b262c98a4083b303fc159926b281a050a073c1c50312039c0ec8b8c857b03fc159926b281a04e20ecc68d08aa30246878ce32872341425e86a1107a076457b82810dc629042c9886b19a640d404591e283b30b4499a40e7831207140ec86e301cd07660c481c5171a1a346048d0f19c60a4415e84cd0dc61a0422a86a7148234742c9851f0d3a20f437784071a0106263ba81c5171a06246048c6b059207648bb880083b30b3c2689103107a1e246b294ac83132e343ba81c50d1a11546048d0f19c631ac16781d92872341488184bd107a4e243c493350bd252b457b8cd3028a022c269818883b3133437082cf0d0211543538d1d0bba0cdc165930b0d96164c0ec87590f3d0cde25b8d0085931b8407341c59a46490c0e28095171a0cdc60482c90eea170c23685130baa20f446d45138eea0bc40e289730a26041c2da86388b871dd45c6868d066e3024164869d107a1e24a5685c30bab1e24a568d2112fa31ac76e816b1c510cde92181c5012a2e340e282c9181204342688775066e11b421b8f9711c250bc33a83c719b20f463739122866f1a34268869d107a1e2495594ac866752a42bc42c9838a3024167809518d50af623682b0838b348c92182bd038a0b241998c090b2e395422a8d0f171a3484680943912fa178c0a586e924aa217404f4333971a1a3472a83331a1d0af60e2820798120b4c4be41c5a486348c0e282c9057a0acc103433388aa34846718d010d3a178c25b92a4857b0af4346869d0666338c72a84551a421c046804333907a1e5c3eb845519b633dc25b84071dde3b14166887b01d60cc442f8880857b395422a8b89170a223c94f420788da03fc0a1813d09e646ac10341c59a460b2446d883d1a1e071419987970d921b1c60482d1057a338c6808af7177a393c79b838706620f4466941c585920714199c46d28720ac615980ff16ad071646d8d0f107a1fe46048d0119c6395446d883d10761a343bf829105563b5c15882d10fae1b24363816308aa393c79b947d080e3bbc1988337066607140758867114a1752433c83d0f2e2bdc42fc4d310cd1fe63cb87d70d921b1c5be8b51170221c472782d1080e3bbc2698331154a03ac43342c9a486) (q (ReplayFast.packedGroup 6 0x1304495435586aa12cc02d886528da32cc0de88f8996716042fd8bc986964dbc1e9486590ca0d54259805b0b022f242fc92b11f7a4d3c97a86e124e2473c17a83e91e252f261aa8a49a65e1314602498799664cba432c09510c923e69a1859311e723e452484c111e521961aa84b300b62194a0a92f491d71314261898690cb1b8c2c094ef24de1884142886525f10d561aa87c311d5268e16b902491d7016c47592b124120d542ba925f1f7a51b42fc858126e6268c93891cf205e4e224d1d25f0d362f249c4950d1ce62e1413789a2a05f11b4819435591d6016c9a7835506860acc0f188b6a04b0b54490501f85ba453423a8c42a0271a349b99389220620f47dc81fb0bba2d1a808d14d08ea2f1a5e4c69b16f21a34a87938895632f2455785dd15612f262f085eb179123ae997805b0b0223ac80892710dae5052475c267172e23ac02d86810f86405c809849b031225cc3a09126a02f545c2c98973140a0b74503501191d61f0c5cb868112e607543e28a05202206d43df90af05ba09bc503501391d6099c340897303aa1f1450290af202317ac772c5e11c15390e504859317d532ce4b981d5180a06d423a8a0525a62ff2502ca1b0b263122493cb970d362e1c7c685e1179a4e242c98a0491d70acc04a86e3062e390c4938cb31c8623ac5cb8ee5202d32ce8098e430b02466444688ab10ae40246598927924e3f741688593122d32ce72188eb1dca32cc48148eb91d6164c4994e43812a390c16c82d31ddb27642c98ac49c872ff472182b31dcb3b9416d88549dcb1a0477685931892382c7728b3a9c872e5c5fe86810b021bac41e9011202e49c436b93ff1c85405e34086eb107a1b8c2c082b3233222344558313035e4ffc2885011a0220acc8095015a736227a809c6e3062d40465fe868d172e0acc8cc8581111a22ac42b901090cb17ec1e7946710ca1452808d38920131604236827b0d2e46c42bd500793da164c5ae5003a6d626ea7fbc33518f93d6e35a8bd696274f7c58985e11b212e3e7ad8b8f098e24aa7adc4c5098624a2655cf5b098a32aa7f9c69722551c069fe87011b093f9e56e859313b53e36557859313ad3c6e1a5837a9a8f4b8c55f837b06520d9267ac581081e3e9c9068ccf957e047c45e4cb38d1a164c3c59388982b11d46024bfd940e164c5e64b978d6a4b0c3c54b879792164c500405b80b6517259ec1b525752a965c385e11549223e07e888e942717b42ef8b3c900335744008b9693e30b6447e4971805222da2e4c6050b9120065818c751f5e305239cc4bd27110d1e65985e115bd016e509845500b61a6c2c08739059227c47c68fe7100225e423683470d1a12445fe93a5271120062c0805b0d361ce41648f8d1002016c39c8fe712e21a6c1648b8308aa27c444194b1271233162368b89820e1324925906f11e12e0e264839e92e33f9c44187390d36160402d82c91f1a27c422a897117061a349c48b890fdd33060f188a0971311b434d82c90a4a016c34b840f1f46041c6604b8397122dec1fb8b8297fb33145fe8cf492f31344086906f086e23c62098368900320042ca88f09003333c26389788e73016c34d85810e7217e407c934f1f1a4c9c1ad8ae903c622847f388830aea3c6ca58869b01f211544b8880127112ba66a38ae90bbe2bc26a3c5e10bda3332478c8f1098e28ba4d9c4551a0a25f4a6e8af6931b351c4c684b91365351e26384bb1a8d398e7318c549f1b14947c64b91898e12ec5c84fef935e12e44c34feb85b22b727f4c4bb1a853f9e04a805a9bf32c0425f8b2c97e330f425f8c1280b7016c690859514811bfe37f82cf05aa2b2a37fcae305a22fc2331c68d0d421bfc3314d19a71e0bda579cdf9194e2f145988faf1881198e331886e93e327c468c85e115e527c62ed85e715e10d1e4f88b8880b7338c39c805b0aea4d3c198869b01f20d1a2bac1e3269e14942c086971f4615d417883e90cfe105c3d846638cc610927f1c2d905ae276a776ceed13d5016e02d8ce29427079c39c405b80b611c467985810e72078c101934f009e14bc15988b680b71ce49a783310d3603e402d834689630a44258434799e610c44be405b8b021ce40f1820300b6149434b83470a5e22347d183690752105c33f84010362082c23249f9898a4c4a1a3c5810c8e160439c85250d2e15d49a7804f06621a6c07c89f914260d1c1af91990a5d0d1e2fc834707520f3a509c73926e64d3c198869b01f24be454c868d14263f749c485e113d53f7616982d111d1284e4ec88ed1426178416c931493f328044eb89ed0bc20b4498a89f89f7332c47058b3b18923ebe10c916c9f47160455f4135826a0c4a592c6b90d6a2b22587d143161e12dc5924f9f868e539252fca5f0b1a366a79ccd130b1a162479c4f9da53a17949d04f9b808e012c0c64f8b85aa0b3c4ec85951595344e7c58d12919b29a41a685291199331625f84b519893e361ab94e49f17176c2f38b3c9f133e246c584bf1a5d3e2625e939e9eeb228478d4f6d8986351a52fca5f0b12298a537cf6d0b12297c2388a6e9edb298c2388a729eb7290c26388f49957130c4794b3f8b1a2cfa53dcf5b1ec616246558a7a9ec7470453f4f5b8b2a16346f984751b353d662c68e189e871ad454c4f419e8216542c68d9b097a37ca7a0cf410b1229ec25e8a5e9e83) (ReplayFast.packedGroup 6 0x3cc7048593152d054e07988b500b616049b18a4f0c7237b426e84752206122c4228bed157e1d3c95b920d09ae142c130944f0566054a26ec0f3116a293c5448ded0c72494c1d585811ae636ec881883d108a211c3eb874f0eb639fc07584dd04c20acc55f829e89bb235446c8ded036a142c181830709be137417182752601293e07985930bba2a5a480d0c90cfd23f648085890b2a23f2524cfef140b131c7f44a039b82163453949f98dca0afa4e6c9cd14922e824e6c47508e62e724dccbc508ea2e9a35fc98313f21afa29cc0f300b64bd44dc85392562163c38049b98a7216244e684bd098a26e24e6cd87098226624c7c98f1336130c4c5498f898a131c69646bf8d7e1b244c18ce1131d26f634694de92e72f04260893292d7176c5274901920216344e642c18582280a45acbcb0b26280a44fc5931c1d2216442859314fe11cc5394431866a10c2446c0f3150922166f684731b7514e629c899d0982362a29cc4bd098a26f2297ca6f0b1a52bc6cd44af8d161a345d7442b8d161a345d842c18b1a2f42141cd3d0bbe37120eac59314fd050e0a180d7028103ce079888d01c103ce02d80e101e6077c0f281d5114222dc1a0949c83ab03842c0864700b603cc2158621095e0bc42fe9469202e0a0c0f281df11420a74a788495058213bc83381d4895f03cc070805b0b0207940ef88a10bfa194c36a818488c341847e2905920b606cc802442b8b0217f432486d503ca077c13dc8a1030b125421b84951f422312079c0f300b612bc07091a1069e0cfc0abc08b09a6077c45a40f381c2079c67e8581110a12bc02d94fd095e03842c081e70c8e07940ef842b040616fc956827b030a14bc016815701e5061680b925f0d4203fc41e81850f1205145fe897308c22812215c0e10b02191c02d81e7202e4dcc2fe86530d9a25ac5fe8c051a8225cc502868d22060b3c14892d3107a4e2476b87890fae14e4974842b22c23b148064461859e52b213dc2030b0211b413d90090d2e06b444f8460972f148402e4a4988e22eb24c3ce7308ea4fe2257c4af01c2160414194810c8e079c4c3496b88da160413d86971a8d22360f38cfc895f03840f38581095e33f4442d19911191ffe2f48d2c8a7314fc61944af81c2079c5ff925f01c2016c3408b971c5e1ffc28b901709ae4cbc5fe8c0512d625cc50282d7052212bc23885391bad1ffe5ff827b01c238bc5cb932f149230144b5897303aa221421882d7036a1ffc93b8e510a7e375a4c3d32f12e60b5c4c34bff81c2079c02d80e119fa0b06245858117da0b040554bed83be227a563c6750db1272e5f682d5059e2b1a475c1e31db51f16a038d8e8deb23ac37a430da5fa2ffa070c0e10b020c343e285f91d2a016c18687c51d2e342c9048d4126e603844e5944d1a0e16344f582d114353a5e2fc84d128ea0d4478686791df222ea74ac6e1033e49c49de83ef1e9636b26aec5e11ab937a633d8295052e35e64568e4c9a171f14186805b0b020d345348d098cf62f2694b837b144f04dc1bf48db821a4faa40fc4071de50c362c0805b01c20c3437094150dae145c75c819e8deb342c4cb430d903e016c3e2830d08da160402d881f01c2236c9a086f4928f36dc7f5895c91b717ec2678bc8911f236c2c28593144d0c362c085f928ea4c9c6f4830c8877223c21d4919928e24641698ac6928f0b64168894695bf367423a8df691d33f8c47782d511d1257e56f891905aa257a56fc2d705b22b7a5d2cbc308ea2e925c3d1db188520065098800946f3ee45e6481f81c2272c40f80e100b616043e28a37119b12944664a37a5ea1bd2252c0470949272e74b84751d2907666bc869b1a12076240fc05b0f8a0acc40f46f5a7161a8441e93730d023cbc90486f50dd625c616c8ace903f17e40f581e312e23b6a3e2c0e119f90c564e581a71cda0a7a0ecd3e3146d038602d835529fa016c1aa81d922ee13442c080e108da3c6c086942f062a4994050881f02750c567cb922f285d03861aa81d909a2016ca368b87021a4fac92f80e10d4220f43c4874126e60c540ea87c517fa25cc502938923b64d827c6c2d117d1038602d835503b251b40704b8786aa07649e0805a83b30d5402d94fd170e016c9588d4103b13bb65cd84c317513b1e8a684c31736390e63e8dfb85ba306260acd5b0986365a5c3c05b06aa53f40ec81d5097a3012090c121241911ae42b8313035e11aa0ecc35503b253f402d4927a8d62b9a32fcbc708ea2ea22bac10911620a7a0ecc1d9124e4dcc32f8e6f170e15d40648b85161a0b5413794fb203e404232fc1d9124e197c2ba8c1528d637ec5734c15a4be1a8441e93730d024824375465fa6e61d0480b865f0d1a0c549c442bd835e06ac23141d9924e0d5402d81d9057a3ef49a780ab068648bc0f18369021250f2298c5310af50c563e282d114090af61aa80e100b5076605080a305ee0c52070c6e327620acc15e81d90626122c0704b87982a07525a7cb4f05aa0b3c5504b4f969e0b445514927a04a016c9588927170e390c1688fe6970f0b541678eec924f409402d92b1202e197c4b9901303a9197e3408b871f1a401c76382d10cbe249a809cc0508ea404a812c5fb06aa1b8c328912285831a5c1604cb39966267c2618990996713144fcc4c71a6523e697984c50986254a432c9f91742))) (q (ReplayFast.packedGroup 6 0xb6455147c18f82256a4abcad705b2255a4f9c9ef15c20b445f749ef85aa0b3c564495595aa0b644aa495393de254c16c8ad293df0b5416b890c92c327bc57082d912c127be16a82d7123527b661182cf190d271616b82cf129126f62fe8e70937337447ed935b1b9d26de0f292f69363389416590f292d710d4781494b9736131c49a45ef9ae6252a20ec6810a3e3a9c20e85ee92bb2f1425e8ba692972bcc25e8c89174e367c58b8faf1849251602d8d1d1a1e515c679492b99e611c4671491d939212ec6eb48fd9b1213044cd47f98ff2365a479c94f097630ea476d357096a12ec4df48db91b6131425b892e91b72e7c25d892a91ab24cc25d8bb6918b2e8c25e8bc0916b4ccc45a4619852a231430c88b0919709cca318300915f2c3c4659333043222ba465c8b50432307425a8c1e916b4d9c6c4489f8f120984549894e910b22144d884b91315221625d84c71a8914c69b59003098e353a21ac3530682231445094f08587497c954412b8d0219a495487710cb61a2c3468541175d03ce2598435087a1044462405b8256079c02d406b841642a202dc885025601ac079805b113e14c4161489f80b604ac442806b01e6165429888999fba23b416c89d8910b04ac0f38884911b29f42c4859513c5221603580f30dfe16547c58f3714111ce616a8b18887728642c98c46825703cc34d858302561ce421d485f8662217a39cc59301e62a72350c10109a2061a21dc12b01e601ac62382cf05a632bc44689c4885710ac4a282d9158910ae16882d3122d054e0a9894505ae2faa161c2c312960b4448e42c385a60b6456542c1936e0b5c6504153859e0b4c4ae406b80d616242ca815313fe054c3508f5b00b610ec2c080f300d616242ca842b05824ac416189f513e63c5c4fb46a18876016c079806b0b12165421582c102a61a044fa89fb13fe280425e81e711961ad435989d70a620b7c4f687b913dd10ee215843b00b518e626888da89bf25142608c3c82a7054c215c12b00d5054e03585951e86137c02d842b28d21b5ca7a858106a24ac403585890b2a0b040a981eb1566078c4508a7908da23cc2ca889889bf137c03585951e8514ae2618d3689bf016c21592b100d616540a984df19d2296c25f8a4289bf016c215858100d616242ca82c102a61a3434086eb107a078c3508b8509bb080c7f9442b80b610ac21dc52b092a041c36b8e44885701ac2ca80f300b616241608153151e1ad434686388583176c54792b112d509866d08c271916476c58c415380b6054c0eac35129e63c0c07ec0fd08220da20a9c06b0b2a162402d8153152a133407f818716be3e6c24d92b1137a079c0488e872931054e03585950b12232c54a406b81e6054c45a80f300d6054c02d82c103aa3b444dc8bc525622e6425f842a83ab01ac21d84de82a722140a9806b01e6016c13086b524c6075434684dd020245dc9e28a292536293a26ec1d509ba1ce446a488d8b022afc9d8488582a61a3403580f300b616045378ed1110a4ac47c4842b11b235ca442c06b01e629cc35a86399e8229ec9c4453181fe0acc9d881e7052a0a5c0f58edb0da61b5c18b93870319054e346806b01e6016c34085310c72054c08393c51bbe263492986eb107a1a84442839f0da233d231cc88d0a6301ac21d84df0d0229bc53986b501e623f4035863909821bac41e868d14f61a82297c4b71ed90b0e34b8fa50a2d01ae2978b830a5e03cc2c0869b1406133444f85830d2e01ac7cd81ed058614c244fc0f30a5e26f444f4a03919603cc44fcf59153914be29780f3113e2a72297c0f32846016c24d8a6f0a5e03fc2668979030e2d7c7cd8e8716ea280c95881e70121280e02d80f30b02280c52f8a730d6a3c5c53f834d1a125392297c0f30d0229bc21d88cb0a5e23f452f8a730d42131435a92a49567043487381eb198117260d782f6885703cc53781e71bbe4e240798ddf0b021a0432d868d08562f545598b630b924e5a542c24b1d0929fe528858d1abd29f659f89e68c7329fc2c68df2887703cc02d835103c607ac4508f030876160453c847f085611b4537863927121ad4539443b896635442ff843a94f30d4421c8e390a522312539c0f3152e1634709463980b60d440f581e311423c0c53780f30b0214949588e391aa211b431c4a6f81e6016c53781e71e7129be9588a6383ce358a527ca510b26355a514ca730b2636ea4dec58111b123fe59091db185d04ae2ca858f151901ae095806a9197016c07988cb09bd23566c9859314c5232e2c091990af23fb428b479b8282050ca94406b8b02016c55f849b0f360a7c03581df024a232a095c05b09361e6c035812b03be232a3cdc5810706016a29ccb1723b6309226fc58109be236402d84df1f4623542ca92b101e6079c6b185390d021e6c159829f01d63d0c33487d911fe53e453348ff948a0fdc53548998d0219a441f91d527121a344fb479b81e6016c26f8f3111aa165495881e71ac614e434089bd0f3619a435a8a7d11fe28a444c89e4937b20fc8ea910313ed235626f858111aa23667f981e304052356079842b1ae6016c26f92b103ce358c29c86399bbe4e2226fc53901e6054c2ca858f14f22a1c31c89fd08ea26f20a9c53901e622d434682610d6a13749c4826101e6054c93d44dd83aa3d8c23a85931b2507560ea8dec84c3) (q (ReplayFast.packedGroup 6 0x2b143c7c1b523ad04be02d80c919362b1c097940500b603244dc8c9b0f1e2b1c09784df8d6a0b2c26f86b50d023ebc16e8b2d25e2245a097c107099e28a40978e05086e0d6420988e6825f2b1c346869f020e28a4267883d0f1225b430c88e5085a04bc0ef8a39194305140ee8c48993726e464cc0c900b61e3c346805b0d6a2b1c9a192a90bbe356a3c7c2d70f1e27224dcc68d00b64fbc4dc8a37192f041c7404c8f83ca22824dcc68d01ce0d1e02d869f107a201c35a937b26920cc41a0804f08263a9c4dc802d03be0d1a46bc69b11ad318602d86b519660b2a62fcd2908e634924d6c68d0d3e20fc41e86b50d02177ca718025059612fc4d64c5b998611cc66348f18bfe126c1a688f08a5f14bc69784b91afd304675d9160917f22fc6084beb94924f140734b899a9a11cc69c4ad197e23ebc6fc43478e822f52064c68d068e03242ec8ad117121ad402d869f107a079c5718967191634ac5494959896e25625c4c491171122560f0889529852b465f580c90bb20a1c1a38c5d12ce079c346805b0d6a316c2628ad111063892143c5f90b4e079c93887df050d2fae2ec85f9019212445f3c107249619d473848f1a27a49e41be40c981920d1c35a868d00b6176447892c513621f0c9548ad18bc22b424d8c1e70bb123c60838c9711e21ad402d88cd136123c60f38ad311df0d5c51488f1241d23360f387c290ef016c64b8c61119a016c35a8877136123360a9878f8d8e4f6a064c5d9068e016c5f380c9119a4b14346869f10861cdc41e86b503ce2fac0f3878f0f8223bc46f895f25620fdc4a948cda58a1a3402d86b503ce2334623c7c3255123362d38ad3256223325f3c5d917cb041c24a8351087243e44784be38d1a2dd602d929090ef177465846f18d3e20f43cb8807020e4f148da8c46868f0d1c26686b50d1a016c34d88770bb21bc407f81871d0e2adc07c8b751d022b8c95484b7193d2e5e52d836896eb016c34683470bb203fc26681871d0e2adc34d80f910ee1bc435a8be318fa130c9544ab781fe13340c3818d0936079c09d92651f76145c0d492188c6317ec28a8e3b05e218c404b4969899a12447cb8b7512d110d6a3981df086921de1a3868d00b61a7c41e8797103217641ad86f110ee317407f8c95107a1e5c3eb86c922c20cc455b85ff099a061c0a283c9070e2ef464f4ab7907a13340c381450f2e317c9c98c7c90ef1334a0a849b01fe06340c38e870276079c9328fbb25620e1c65e94131e92326a378cc8b06b7133408084911f6e061c7cb8e8706b62dd485845d98d1a016c34f883d08a632c21c4c68d25210d1e6548347191e016c34686f101921ad434d838918b612f439194df10ee176407c8c928bb3176434d8405143203e457148778d1a1ad4391869b01f22f8a1a3cc8f00b61a3437880c90d3a20f4340834719023234202887718e24ac4651852110722fa243bcab70d6a21da55bc1e7124f3e3456d4347991e016c34686f101921a7441e86b50d022f94958892719161c8c96685e1068e2b5c5cb8ab6924f323c5f292cd124d2f96647805b0d1a1bc435a838917ca1c8c0f38ad297cb1ad463f92d518d90e2664786f11932079c5f281e702c60e2426c8be705a22b6264cc1e712b528660458a1897cb2f941688ad6991f016c37880c919622b1e34693ee8de31a3402d86f118c22b1c9514c679fea2b1e9bd8331100e1e5c7ed8c668de32b1c4bc868d00b61a7441e879702022b1c7cb8331222a319c3788ca098cf4f047688c4798e632846478f1119312b1e24a8ca90de3134434d8c5901f21b9c62383570bfe2b1c3784c59986632c2628c3571565311e6338c5898671a34617c05b27dd30762498bcc982f1a3435a92a881fb530c1ab80fd1c092d8e2ef82ca9447288c58a4b4393ca518c54bc21f16860c02465cac9119631424f2c9e5152e285c139936c9447087c16e8c228fff1ffc6c84a1f84de2c8246cc59d11b128261388ad693b7288c50f89db141225061688722869325041a488b291df1ad434088ef14462d8c4ed4c058bc217524ecc5a714b622ca3cfc2cf05aa2762085c5a701f103ee08580fb1175180626880f90c020d440f081e90f3d2ffe2fe86d905e2545c78c4bfd8d6a4cec61082cf0595082610490a695e72bcc0ee4bef89820b32571c5e10bb62b8a5f6c4bb09722642569c5e10bbe2b4a5c3cb8716652fae95494df0bc22b8a5f1c5db0bbe31e25f0cbe304322b525eac05b0f8a4aa25e8c2cf05aa2aea5e5cad305a22f825e2cd2d004a35f25d7c5df17312eb635a8b8f0dd62e862f085df154d2e7e25f82ca97230b5c16a890e925f2e444948025125d248e16b82cf12452e7616b82d512092d8e2f094dc967f305c5644af382ca475a30cc67d0c31039e34d80e690d70b3c71a468f88ea21aa188c68f06212a3e0608ffe94fb1a2476a46158cb2185204ec3db0139209605f88248fc302dc3f04a798b3a4e5a539c59d1fe529be35d8f2694bf13b4a6d4a5b8a523e7a527c681291528a620891ac943312f471547638d061d8a501c07129d10e5e26383968e4712f4391419b84b24fda0a7c19b029d28062cd8fac8c2b1af430a49ff817a472a071c19701c502760cb809c904b0f6441249fb898646024fac9f505b20b444a449f785a624124facac905a6246a4adc73915aa0b445f14925924a) (ReplayFast.packedGroup 6 0x2c4c756452b80b6032402e80f3047a090c217846d0d1a1a7c41e876701fe2d7c0c4807926c61cd4282cb1908e22c8a217c42f0bba1afa217c86d0d1a1a7c41e86b5085e4aa428284710baa107c75389a48a0b4f946cb442f85ae267c23889aa848708f423686b50d1a016c083924b06f2381433a83311d4e090c48b8db717d60b2c3769362848711b492584130cfa19d43378e0503be1ec211ec46d0d1a016c34f88470eb620f43c486b5047a079c07e8b0d05aa17848ed8b8505964aec2828c1f08e230aa11ec68d047a4a44186423d88da1a3408383791c0a4d4c68740f380ba08f412180f3198a10bc2f085df272a11c457d442f8192017411e846d01e60ef41218cc518c20d1e16b82d5172211c448840f3847a017434680c900b61a7c41e87890d6a03cc5868e6f05aa476c165852b183503ce121823d00ba11b4346805b0d6a041c4bc88cd135a316c0f18351085e03cc6b192a8848708f402e846d0d1a032402d869f107a1ad43a08243068e0ef429787390dea3c04655452f900e1ad42ea889e877b133407f8b5f077a061a1a3c6b500b6041c46e84c919d9090e3a0868d00b61a7c41e82431d5a14ba11ec1e700ba1a34064805b0d3e20f440385fd24a60d1c3c788ff18c20b5c11e889f88e2227c4c048ff8d6a016c75688dc8f1f0d1c45f805d0d1a016c34f883d100e46d435fcd9708e236fa2fec05d08da032402d869b0bfa0d1ca148be70f1e1b1435f478f8d1a1a7c41e87890d6a1e3c16781dd059617742ef92ed0296350a3c7c68d0d3e20f435a86810f1e11c449f82d729c617542ee8d38913f53644d2478f8d1a1ad499d92a905ae3ab44cb42438d1a016c7568242868f017434680c900b61a7c41e8347252214be34090ff05ae538c5c4434780ba1a3402d929104871a346878347061904be4cf8b191b4a1b1436491ef04e605dc121405d8f1e1b14364805d0a5e04bc34680c900b61a7c41e86b504c213144908faf113d0986346805b0d3e20f43c482608f1f0174297812f0d1a032402d869f107a1f5c3c486b50f860b2c2f0826113b22b3c3188b228e73016c9ca8b91255118c657994f880bb079c297812f0d1a016c02e8631098a4fbc4e446318d1a4fbc6cb405d8a5e017402d86310f1e1ce42ee85db1c1d1ce6346869f107a1ad439c478f89961b8437683892a2e0bc45ff8f2b026e0e42318c52f0c62032239cd2a908a6054a318c68d00b61a7c41e87890d6a0e240a982cb0bbe4bb43c78d43029607722f7c5dd1ab514be02e812f0d1a032402d869f107a1f5c3c486b5099a03fc0c3814503ba14bc74086310bde17fc4dc873911fe0e1ca858331185126e602e80ff0a5e13340c38b5f0c623a0403c868d0192016c34f883d0ece1b144dc84b70e6a2caa4dcc6c50a5e017407f84cd030e18c47408b5f00f204bc34680c900b61a7c41e87670e6a2c6247fc68d00b61a7c41e87970d6a1ce45de8b271d462caa39cc68d00b6493439c92a88bdf03fc2978e81137114be064868d00b61a7c41e878900ba03fc2668187028a0774743812f108e1d6c35a869b0bde2adc07c81e71ac623fc3648ebd0a5e09dc763830091ff1a349d292a88f1f17742ef8c128bdf017407f84cd030e0514097868d00b61a7c41e879727de356c6eb93931b2d0176097868d0192016c34f883d0f1201742f781e70f8623fc49e8faf03ba475c3c7816b097a245247fc68d0d3e20f435a92a90bc21e3c4ec8a270bc22c6c47f8ac2944f06d48eb8ace93b31784483891111ff10142dd478f957a243c3c78b10915f05ac48745ef80b622bc34685ee915f1a3402d869f107a1ad41c48153255222bc47f8c2d134a1e3c6d848ff880a31242ddc68d0d0216ea457cc2124d21e3c4cb45efa7de1c0211ec2d7133d017602e812f0d1a032402d869f107a1d9c34d886d146e23fc4db85ef0d8a1b2458788af04e608f24dbc0f9069a37a42d38bc891ff28dc02d80c9025e0174436868d0d3e20f43c486b50d361a0472092a929be17844ec924d159626dc47f49d981f20bc4a8a834d0b4e276451390e095674ac455c4a3780ba21b44dccc33146d25a690492a880bb04bc064805b0d6a01744b489b91473350416549b98d1a016c34f883d0d0217842ef939515f62aec4dbc4050b7745b42dd883892d3017472080c880bb079c02e48e58e821ad4346805b158e2b445ea405d993204bc34680c900b61a7c41e87890d6a1a0407f88e5186625a40ee916d028a061c25982cb17fa177c2dd805d1a7125a635a8bf116c6304a472c0c9059e1a346178c48825f032409788e506b2041c47293c50992124421e835700b61a341988ea7286619d435a86ed26c6245c6db891d2551245e2648107284225a21acc1070992124421e8359286610440ef8f7491cb016c34681070992124421e83311d4e50cc20984110d6a0da446ec107286619f433a866f0992124421e88bf1492237421a89b691bb016c3a08db7255122fe2648491020e23740c68187086a0ef69329424825f041c09788ef07791db616e92a6877b0324346805b025e0ef446681e70d6a1db495485e10bbe4e34486878f15751db6064812f26820ef608381e70d1a016c34f883d0eda1e2435a869b06922acc4bc84d11da2389c198835701f205140c68d6303ba01e482788bf077a3a8c1c68ac089bf137c2f0934b165a)))) (q (q (ReplayFast.packedGroup 6 0x1e3e4878b11157a1ce60da8e688e031a3434f883d0f121ad42f091db127a0b2a2ddc0c907121a6c4db40d58f120b740ee91d703221e24346829103ba16ec15680d5080e1fa2297d14d0605137e0f38388883b1fc47bb43898bb2032402e86b50d1a016c297838904861f0c8d7841d255217742f08b132a36137a20ec68d0d3e20f43c4883b0d6a1c0449e829105ba07748ed841d115e38a21c4c52f0e72017406482430bb214bc346805b0d3e20f43c486b50f1e0e243e28723187a476c596478f80ba45dc29782608e731774a02452f81920174121805b00ba03242ec87390d1a1a7c41e8807235e1e943c7852f0d8e1774a8b8e29139206d46f8452f8d1a1a7c41e8807235e1e94297478f80b61ad4361878f25511e968da87008a5f1a3434f883d0d6a175416582cf02a614bc4a1478f8bba365a39cc68d0c671a7c41e878909a6022c26e80ff1942062a2ecc0c900ba46bc4d885d90c662b8c3e186b50d1a016c954859d8b3a322a319c05b0d1a017406491af1362176412192c50f861ad495485e115cd17662ec80c900ba134c07f8633090e061c66c875f1f760ea452f87a48c6726c434d80c90bb226dc571805d235e1ad4346805b13b61a7c41e87670e721e3c3918adb17d218cc653478f80ba03248d789b10d3617644db805b0d6a1a3457189db0d3e210c39b86ff11be4e949588cb48e732b54644895b17c23a3233ac1870bfb297c2f7c71702c1167626289588a5f11d49f744dda57a3a9a249c4071431090e243818881e7167426e40c980ba0324079839f048617bc6b186b50d1a016c623439f890e133407f8b5f030e49945ef4243819201745c180f304861f0c99e805b0d6a482416542438dc2121ca0f40f383ce1a34079805b0d3e20f4403805d01921ad45c1849324a614bc2f782cb05ae0e7c12145ef970632ca297c0c900ba2e0c34680f300b61a7c41e8797100e03fc8fe81450a5614bc346869f107a1e240a281dd183114bea6c93931bad14ae8da8d96892703cc02d805d0192121c35a94290926260c29782cb0a5617ba297c68d0d3e20f440382d7073f0e7c4c8449380ba03242439429170603cc02d86b52676090c99e82ca84870b5c1c48996847b53f407c40f383ce090c079805b092608f447c4493a5de305a121c1e7047a03cc346805b2546201c121839f236a31ca1cfd4d902a5090e8da8c82847b0324079805b257203fc8fe8145107a1e5c63e93a3191503ce0648b8300b9032602e86b500b608f412180c901e60e7c73792f505950e7e02d8107073e12cc16587411c922ba2079c68d01e60b5c16a869f122a20f423a8807234a2e440838e49236a36da079c7c108ea220c4aa840f020e527472483311d4e251a064c243047a0174346805b22ee0b04064869f107a1e24079852f0a56124c57f452f9622476c60f40f38d1a1a7c41e878908ea03cc57c8493a3b6302a064c24300b608f402e917705821a3406442c192b611d449382cf16ad090e11e805d0d6a016c12182c109264bd416585dd0bbe14bc0f38d4c8a5f11d40f3933a8927016c236810703ce0e7c72384b3135a0cc42498d5a8583090c11e805d0d1a016c29782d70d3e20f440385fd0cea26544c294d903ce0b0233ac2d708ea0e240f389968bfb016c236810703ce391c1988ea702a514be346852f0712079ca8e452f88da041c723833103ce3a9c658424380ba08f402d91770486079c346869f107a201c29785fd083e14ac6a645fda36a3612297c4750ce9090e0f38243059e1a3402d869f107a201c02e852f0bfa1ce48da8d4c8e73536461e45fda2ee2dd46c2452f847a11d4346805d22ee2dd46cb4243847a01748bb81e717c65472079c6b50bbe2e7a064c6b50d3e032441e8475287e03ca11ec05d0d6a1a3402d823d0a5e090c3e185fd25ea482471245fd8d6a1a3402d8481020e0e7c72386d70daa12cc4d687391c4a17849c68d63121a06d4964854f25f5090e297823d00ba1ad402d917711ca090c51c805b047a14bc02e917711ca090c3c7910310761dfc21f85e1271a4e546b18abb13be0a4470b85fd10023aec73c478f8d6a177c29582cb097e2c447d78c1e84871a6c16782d517a21e7c56183f704861bfa2fed103107a1e242f0939515760b740ee91d70b763b5c203900c8a5f079c297805b0bfa1ce656389ad1ab517f6297823d00b60b5c56389c88a5f079c02d805d22ee14bc2fe868d185e356a33ac6b5267628e22fec6b50d1a177c29582cb097e4fbc6c2452f80ba08f43468c2f059e1b242978d5b02c6440c41e87970fae375c2038eef1d8a4e4c1c684ad0076033c0ce88328a5f45dc6cb452b8d6a177c26182ca847b1ad4346805b047a2b4c29593450f863892295c23d15a6017435a868d00b645dc34e883d0a5638940798c6d097e3202295c05b0d1a08f435a805d22ee2b4c62c89db0d3a210c39b869b04861bfc46f89cb11b24e92121c0f9091623642d389cb03ea465484c423d83ce3162079c6810dd61c8c2618c7081931ad46408c6d0bbe12fc954405d8192017423680f3047a132c12180fd03ce10bc478892a885f03fc5af81871d0e2adca69424381920174079868d00b61a7c41e86b5048610bc29583470a5e11c420f89a5180a2c7220fc6b50bba3a9c20f92a88a5f032402e80f30486365c34680c900b601740798243085e) (q (ReplayFast.packedGroup 6 0x3b434d868d00b6051c34f88470eb607ec4db8b4283f71a3402d869f108e1d6c41d877f107a1e249b982cb167e4e3414882dd03ba43dca3882af06060c048848253038606dc11a893707e62c120a3c02500ba27cc076869b0d1a016c5708c9d25523bec2f389b7196d03b6012805d0d1a016c34080c90d3e20f442387890eb607ec4b080ed13862cd40a38c4505ba43dc3c6818b846a0c020a3c4bb1ba903b6012805d03f6062c34680c900b61a7c41e8807055a03b4259821d06c213140a340ed80ba00940fd80ec843b041c2488231087907ee0c5868d0192016c34f883d0f12017426680ff030e05140ee8c4501921a3402d869f107a1e2407f818b099a061c0a281dd16be01e43b3802500ba08720c5c68d0192016c34f88470eb6009402e818b03f6270c59a8deb036a4aec54340ed92c21a3407641fb92c21a3402d869f107a0ab49af81fa855b17ac5a341fb80b63b220c5c68d0192016c34f88470eb620f43c4802500ba03fc4f7818b188a1e2c59a82dd03ba43dc1808145046a4aa425981868317009402e80c901fe1a3402d869f107a1e240c584d3055a07ec1b084bd187e4aac0ee43618d1a016c34f88470eb60cde5118a6083f7017401280c913de1a3407686bd03f503b602d80ec855b03fc0c584d30d1a016c34f883d0f121d9c4038a290c324a5c30a81fb0d8a151c198818d087a01e4713814503ba08765648f3f142d07ee346805b0d3e20f40fd8b4683171d044f78dd102d7016c9b982ca825f1a7c41e883f100e1d8a076c615255100960f3802501da0174346805b025e032434f883d108e1e243ad8359138a051c0c584c502d6308a0c5c05d1c16017407680c900b627149b982cb24c23874012812f00ba03b4064835926e6271434082431b8e368462984710a75051e02e89d0825f0094076822f00ba03244e2818b066e04bc346805b0d3e211c3ad883b0efe20f43eb878906c2362461f829105ba077487b9471055a0c0c8848147043a05943b294f923fd0d8602d81b528c638a219bc9c50d1a016c34f883b0efe20f43c486811386266c4dd894908ea12f435c829105ba077487b94710a760ab488480d1043a4a8408c418b8d36041c9e282c8825f13142608d8881ab1f5c29e402583ce009402e8d66804b1cf402e8d6701aa016c02e80ed0d1a1a7c41e8025025e0b5c4c782cb0cc2201c705861b1b4104be403898b1386266c2f48336804b079c097816903ce009439e8d66804b0b5c346805b0d3e20f40128d4f1aaa1304764402585ae1a3402d869f107a20fc34084c7004a3b246ea412f8d1a016c34f883d100e262c0f389c30bd207940ef854711420cc4a4e897681ab079c02e8c77195a17a409780d51706321c19a868d00b63aa206ac12f00ba31dc656868d00b6324406a81698992041c4b69433086a10440f28360825f017463b8cad0bd21a3402d8ca51896321c0978c910902041c72383311d5104be02e805b0d1a32946258c870bd211cc34e883d100e07940ef854711420cc4a4e8c6481db0174346805b01921a7c41e878901fe03b4269808b031605140ee8c5281db01746b380ed00ba1a6c09785e502d208f470e4169a4a653f443a412f83ce03b40b4805b00ba1a34064869f107a201c07f878923fa05140ee812f22ee308a0b4c68d00b61a7c076805d117e368441e880700b604be19b8e0a81db079c02e8d6701da45dc02e868d00b61a7c41e880702d237ac6c485e9066a04ba0b4c05d02d217a47054169897e03b48bb805d0d1a016c0b48475282e27b49544169897e03b402e868d00b605a48bb868d00b6308c4f694c681db079c02e8d670d1a016c34f883d0fae03b402e83891b6a09e46f543898d1a016c0b4cc4b1c1503b60f3868d00b61a7c41e8797100e01740768d891a5a35c43ff8d9100b635f487a83ad0a8d04be2a38dea81db1344080805d1ace1cf44b683310d1a016c34f883d100e151c70540d5990e11c443440c999720176346805b0d6a017406485d90d3e20f41c484df01da12ac06a812f02d2176c2ea89a30596098625b89b482d301742ec838909be03b406484ab01aa04bc346805b0d3e20f435a89d322f21752097c68d00b61a7c423875b107a1d9c35a8b91249a04bc16540d580ba032407684ab09be0e2434685d900b61a7c42186fd107a1e5c3c484d301aa121c07f8187028a077466c8c272562504c61a8c3902d22b0206ac0c900ba03b425584df07121a342ec805b0d3e20f43c4843f0d6a098406a85db0c661a3434f88430e6e0b3c16a879f11be2acc4e540d582c61a3402d869f10761dfc41e85390bc24de4565847501a903b62ec84df07124d8c02d86750d1a1a7c4d1852b107a03b420f8c2e8ceb137c064805d09a603fc33a805d0bb21a3402d869f107a0e2426f917726c61e2435a82611c8218ce3918b868a731a3402d869f107a1e2435a86ff0a721c8c62091db1661137e0f384de8b773bbc76280eb10bd14be16b82cf129d05ae0ee816b0a5d137e26f83890d1a176402d869f107a14ac5ba80ed0bb6498a076c6b50baa2722040c0ed010114ae064805d0d1a016c34f883d100e46bc29544df81921a342ec805b0c650e2634685d900b61a7c423875b0192017421f83890956137c2dd87c304861c043c795131c522ccc346869f10761dfc41e86b508ea1c8c0da80d5120d) (ReplayFast.packedGroup 6 0x3b60768025171903b6012817b01da051c09580810d6a016c340816b03f64aa4a11938b16f22ad453c86052751051e02e812b090e03fc66c812b00ba02040f3839f01fe13340c3802502f64df424380c90d6a016c9588fbb27160e1c954869f028e20f43cb8819282605a45b9417b8d360174040812b047a0324012805b0d0205ac12181fb175a20f435a86810d3e4e2c2e58ab5173624d49a7838d02f30cc41cb416b83ce0202095c12b0192009446d816a825705ac012812b096e2efa095c05b02d612cc040805d085e11b435188470eb6210c37e883d0ece079c0b18179019213ec0128b6b174e04ac554417982d60324040805d004a1a6c14380f911b505ae0b580810d6a009402d81e703f605e49be82c282f3009402e8081019205ac0f3828716fa2a945bf81fb10cd05ae040805d0d6a009402d869b099a10bc236849b01f2079c9be8b4f059905a616a8aaa828f4f5c5b5412b8d9208fc139923923de0c043058609017e065444987f68193020402e86b5004a016c06482ad0462079c5c18ba112960b0a076c5db175d03268bb835a8103009402e8081019203b446d84b301fe061c2fe886d1dd903b60128bcd0102016c28f86c5028d032625986c50d92016c3408491020e10f419880c911aa3f6c3b8892f278a2702064cb83117e1e1448b4081804a02045e6805b25bd020602d802500ba0204064812b0315032606480ed175103265e6818b099a03fc06481870cba2ea40a28b9b29b220143f5910b0b95051e92f9116825721b45a740c98a3e032488b40ed983a2f3419a8b9a8103017424884c9020e10f41988b830d6a009402d808106b24f14558891703f604aa040c4910992041c21e833117061ad4064812b170622fc0b481fa80bb03b4040805d004a016c34d823110ca079c4db895d028e1dbc41f86a3046a1a7a0a3c147097a2dbc55687b916b5051e5548b6b0f722d52076c05d004a051c02d80250d4620f402e808101da1d9c40391b516e227f4557887916b903b607681478cbe46bc08393c521e503b625986a301da20f40838c97100e25cc7ed833112d903b636293db1189020602e80250d6a016c34d80ed0462079c5a78081064e4ac45d286892552178410e4081804a016c02e80ed03ce2d3c11883ab0d6a1a6c35182cd107a211442385e126fa1d0c3a7875b15522a8c43e887f155a26dc48289d7036a142c183830307b6068c060826905fa1c3c0408aa102962aaa076c337028e009435a805b02f205ac2ee80ec82f3051c01286b500b60aba040c1b502f202040bd4337828e017401286b500b646bc08393c521e60abe16685dd1799051e02e802500b62d3c0a382af066e11d45b782cf16b50cde5b582cf16a90abe351883d100e0abc8da8bc0855f1a8c41e8807055e0cdc5bc82d708a624ca19bc6031432124c32e84dd176d0abe8da8ba2828f01748d786c7192e051a11ac3270d124ac45d2421fa6fa4aa202ec025043e0abc02e80250cbd017602d802500ba08d435a82cd03ce2e82157c23500ba009435a805b055e041c0f38ba125520b3432e846d05863924723833116f61ad4340833712622ab45da838d072d0cde340912117010abe35a869b1da245dc87982cd0bc2176c2ef8aa70c022e6211ac23500b90ab60f381fa846b00940f38b4e80bb009402e821fa7024dda10ecf051559017635a80250192016c02e82cd0cbe016c012805d0d6a0324166846d020e0b0c7238331183907ee5ce892480bb0174012818b92462de20a3c02500b6051c16b892d12622084499414780b64e0c378887680bb017402d802501fe032435a82cd0cbe0b3423691771f2e0cc4095405d804a2d3c02d802500ba0b3c0a38b5516b62d743478b5282d74c7c5d1414781fe13444b6833122ee009402d925f1d4e2f3202ecb6900ba2dc2076c65f059903262ee85df172901765b7868f16d645dc5b6938308e6319c5b34025804a03b4064823100ba5042064c025028e03b402e868d00b61a0434f883f110a03fc0c586c50d9250645e24025804a0174346805b01921a7c423875b03f605ac4b08b4282d707ec0b5814709961a34064805b0d3e211c3ad883d0f12009402e80ff030e05140ee8b4705aa232a0fdc0ed02d608c434680c900b61a7c423875b028e009402e869b136e090c4788cdd03f6274419b821d28c6087a10ec68d00b61a7c41e87d70f12285c3188a7083f71a3402d869f107a1f5c3c4891b162a2b243188b1e82d70094904802500ba07ec4b0816a83f703240a380ed004a017434d839f077a11b424d80f91ac62bc422a8ea283173bf41ad414781da01740a3818b0a6208c447e84bd098a26ea0c5c02500ba051c4b080ed0d1a016c0fd80c90d3e20f442387890eb608c410e82cb046a30fc59782dd031643da11ac68d00b61a7c423875b055a08d423a89d1036a4aec8eb8a16855b2b2439c891a846b266c58a8b3d14c108c608388ee83f7009402e814712c21a3402d81fb0d3e20f442387890eb608741658b3f271a0b7487b8303060206d411a891a843b1a3402d869f108e1d6c35c8b25129230fc0da92bb142d07ee0a3805d004a2b8477d89610d1a016c64e92a8828f017434d80ed004a1a3402d89f3028e07ec34f88470eb637444db89e5152e0b745648c3f0a0e4aea0fdcca5097a12fc6438c5118ed051e012805d13e6))) (q (ReplayFast.packedGroup 6 0x18c353848d043e466426f8a4106b6435c0c78f9482d3018c09f82b30dc617c40708317009603d43218eb302d1056691b816881bf037c2de414386b6434209fc2b302b204fc20f816b0286056409f80631d660b2429385f3172e06620b5c159027e018c2508a6f00323acc0b585270be6066672e881282d7056409f84a100c629bc921846d06b105a617485bc827f018c15a8f331e6a19b436f82b51cee05ac0b4924f1d6617dc09f416b856a1b7c18b41598566056418b86df083d0566159815902d616d40f3846082d739dc3f9832682b30acc0ac85b50942079c1f941599d660acc03186bb0dbe39dc35280e1064e0a6c296867f02d214b42fb84690656158a031c16b00c60acc3718ed280c705ac03181358dc6038615983370625018e159816b24d611840b586e3298204a40ac81990366181431f806307da18b2031c16b043e0acc935813503620f3c5e78ae90a1a018c0708c071a2a346c678897b19a2171c67f41b382d61b8c0ac81350332087c23688a50c9217e41888358833305ac09a82b324d61b8ca6081592332087c09485790c4218fc3bc86ed179e15dc286806306aa2e2c6038d1b19e225ec57a8cd119fe0b4c2584159825205ac37182b30626530491d828524d64574025813505f2128479a9195148234740ac882f0c5a0fb47b383d51f9e018c0c781991ee23d947c18f570e52064c12d839683333dbc7bd8f6103fa3dfa0c7c20d210e4104805908d089e1f820acc649260a08cc0f6802b02b2063c0cc82631f263dc47cc8f651f063e4405f855b0636064c91141999ede3dec7bc8f811eaa3d847b9831b07ba155c12f81931405063e10690872082424484280b707ba155c5ac41598bf6428c9cc8062826b0acc0b586e31da60acc0b586e3062e0acc0b586e3026a0a7c14b81b3062504d60b586e3026a0acc18a8312826b05ac14081350252124a0a6c04b03a219fc464852903d904d60b5828100961324075915d233248ec321864504ce04d415982f9028212841828577029a05640c7819909f63efc5dc83a707aa00ac26e81ed03ea16646888c0115de25d46758ccb123212c467c419989f60acc3178bb907aa066405780b71f8906661ff87cd24a246a4a6a8fd2831f28ec4ee8a331462282c51f8f1f29f1056627d82f9080238cc2868bb907aa05647b98f8104be0b0a0acc1991f7e141c8229021200241248268fc3207a034422780af1e5905360b5813505660504250830509f6190c322862f05f206c4719850d07e222ac1648599055a063c0a6815908062dea0a6c3f520b6408c802905d038e238c0a643f5816e0a1c3a6875124a21c748d4885307fd0ab60cc83f50a0e0ab40ac8ccc87eb411481090012092410c7e183f5208d141e05b82870e9a49448d48065006a3f2226fd5291dd1137602b8f5d04c613741cb8f5f1ed202d459444dd9eba3d4c7a88f4f017e2ca2264c54f04650e5e05891d084c7096c1318f84826b34740b582b30dc604d418b846d05660a041cb44038796238c601413582d60acc09a8461046b0acc935413582d60acc371831702d6169426482b3026a1c5c0d98854826b05ac37186a50b4a13242c0804b053604d40f68233298200ac0e9923b04ce493c3bd83a3036219fc201823519b62fe43488aea89930acc935816a895713cc00c436385660d82128d3651c4908ce9f8836282d705ac68e41fb87a60e920d9d52904a105ae0fd816b03660acc02d869b09e60064a6541b383f652e40b582b30d360104279854f0542079c0f180190fe20284051915d19aa128445b84f70052048c119901b21a23f5c86381b32189107e1598019145612843cd416b883e05ac0f38493856611863cd8397061d114e6828cd3087b0fdc690441f82d6079c15981fb0d3612841f9c0190e76027a0b5c3f302d60acc1f981fb2972016c34d94be87e707ec2368944873f028406382f714550e5e0a088570ded0e2632a832503c60d8a1b0c6df1da5072e34281ca86b73404a1d8d0486b3338c6878cd322c6340219bc831053d0c9e2d781e70e75000e019803100050b0e7aa80b51ec23dac7bd85cd1efd0abe9248d20855b53b47be4287816e06fa121c6790cde405211fc67b065d08d666989fb1a1d08c67f6851083f707ec691821f8566006424e84f302d507ee69182b30dbe07ec3f98625228a160469085db24923c842d781e7062e099c31e89b3105107ee4be81fb1a0a39dc1598f350b361a4c36f83150b92493c314821f053e04cc094831702d205cc91d822f0f3a3f642818460843f19f433b867b299108768cc857e83f734146908e7703f6189436f82b3062a0c5c91d8fd9249251120fdc5c91ced068e86690910ab6436a0bdc09f0b92145a0b5c2b30f36027a0b4c3170e760c4a0a3cd3509762602095c357099e17fc83783d3008e23440f0808d01460ea48b240ed933e12ec6c140c98192131c25c89128193243425d8afc810323dc25b88f480bb1a2c44085ca804b01740128bd680bb009406480ed11b602040a380ed09660174095848701fe30dc909408181da009406488db0102051c2ff805d069a44f403c92b101da05ec9c58fbb070e1b14012805b259a1a7c41e876710322dcc39a8ab4828f03b4012805d025603240408b8f03ce0e7a076c025171a03b40408147004a05ec35a805b25624e2c0f381fb043d) (q (ReplayFast.packedGroup 6 0x3c521cfc5a1073d0936208824c833b067427146bd817e39f2352c3771f551a66138885c8cef17a42f18d6a8ceb26fc3c68c428c131824332c68d1751197615980188cab0a04a4043f58c2a0fd2328c4831dfd19264f0858513c518c63188b0a85070a0c2388f9c8c8b02d4a43463f8a4e17cc2b18ecb290918f635a8dc685070a0c2ed85e51a7503ee33c80fb21cd0a0e7ce8471050518ce3ef828a865b04cc19646318bda17945a5462983ea367230dc6b9143518666138c8b1b3a299c53e8ba88c1709dc02846099966309c699899f14ce369435c82d32859180e1688b4a8c03120c15840db89be2ad2049c09321e2036a2fec0950de917662ec8971129d0fd61fa92a88bb30b44169892082f705ec025443194ce2a344818a55086229d22e6c581027e490a2e3c5f10c3a16840cf45b3812a00922d7c5a1199115de48184bb14ed15d635c8c188ab30894a4243478e2e061c0c68047068d142e28589e88aaf17e42d392708a7b1204723453b85ae4bc2285d4931976524c285446b8bce11aa29cc10d12da0d4c1a088e68a6737d42c58dfc862f4ec407f82b3052e0c5c18993dd0a63011c5424507859e463a1f4c3e9059912c6258850715110fa61f492a88a57357c2f48e028a534dfc16889f68a1709c457245078bca4a4a273c26f25cd137e84a872d11bd13766de8d9489b30b7476044d5866a2042258c5e9252512ae0f1849688c311844f385ed14a1020604084bb098a296206dc0db0c9d125e45d8d7889270d44a4e41598e2e0562235c2711d3911a62c0884100b5106620c8b090bca2d22230c5e70bca277a1eac18d07aa061a20fc41f12ca0b4c5f94453a7a219a200ec01d011910de34187c6883f0b5c167894c883317b42f38d68882b0234062836285d3547c17444039b8e11c46d0430599be11c467742858d360a14182847112ad0fd632d81fa84c30fbc4b140ed81da131413043f1895a4d742038d6e87d31a243468ba487ab01241a343cf97ea0b4c4b3439f8c3a0e2629692e486c743c427342e99ab617b459d426384c60ba457243618d06535a174c26305d10d6619a86650c350d562619330866f4b2c25d8c9f11e60b745df42c3866e0b0a10fc419043d043e0878232868f063404880a102c1070619f85f503810cde16882d517e50b0e56682cf15c908fe33e823e84b7096c1618e0c82db14cc392816c8667310c65482dd178d0cb6932818c86572f445e54327865a1aec1d243119b4a4a3c6d04305868e0b54174c2d7123d0b6e35b8bbe8587178c2f48d68855b0b2c5e642958b1e1a3a147c497086e1b54356428597222552131c2d905aa259212fc6b918a9096e2f285e31ab108ce450896a843f0ba430e8698843b1aec3e941d391621c940e941fb8d061bea0e9c67b02da22c20e6cda508ea37fa0d9d2c71bad037e11280de83630b44629416d873a21220a6c6b91891047608e85e70bca178c580411d823a2cdc2f68d56823b17a42f58b0681cb38046f384d91b99018e9c5869e8097012c1cf82a08097012c32880e503ce018c8b882c881eb077c0f2857481cb012c15980e5116600a407a830f062e1b5407f93ca81eb012c15980e51166007c01480f5172e03fc09c8a8527c103d602582b301ca03d42a6813903724f8207ac0ff00950396072804b0566018c07f83170daa512c0c340e580964ec40728d0d00960acc371829b1162011c07a86e31156047418940e580964ec414d829503da011c338829700960acc07285b527ba39da072cf330591012e02582b300320394142804b0dca0acc0318313090e05043af884e81cb0acc031804b1e3a03940f382c881cb012c15980190e76027c025c2b302e6012a06ec6d10d9e1aec04b83e903f5012e031917105660374371831701ba1b8c159806300960a7c33e867101ca03d6927831281cb0a04371846b1155012e04a80dd0366039434380f505660a0402582c903c622dc5cb8e550c86487c9b98af71a3a17840d840e581ba0a0403182c90536229c07a814c81bb03742d982b301ca06cc14f8297172e0b22072c0dd0b6606cc16480f5172d0376031869705660394371816d053e012c8cc80dd004e074c0e3857b0c860c5a0b6c0630d2e2afc33d86e3062e190c10e40e580c61a5c15980e5053e012c06e81e303a60732072c2b303660254031867d0cf60a5c55f829b0b6a079c2a7836901ca4ecc1ce816d00c61a5ca648d19061d05b633d8abf0b6a153c9d9839d25f217fc147923b07a61b5418982db02da242c49c89770e8e25ea06ec29b01ba03d445e41b38366114a103cf87148107360e6889683fb0da499386d720dd06ce03191710365071e34b88c30afd06ce04a86e309aa3c4c16441b1840e348c682872319c5066616c807b28bd063e27684eb115505ae35d852d01c3271c20a802c80c7038415983610566038425580631cc203fc15980e1053e13cc14b830f02d354a409e40e180c605a436f80e082d305a40318e610dca03820b4c063056621420a1cd1f19a20fdc68140e181fe0382031c09500c504fe30e8333151504d636f88fa8207040c2ac855b2199040e84385572121018e031836305663b4c15086e519ae128466a814280c704fc0b4813501ea040c15986e300c649ac18b816b1d66063c1c488410591063e40588130a6a07b20b5c13f0dc60acc0b4813501ea) (ReplayFast.packedGroup 6 0xf42172c275062d0b6e3728316852f0b6c17280b301fe0c5c9d886d502920a5c0c3824b239a28aa172c53701660b6c170c0ff05660c5c46386d51f350b6e059853704eb03fc15993d31d02231a114c5f50736542a0fdc2f7062507661be85b4838717ec3719166833717dc0c682490ac616f41f68228831718846b040d58bd607ea059c53701661dcc06a83cf01661a0c84f818b03861a3434f883d108e1e243ad81d90bc6066c37541d998aa398c0ee41c381aa0f3c0598bdb126a2efc2f184bb07e9062e05980d516f21a340c5419b8aee0cdc953418b997a28b44b38c9f0bc612ec77b40b381661a6c06a80250a6e33dc37f85cc81670354012853701661874545827501cd02ce06a938b0d3e20f440380b30d8e3a0c38040b3a7161a7c41e80d5004a1aec0c581d90dda08bc317816f076a02cc423875b10761dfc9c580d505b6066ca8c917b139d066e423875b10761dfc41e878901aa00942db81c3108e1d6c4218737107a1d0c06a818b07564b2c17282dd1c4606d450d889b060e066c20842db85b637da059c8470eb620f43cb87d70e8608bc5e38bbf112624d40da8303060e21cc12b8bb3104e2d948a6865f02960b843c88bbd1d8a376c26d80b2876b062c06a8683196a259c64f8ca90a3a2de43cb938b17ea51fc41c8c95080e209c30c41c386020c0c05e81b50386253a16dc33315063ecc62141d981aa00940b786ff03b109d62d08eb30c99076606a938b0d3e20f440381d90d8e3a0c4af41d9876a4e2c34f88470eb6210c39b883d100e18bc06a80250b6e23b40ec83bb05b62ccc5a089eb1242221c44481f5082206d42b48e29060e0f9c172826504ea1f9a1ddccb5145a496c57341c3a1ee51c47d981c2876b03540c5843100490b6e2f58ec883b30b6c99a8ab482df14dc07340d58a6e03543b980d500b6062c537804b0d76164c2c285810a6e1b8c32393c3106a4be430d938b03b219242978b6081ab062c02584e301aa1a349c5925f126a209c46d89f90cbe1c8c5b283bb2845035694880950d3e210c39b883d076a138c02580d5153227445eb88b502de387476e8c5282df48ac32386050b42104470a40d589c60ed406a86c70d921a7c41e88450e9e1e5c3eb86830cea0acc294878d1876309c9dd840708ea03ac0b784251f520a7c5de8331219e079433d93b5116114a615987d70316267c9a889b51c9e4eec19880eb053e0794458839d047d035634f883d076a14a42b386830bc636940e68bdb1bca035462a4529846a138e1da84e30cb619643468ab5178e24d429485eb098207ea271c0950bb2138a2b3c6152552446c4cf8bfb1b19138e1da92f9089b1a7c41e869b0d06427c95493351632543455a8acf01aa2caa218c4cb0e610ed60c5827d93f2012a0c5c537076a138c29b83b5031609f46a98b9b132231f40da82d71bf638a213ec27d0a6e0ed4367899084fb14dc0c586670a6e0ed42ee8d670bc6177429b804b05f210c411783b514aa2e6c33b868d04fe1a7c6b0884303ea14743ae87370ace0844109856904b202e41f38617089a09f2218c537076a10c4271c59314a910c629b83b50316138c21889532a3e199a271c5370e824d0430483f48863025429b84310b5e0ed430a84e30d8516be37f804a89c7012c08e86e30b5d10c61da84e3012a10c2271c6c725121952218d38b076a062c6a9951f245a34ca1dac4e30b1e164c21883b48a5f27c4324443180960254271859300b633f43b9839f0861138e0c584e30dea0f3e29783ce8e0332d416b89ce8deb17a4333d34107e9138e0c584e3012a17a437a865b0d3e20f44038547066a36941fb8d8c89c7138c33387010e46012a380c5e925124e2c3808e148deb17a490a91e10d1a197a333c04b0fca12cc13f85e925120fd44e782d3189d18866fb868f1b3909fe30e827e89c717a40c593410bb20fd2179c62125d5062e0c582f300b6163c2c2859314a228bc2e38a4c85e705ec37a84e3031607940ef86150d3631f45cd899114aa35ac33b868d05ae09dc77b866725123a7465981ef1ac2181411982f289c71bd40bd818b004a17dc3708b9b14aa1a3434f88430eba1cdc66985af1ac2138c99b90ee8deb05ec0c589530c2a547c5cd8991059612ec6a546cf85a63062361cb9b132229546b58cb316161a3416c8ef68cab2c0c16c89888c13264416c8b0a89c72e6c6b0841114a9062e271818b0b1e164c1dac6cf0049062e27183b503ca062c0ef86090466039a304c5e919660fd436183350a8e1ccc421869f26221a3449143b589c6062c2f487c307ea26344a5868d0769062e27180250d761b842f88609237639c425985e907ea062c32a869e83171a340c54655907a201c2a383350d85182627180250be21aec73884e319661f0c37a44e38c12164c3b984e300b5182604a85e90e521954346869f107a201c2a383350c111956394868d009617a494492150d3e147c41e88070a8e0cd4396888507ea27d40ef865503ca08cc2d08d988e5b4a2402586bb0be2171c7388d9c8e5317a44a583f5126a0b4c5b24725866a5102391c5a10c8d1c0628f92148dff168409f41c383861dda37dc595142910a619a8428876b0ed475546f58bd20fd2378c5e9066a04ba36bc1070a791b3e2c08a9d027e33f2271ccfd0b8e2902097c681025e196c32c8e2c83ef07dc3bb44118b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b406180c51eee41ec10390850092086c032820f0066423c7f883730866087c04284c8843708b484380c31eee41042168207210a031483d83d9015a028c381870b0e1a1df438e832707f60ffc1d584fb04363e1c3d6888b210510b621f845b07471f84805421b89f6477c02483730436422466b8393887e523a193d1df045a030c1039085018a41ec7bb90871dc618bc31b863b2122423c1b988150aaa15ac98c842d1cbe4222103c0c520f6030c7bb908707b202b401a820716b201942aa87030e1a494438e83270c5e18dc40a9090864f477c8df843f2082031483d83d900b202b477194a307fe422427d857d204e01cc0c8817d242e42442a09074840f030c19880c506fe081a102c3dd04090c6627d8cd6845b08b48468503208108b68469087045a3f1c820807100b20f6c056819706321af407192250f9208641fc8f7707560ec41db80c72112421483d80430c76423c1bb821a86330c641ed83a31eee031c83d825320ea0c9c3e687cb24423d1c91f9089063e0ec4a478393089e409c8d5900a864f02b405183f907fe0c8c1d583b10c5e423c193908887470f6c05680a304321f341fc83ab07620edc844907721090c661ed80ad21220c6483d80c71eee0e8c2dcd089076217341fc43a3a1220c6483d80c71eee410402c83a30b721ebc2e6c2190f9916e618c907b018e3ddc1ed80ad0146183c0aa908504321f342b6c3f9075641da1d1cf77208201c4071870323510c66038805904b218dc35e9040845b421c02c908d018a41ec820822d211201dc18c909104b218dc35e4319a11a422403b9041032e031483d80c31eee01641d1907504a616e418c86bc8747092475843198aaa18bc849422da082065c062907b00b20f6c056822d0e061c3492891df0e3a485c1d183f9151e41d418c83ab240e4242116d041032e031483d805907b602b4051822d07f20ffc1918a8f075618bc8479091064e41d490b85cd24420e8a193d2070c4e15b419345cda082030c7bb859f800e1eda1d1c0c520f62a3c84883db015a0ffc31780c31eee1e542aa9092845b41040618f77015a15fc062907b01460964129909120ea173c2cf83a3005608b22cfc0c520f6094c83a825921220214875457f80a61f343e4925101c60004032457b89ca3fc22adc12d201515062e791c90c1a15ac878421b864a086a274d1e702663fc2272c16302ce39b481344a78f921d2405c8509037e09dc93a446587b202ec1fc87cd2442494467344418d764f245dd440184e230321d7c1e704e90e2e15a838b00950e4695e854086bb318c04b42db8b4e2eec31f8840858b3c2ca6740fb8b4e03ea13ec27d05b50abe7588a8a850342f485b84432175087e2a7835c843349448d4420b80ea20da102c63507f505ce3a69203221a10fc27741379dca2cea06ec01f01ba00ac09b82030d7605cc68c938f1d164c3404b41738ce619ac35d84e90afe0aba09bc01f01ba05cc09b801f01ba00ac10184010416081410f420b803e037401581370b02080c20086730cd6082c8f492d1072211042538775058a15ec2ad82810f0e0864577420b826e007c06e846504162902102c5810ce619ac0f7857a826f173400f80dd026e0b241c7859f171a007c06e802b040a10042728d16843f2d4450581f5180103763f8806f0146466c06e4137826e33fc07c897b043e0eba09bc66b0d9a1694354838f026e1aaa2e6c6bb0aef012c01243af82ba1b3435d83af1d7e15dc037859921e1038655f80e0851f041c2e6828e8c131b7488245ef8bce4eb2206c693081917462cf922688d7165423545cd8cfa45f21f3c3e7195e28941388adc8b5f1a7c3448d168007000c032420d9f1e420c10690be8b3702dc03445778b4e17e4279864e8653016403b83df2449035e06b8329119115a636986128acf1a94792441385aa4cfa1eac4d128163e5c20983d48a5f0a5c01241b3836636fa229c5e308a50f2e758881284530d342938a69256217fc4b18813014608a41e5804723d50de624783788a57117422f81d082ab0edc89781548a530f5c1d687b287cb47d48ef844f07ca50d48fc44fd89fa09dc1388ad489fb2c5c1378c8889c70b3c181444d81420a32208c4111412324a218c6dd221d1096341868514b90876265821c882309dc50f440d8b361aaa1f3c3e704de461a1f3c9e104e62a221e8c4d3081907a64bd8af504de21720f0c1e103d23c0a07dc35101f6154a0f4c1e911410f3e8e78d8109f10f2635d85f328550eee10b9112876b179c76693ac8737189472c90b2869f0e1c15243378d722b3a189c49f00950c0e34184c309a90b066b683351b4d087e0a58c0683a7133c1e441c99a6e317a0cdc1650ba105666ee8fa9139d04062688101269219e40cd41138d76044a044c089069e469a073c0a90c59022e2f1852a810702cc0418297004a07241ce808b09a6077c084818c81070a5c01283030106160409f8cf681070c0c14b80250bea1aec0598e3b0a6e039c14b80b3004a0c0c0b6869b0bea134c35d85372782021c89180ff03a61c5c91b81591516187c320938b010602ac0c381a9043e122c18982c126461132189c2f120e20ccc870421f8d76087a043c4d3010e4a2a181c0b310da02cc18183130a22134c29b80ff030e06a42f743138606126c0b7426184c213f2181c297004a17d435d80b30d36) (q (ReplayFast.packedGroup 6 0x421c231908f07ca29ac3f184790f9216543d74071832e02fc1ed8017211613fc04e9085000204947bb8053014e1ebc1fc862f075648447e38071006246a40ba870305f2081c07140a7832e02fc3e687cf0afe494437c91a900d20a1c7e382690409027600b908b0252423427f83db2082027480581251eee53543b5870d02c61c7405187b2813b0f6c27f8445013a02fc38887210f9e1d441fc80a70fa104a68208331002e003c094900b024a0df2094c1510252409c06c926c825306e400b908b0a1244447e380bf2372054405181291eee06043e683f907ba42448db824e8303005c0c0908a849f420c17f8205a47641ea0dcc01721161d340c0d22102e7524484341518326005c845816310061d2c92088091f8e05fc0b990268253044400b80610281005e00b9086814f058c0514017a08204a4805819302663ddc02980bf001e122c08393231dbe0f643f0844f0896423400b804d06e6029c813807301a21c4c39f922502fa41ec0c08fc70062059c3d1807f077251e40a88e9905aa0a920bec00102fa095c848882f2105060607f923a81a33ddc0008ee324a246a40348fc71f0e093c0dc40a7a11e3ddc029857d035242240539251235201a47e38f8702fe48ea053c3d900021f3419480ab07de4244102820b04b20eac1d8907520f63ad47e340178252402c82081331eee1f84227908d07b202fc007848b08da000476f8ee1210a0dfc01a94d506362d642c087030e0a1c3492891f524821c740538fc7002e409c0bf81810afa467c1518044802f1f8422584510326014c05f807301a2174c00b82930a461bbc30887812a6a0aaa112d30f237d034e05f850307ca1d243e8400f801e4102051c001075601141db8fc6801f003c094900b210e003c0998f770146421401a80b700ca1c0c06983e504a5081e136828d20f5034e00780a3210a041c250813320823ddc069862f006a02dc032870d0e3a081c3d7908c81a7028c842800f020e04cc7bb8035208202dc094900b094210fc236932301d60194381870523ea1bcc90587a10026034c01f8537232e0cf41d584270e8a21148818142807f16d4921908e801f041c00794392115003e01f84ef0146421421f8225001d00fe34d8001211a0d6c177803f1eed0bbe845908d087e028c84280352082140474d87b68147028c84590410a123412051c10701464104094900b02663ddc25090870fc2113c129d4ff211908b62fc85a5260a123436d83ef081a4ef2051d087087e028c0998f7702520e8c82040a3887e421c845822d1eee028c1d5904107b220943e6922124a2167c1b540a3a10e041c0009437064a4224051948f1f8e1ed4908817f0df241040b190270322200a116c04d000201ba112c001007d086e0928f7683b746a4386871d03b6110c8469041104a0ec4a4d908883b70b1c0518707211211dc062c4ff0187526c84640a39dce46a2050c22f0c89021605a950500fd01d61db871a800302847e380c31eee031483d8001211a4104056807520ea0924042407580a6065c28183db00ea094c8f892170d7a1be492881bf04ee166a042c1db01090286000908d2082065c28183db015a028c1fc87cf0df206ec10d8ff12082028427240a3876e028c842421b80024234820850307b602b401b81710436421405193e700fd028e05183ab076241dc84441db83b6089210dc3b727ce202208dc059210d0006000818281af0ec41929088801f3ddca6a870323be46fc843400181ae466c8209083087e02b40ca811b1eee031c83d830f04ae0004845845b210e003c805400182363ddc063907b05fe095c0ca80011f8e142403883972452227208dc19500023f1c038843f015a014c0188207211614240ba87b70e061c248fa82fd0df20b8c88892730236409c0b18219946a402a000c0ad018603147bb907b20820bfc0ca820721160bbc0ba8001064d081e216908682eb142445187b6810b021406bc3d9210d021610d81751f8e081c8428049010a422c10c8f7720821424062907b045a02b477180d70f6e541c386862f0c6e18ec38e9091211e0fe440a83ab1d8615aa06bc21b087e081c842904104323ddc1168ee300663fc484387e12016117c22e80d6864f014c0ca89ff094d086e0c1822c840f05d47e38207045905d60ba9040841f0f5c844417584323ddc018822d0f6e1c14920821b210a083c0ba421b84323ddc01887b70e0a490405083b71012479c2bd4219a10e030c7e38085211608b410c9085041e0f6482080c31f8e021484588250f9a1f2c910924123ce3fc410d800706d60c66223821f824a402a10dc0c31f8e05d48204219a082030c7e383b7104a1f3491087a92922522480581251fe102161169087010a3f1c10c821b210a0edc82080c720f60c64848821f08110c6602c83d9076e0c6484180ad24ae060c27d843f07f244b48df4319a082031c83d807113fe1c3c274421b810a3f1c116820f043202147e39087045a028c0508ee3043641041ec80ad19ae13ec1fc821f8f964904274421b86ea010c22c84570cfe152c40d847d09e908660429087045a41047e38f7707b211b40568ee1043210b438987cd014e421418c83f9041f0eac1d88177a97a42220bac0ad0142479c2bd807e814f46a438286f30e06477c01883d9076e213446091bf23ce0fec053817502ee179c0524085845a) (ReplayFast.packedGroup 6 0x10c078872f0e3e52f4846844309fe11da021c06900ea004c192807f0756010c20d835f06ee02c484780bd0c6a4f1c84840bda10e0f6405a80071fe200dc11d40b187560314845407fa10e01a484580b5000e3fc401b807f0e321c7403cc825208101d603480b5000e3fc401b9089076201fc389872b01e2001c7f88037211642241d880b500fe1c6438e83d707f211bc8b5908680d301a47bb80b5000e3fc401b807925ba000a034c013016a001c7f8804306ea4104096900b00ea422419280bd00d202c205ec193006e20743de83ab23d902c605180b509f6140c84683eb0afa409c21e80071fe200dc000807f029e21ec8414075816a00dc1d891b300fd004e84288090e261cac4268f77000e3fc401b8013211603bc0038ff1019a156a009c8090e261cac05a84230fda004c03a40a3816a001c7f880370146422c05890850846202403a871300260bea058c0a3211618bc0038ff1006e421c1ec8085076242241929041015f0f640038ff1006e02141d89089075602d428492010f9e1be40dd81970185028e843862f000e3fc401b83d9014642141db80848147028c00083752a01028e31780071fe200dc7bb884d210a46a400b870d07560ec438e9089014652f484640a38f5e4102038c0010782484419280f5245d01a621f806906ea421c0388f7680d3028c7bb848100d1028e843843f00e301c4805845b0063423482080071fe205c4281803080e31f8482040699cbe3f1c192908707b210fc0038ff100860d7c1d58069211641048f392af104901a60038ff1025a410480591e7032601c4387404d817a1122022c443089e156c845403f89e60d9a01cc0071fe206b40d4900b2082409c0b287d0806b53547358528800f001c843400f806a1eda003c007025200e400780011dc601140268fc7233e01a480581250312079c218837d007d01a601c800f0252422c0039085088e01a46798225204e0364936851680d304a48458447022201347e38007210a003c23184ed201e08948134045800200e40228fc7009b04a48458007210a00e400784fb07b2028c05a811907f23ddc3e681252442524480540078252003c0039087009a42241df8510809b00e40008007078a3f1c0078129211613ec1ef831f009a3ddc092900b088e41041b581930162038c3da83cd02ce455437c90272a1246e473682e3034e420a026c3df0072000400383c51f8e46a4386871d0205001e8438129211600e400083d9009a1f343e49251000e42240348fc723523ddc092900b2082111c0c9807080d30f04022404da10e02bc034812907b2013400784fb01a63ddc05d83f9075650dc1b2854f0705034e843812921160f6400784fb024a402c76c90410a32111c0d08193017e480437080710e9246e413680d280d304a484583d9007200041929089000e1f340818f772a020cfc820921100d22092081c00f09f602ec099806907f1001e094908b0072003c27d922124a2523c2218319211a3ddc8d49041000e3f1a057d08702520f6401c800f09f600040a08029064a093484492111f8e02d41d880af07f23ddc3e6810324420e4a0a0c41b210e04a48458039001e13ec0008ee30282040c7bb80bb02a21f34928876101a246a423d8fc70d3601142a7834b0dda16d20a8c0bb0252422c1ec800f09f604cc1fc8fc70756076a081c41b210e04a484583d9001e13ec18c8cf308ee0ddc1a587e3211e477ca47836f21124f1c08141418836421c094908b07b2003c27d843f08ee1f8c3b091df0f9a523c844851107d6526c85283ab1f8e02d41fc40afa3521c3438e87090df202bc01c800f09f60fe41ed908d24da409c8889040826700e40008045001e13ec05d809c8253003c0998f7709f63b8c843812907b202ec08c9085086605041d5846507f215543e6925101a246a47e383c70996153c72985b08283046484280bb0072003c27d8001242250dc7e383250b7104a624d800e823300e400784fb0146535473587b28073003c27d816300723f1c0bf9041204e06440949085017e06ec3a6925129aa04647bb412980723f1c820817f204e06440398163001e13ec05f81bb0e9a1d44928871d210e01641ec87f702323ddc2cd809d07fe09ac298907a8233421c1ec9041001e13ec0b180bf02660464845409d87560f0410783f88073003c0b184fb0072421404e8f77208200c605791a900621c2484686f917ed0276820800f013a04cc845816309f6421c1ec8119843e038e0c987d1088e01c43a44039807202760589040807302748058163076e00e400b821a813b058c04e8715101102760b1800f09f61be43e89040802f46a4057884a801f005c845800f0a124102034c3b11f8d003e04e9085002e422c0079041017e01a41bb8125210e423c805844707b2064c03887490f9246e4900832305f218bc069d24520f501c68ef91f506d6004c08c4069a08201c4846809d210a005c8458f7701fe001c7e38031028206b42724007817e00048cf804507560f04844807707ae0fe43e687cb24a23d1c3db8069000e0e5491d82491e7641ec4178327210500c605f803123521c14920807f1d320eac0bb4071802e422c038816301a6402c0928f772082038c221908681c7523437c82c7210d034e0388163210e034c8204071a082005c04e9085001e01c4845900b088a13fc26b814106ee))) (q (ReplayFast.packedGroup 6 0x68a009c00706ea0d3408f806d24ba525c338811f0aa2105c009829d01d2079c0d4922f1152052415440158a662a02003c00700270104008c029004e22da007ca530b1635a2003c48b000d002653386291751001e420919914e64dc408f91b1233a079c31282b30512009470d850b1cb242041cd4001a08200040048197008602fc2818fc7002e421400783ab2422058c0dd80070e99003e0218fc7001e0044029841c802300240099089002a0074003d0870026422418f9251244202fc0038ff1022a0044a308f76803b010c7e38017210a01240048503017e065c009908900021d343e681bb037e45040b1826d011a092c83d4017801e010c7e380090a06004c84480350839003e84380431f8e002428180bf032e004c8448001063e007484280172116110c08a87b524421be43e6800f100500760099089063e002428180bf07c20eb401a83f91eee1f3400892210229005e0218fc70012140c05f819700020dd41b980d10e9a1f3400781ba80230114004c01321120f5c0049091002e42340038001119e06b409e40098012010c7e340098012421400e908304ca005c845908700b20654009908900ee000405f85091f821fdc38e800f82c602749084009802e422c0099089000e3fc4211800f00aa002480583ad0026422418e80071fe200ec19c87ab00ce03c40b18165146a409a007c0172116007484180bf0026422403b819504ca003c7bb831d000e3fc4211803b244a4b841f1872b0f5248d43a4833907560ecc7e3803d148e49940b1822f009a1fb483d80111d6a0ff483a400f80a602dc8f9800e803b005c845908d002642240038ff10002010c05f85091f8e20bc848801d1eee00cc01a87b72a0e421438686370e3a41ec04e8530803b005c84580132112001c7f89087003a42141d68031006d007600b908b000242344179091210e004c844831f003e423c1bb801c806f0eb4a44401f8c6a007c744401d8086007200fd2210f9a480200ec7f11f8d005e0038ff1211a00747bb8033016e0194386871d0e0602648fa9251003e004c844908707be016403b80431f8e012400b900b019a064c08b82fd006e06a40d7902721060b9c1b84017a11a007c0218fc70092005c84380071fe200747bb8033016e0194381870d0e3a49440d6803703223a1c8134037802642241ef831f23be0db402c807700020bf40be80ab20f60fbc848820b0c1e41d403483fa803b007c00e80012a01007e00b84ef210a004c844908707be001c7f884fb017e0eb401a83f91eee1f2c3e792410df2479c7e394cd02c604b43e8900a802f421c0099089000e005c7f8401da10e004c84480071fe2126c2778017887e116ca4780752015004e0038ff12082005c0098fc6802f421c82080071fe200dc842806f204e01cc067819102ca01c400b8039003e000405581af2106099412e8257212241ec2e78247003a089a00bc00700de005c1e1818680e30f6402c80bf007601f2037c039003e00040d480aa8073005c01b908507b2410405f83ab211a01c40cb850303760fe40b187cd014e48840378f76803f005c1ec9041017e0eac0038ff107d6423403881970a0606ec1fc816302ca1f2481383e50431005e82080071fe2000405f801701520fac8468071032e140c0dd816302ca023c813801b02b5005e8208037210a005c0038ff1003e00e421f845b210e402c1ec882300eb455ca324039a10e007c00b80391eee499403a850f0a1a044c9d7407580723ddc932822f148e058c01e83d900b2007c82080bf000e3fc42be902700e6033c0c884f1074a06bc841885920ea173c75a909120f6099431b904a8073007c82080071fe200e427d857d0f4e409a01cc037210a535438486f9003e410405f803909f1007e82080bf000242340cb850300e206ec0b1801f011d01c68438037210a1d3492894d51eee4884846806f808a46fa034c3ab1d69005e00b80691f8e0f0484283ab2116001c7f8908729121ea43e68078803f007c1d0401780d23f1c0238037210a01a47e38001011e058c82080071fe2422c00b9027019e06443b4403780d201c47e34017800e005c84681a9006e058c9fa4037a11601a47e38017211a0fac8529085000e3fc48d5900b019a1fb439391df02e500c63d487cd1049005e8458387000e3fc427f80172082065c05f81bb0e9a1d243a892030ec21c742a4900b034a1ebc01b811b006100de00080aa802f01a47e38387002e422c27f83db02c6291c1d583c1210a01bc1fc87cd244200da037c0691f8e058c0608204802f3ddc05d801680d3001c7f880132081010e0038ff1002705c40094017a11642240038ff11eee00cc02984ff07b60194a8387030e12477c3838031002e421401bd18d210d00c63fa91df07b613fc84480071fe20fb48439091088618d4a5a8561022a11dc23c860f0d3e138419084210f7645ba00bd08b09fe3ddc1ed80071fe200cc032870d0e3a15b2009c0431eee004c0038ff1006e005c1d583b121120c94a4d80308087004c02780071fe2010c066900b019e409c0d280a3006e00042e0908f00de0dd4820908b0a1201a431a863b212241ec110908901420a2a034c0130002013c0038ff100de421c1ec83752116410401b80af01ae0212021c0071fe200dc0218f7725ba46a2021c01300d2422c03a80071fe200dc843807f0756) (q (ReplayFast.packedGroup 6 0x1ab4338829f00ba04d40838d9c80bb1b7c09a8ecf1b861b7c09a86b10b02009c02585ab0b52017403b4081866a195c04640778096101470c8e071bee178c03b880d0e8a023415f8d6080ef151c8da83351c2a29bc6b0405d88de12f473f87db0faa1f5c39987eb0ffa386470385e30a8e46d42a183351c2a19846b080a510c20562013c6df0d5a19c494c40138b66004c29786be8027004c679805d011e02040058283004e016c34081e70c7a02c41428077135634fc6e5885c816318cc32e40138102002c047828300ba009c2389417002611c44cf82d903ce1412047c403016e017404080b1011e176c35a868b00ba02ec46b40b780ba02da05dc04b004e016c62e82d7255102de04080b119e5023e02e808100160c1404780b183ce23c2047c0810016377c02e80270506023c238899d03ce2c5c16c8012811f002c4d48d3d00161a040f38a9d16422174133865d0821017602e80818b66261a03bd2a90d162c8a02ec46d00ed009e2d9805d004e020467280250dca27e418b40818a5e009c02e846d010201dc60a40818a5e009c02e846d010201dc470408180ba11b40c484b700b60204747869e8103020425b805d0d8a20f440c86bf1f764ac41c38d9d06223d12040c4b7004e017423680771b21009e076802700ba11b4040868b011e02c40188331020e516a058c885016225da047c4bb011e221467d80b1820e0de2047c05b0d164a42040c0270d8a016c05b851f135612ec2e59116804f11b401380b1010226844d284b901fa051a040c0b1098e12ec69a80fd1b51009e013805d08da11c405d84c70976023c2cb87f91a4e27e4958800b0b3a02046bd860b1afd023e0478aed03aa281205dc0bb12de26bc0ea8992817712e405d85970ff225fc4fc92b10016167404089990c16267205dc08f0b860754524408f81fa2472013c05d110a02dc238808f0976270c013899a811f33ec6ea8d7d011e23c205bc9a7097636aa058c9ab098a35da02ec8ed0fde4c8c058932327823b449bd8dd100ba0cc40188dce816312fc25a847319e64f0469a40af918649f2055ca411a4209c49db40a787165312051c6830fb902862598518813b066c72840998bd21c92049c4b9103d023e1a881e0811b130c214408589a214e2006c623001901fe02d825080fb1a0c26a40798d72136203bc4cd085d01d625b81ca80e707ac255407189860d62037c6bb01ba4a02036c2b70691005e3eb8797002d01a62ef8eea80cf1a7c41e88430ece1bf43c18309247101961a18f2480b303e475882da80ab465400f40538b4e4efa027c6df06260ae2024c2b7051d01162fc80fa803b0d44234400b80a6002c02a80248017002c2d280491a45002e0058491008a12740298487009217e4027866d0aa601540128d3112763784198846d01f2079c1318b4500390156024804a809f013c8e1800b0922011402485f900aa154c8af804f2722397404b80ca809f17e402a8045001612440248e5d1c7e121c0278059012e19fc14d8139008a17e42a9915f0dc2079c3298857024501662fc80550aa60114005849100923a841af8e5d1c7e121c027835d0cfe44fc4184055809219cc02585f90a4a014c37081e70ca61b646d685728017002c288404f809e01242fc86e109e6194a027c04900a617e42cc82a109e60d8a024c00b0a2d007672d8da68017079c029801d001617e437083cf0092166402780e70c9d013e0ff864e8093002c00e83cf00a90076036800b030620bc37092948017002c0c78064801701a40298045275e01bc005801d1b5a13b427585f90dc24ef4024810b0126019c9d7854f05ea157c6b68eb721b90076275804500a64ebc037800b0dc217e402493bd0216024c2d3802500b1002e34b934f0a4a166427680450bf21b844548653018e0074794804f1dfa4c9c005404f809e14949c880e080df13ac27680530bf21b842df806f1aea0d8a037c4eb09da02aa034c60500ce4c140348d2280db01a4025406780ce01a62fc85a7033d019e0298576808b14540229339056e08b2022c23d0a2a132c02985f90dc20e640f3923b008a194a029c6e1043a014a02cc067147d014e02985571482016437080530bf216946a485570d7638ec0f3804b11064c242c0806715ee25f42d7883f0d02115466984c70bda19a2033c45519a22bd44bd8c6900f609bc73281e880cb155c025405980a601562fc927080a7014c3218eb32909014e02985270bf2154c9e3819e80a7149c2fc8eb30ac501361048f8e8093169424240458bf6153c2cc93e9008e1052021ccbf1c0206d44ea404181fe13347cd88c6800f078c00388ad070100f65cd83f717b500e621a81df021d00de0db80c1060d00d69d78f4a80670cc4234403180b63a9a013c12b06ae17fc2678491020a093444a83d3011a4b6c0e9401f83ea000200ec599269e19ac1ae86a5007d005e20385ba802b4654000401380b6234a007c3d902a9001e0078343000e0da2007c48b06f5001e9b8919914e6001c1a6854b0aa2004c00e8015087e047c036925d297a09843128a91002e1894012919903ce0a24917800e802f04c400b40159c36009408f925d297a0982007ce59003e003c00a9081076213ec7ef82eb1f99007e7fe90e91ff241b47f24017802e000200ec04100230acc0084015802a003c1fb83b117b24c1c54d4017a92a) (ReplayFast.packedGroup 6 0x46548e782f501c6290415b820c81c701f43ba40e18b4a17e436d865281bb012c2d3864681b318c42f685e71ad5035ea0480979be2025c59940d1a96e0bb44168ae6816302c402540cf83ca077c45b40cd99623fdc64540bba326222a043d3f30a7901261ce8228803701240838e668023006c00840518db64c6a022c1b50ab900de53b8bbf005e379c68082b71d4a033a018c49f003d00be2e5802f1a0200c401b8dd6806300bc6e986811a02079c59580311bca01449b98de300b6178434f883d29ba26d40228d83128230ea028cd010b4e079c293884114d23ac431f403183ce2cac0f1802f1ba629dc680827108d618141fb8d4b2562377402885591bc500be53b85cb006237940438c9f04ee3bd441e8767005e079c05d8b2b1bc6437c61d402f810e29dc0188de50b2a327c13b85cb1dea210c3ae821500c21a6c6808dd7005e3aac6c18331091e07641c240bb810e327c53b80311bca16542e581e700ce2caa043c0cd177d00c60058dd70d3634040188c9f005e06f46c1403180160a5c6eb402f805e379c0418d4b0bd20cd405d92891b5e34046ee839f1bc6172c018407d8b564c5a03cc2b7002900be20d802f1bce01e4041933c80f301f403c8d4a80fb37940178de70b1e178c19a80d1025d01e601780831bcd00be84f8de514ee178c03c8de3005e26d416b8a93105234049e68607056e3a946ee402f9bca29dc2c880791bc6147c13b807d0bc6106c04393230dba30ec3488b2b221e0e44017880f0ea60852043cde514ee164403c8de301a24b7a03cc07d00f226d40438d0081a30b3c61d40878bea070404388b880f3379453b85e30d06131461d8079177d01f66f28d4b265603444da82d71a0229dc2c8909f07ee01f4a078dd281a3340417c80d701a22caa06bcde514ee164413b8d4b066a20ac1fb8dd320d246440fc40d1993e29dc137822f05120adc1788c3b177e0b7485340c78bce06d4a6e80c6819f01546ee40cd94ee033c6f3838b019a07d46ee40cf81a2033c06ac2b30029034e13892c12129033e14b8dd703c61a3402592b101e6033a068c2971bae1a340258a7703de07d46ee92b114e6033e6d78c3b03ce2cac6a585ed03c607ac53b86b905a24a6c6e9823300164cf477b8de4819b0ad41c58014819701dc065803901c9032e0a58077012a041c2af82f1086a13bc81b40c78f3247ba062c2d10769030e341927e817f0c4c00f40b782de00de05b80bf006e020c14b8c7d052e02ec64540bf852e02dc041852f0166025c05f810115b502fe05984d1006e02dc14b8097017e030c56c4037852e00dc05b80830a5e02cc04b8ad718de04046468c7f14421a3a061cd651bb102de04b80b701862cca05bc0b30a5e02dc0418101018a02cc05b80970d4205146ec8b2a818b00dc06180971645030e05b80bf8a5e020c08080b2817b0b3c87b94710eda1e4a05bc037010602dc2c980bd039229148ea883d0fae020c2c993230d0215d405f82cf0dd614fc8b08a42817f020c2c98a0c817b163c2c9858526461a042f480bd0176363440b883d017e395c37540bf859e283a05eca570bd24c8c297869b0d020cd405e8a11059e1b2c4378759139a11d46e490f7264a36ca05ec6b9186102ee345827908e238da05bc037016e4c8c041868124be1a7c41e87d70176072405e86b9059a2e6c6998d3f22c2101428940bd8106306205dc5e9025e4aa419a8e56816f020c167925f0d3e20f405d80a38132309a01bc52f006e028c05b80bf017a0e7c0618bc717520a545ed40c38bd214dc34687730d3e20f406182cf0e4a309a061c5370ee61a3499185e90186395c95440c3a64617a419a812f0b1e073433140bf8bd24a2205ec0b7010614dc67e818a816f18e405940a3816645dc01b852f052e32a4645868f0b0a163c65a839f197900de14b808318fa02cc31c80b70a5e16dc0418097264602f49c58b9b1ac237bc41e883b108e1dfc3ad8c190f121ae416782dd28e2385c87b80a3006e07dc18040bd8a5e0e7c0418677017a14bc1cf9323010621c484f82cb173502f604180bb859e306205bc0831aa5025e04180b30a6e025c08684d1045e0d1a052c10d092a0f5204bc22f0a5e025c15780a4812f0a5c04b8083016e0b54654829718fa163c3478c8a816f163c99185eb07e9029614b93230bd6020c052928917560fd2052c5eb05aa4a2429b8ca3190a31d4447868e812f0a5c99185eb045e2a742c9808307ea0b548808ca70d1e31e2047c077059102362c1836080ef103c03b949c805700ac2fb85350446017a03bc0770682103c7d3808d03a200b408f8466811b45dc046811f01ee4d64154925c811b0d042078fa711cd01de23f88270da2439435d9369012e0af417b405f8b7a4cb42b1405d8a3a161c06a401f856a007a013c4171201007e36f86b1003e16ac025401f80be1b7c358804b0b5201dc02e80271d9e007c5468eaf101a1d1404a808e803f04d48ca805d011a007c5e3408d8dbe1ac402585a9026a465402e808d0dbe04d403b805d004e3b3c757880d00aa1d145d98e7f012a2ea2047ca75150639fc533408d979a007c546407780ee1b7c358804b0b52383a03bc09500ba147436f86ad00ee009c343808d00be37fa046c68317b631546d286b90522224203bc05d0dbe04d47678bb1232a007c54e405f8a22172402f405d8dbe)))) (q (q (ReplayFast.packedGroup 6 0x1a04954868d284624d434c8b9a8157033406492a88147181c235409d83ce01ee01080a3139202740108b3b1c1602ac077840f01461e2c340803701f64c246ad8d0d00f60e3402283a71faa11fc14e8179087103ee05580f581aa0112078c4bb006d03be022801301de02ac04e80a31a1a00843c5805b01aa1d045f79309006e0e9c7058b3b1be2356c2478fe081df02ac04e80a3004202544a340ab813a028c010842b015600843c5805b055a028c01087f8815702740108136813b028c02d8021139202740778d97098a011405580131b7e1a2c34e883d0fae53e4075849b004a0acc0088169013d02ae051809d004a008402284830eaa00440f29199046202ac0e38e0681df028c04e8039008902762d9805b004237c46cb84750d4621143a7883d0f2e1f5c02289c9006e4eec04e8dbf004a122c159801120be057c81840a3804a0084051808301ce382c7078021179a425441e879704fa37c4022803701de365c06a91771ab604146df40ef80422f3484a883d002e0fdc6ad40e784ea0b82051c0e70049020e04180a301c72f9402240b79142124a051c021151a286c05b890303ce028c16889ea8147079c30d80a309f64c8c53389eb08ea00cc2f085e70bda2a6454e844114a902de0108163016e226416981e7142902de0108a8d0146186c05b8a9d14ce11d40b184fb264600cc02281e7018e08aa05bca6700422a340518475016e18bc27d93230066179407192b1008900ce166803310dd02de54a80a30d12162405b8bfa81c7008452581e708c102de0108a8d0bce079c4f540b3818e0112058c0250d360162051c021151a028c012804503ce149c541800b145a281c34680f10b0211a480e810e8147011404181e703d6078c54180998022125c15983f2810700845464061801602c2023c4b304f64c8a010c0470106008404c80610a5d02660108045269202ca030c02b191d0086023852f016e02cc35d921d10e2008405980470a5e02dc35d921d010635ac0108083052e02645b48061143902662f18021008e14bc2db8083045e2e6c346869f107a20ec42388070f121dfc3ad8c191d0602f2010c2970146008426180e30de20b3c07780990d3d008605180b3008e14bc05b86bb243a21c414b8c8b059e1a0407d883f0041028e05980470a5e02dc35d921d0a6e03d45aa8c250146283a07ac0e301321a7c3468b648133026441e40e38166011c29780b70d7648744384021804200da04dc4cb073a026a00bc4b508ea005a066c68d15690296268810d068d022e0718036808f02cc05b852f0d7614dc041804501fe126c1de8b5f24ca04ec02381ed0a561442030c5930a6e1a340418045052e14bc05b80b3099a1cc434f883d108e201c3ad8061014a04742a3808b02160cd419580cd01ea0c02085c95b09fa0c04645408ba29a0cd472140618b261a3404180b70166133429787310d3e20f440386770a8e03fc29b85930d1a020c0228297016e02cc266852f0e621a7c41e88070bee042c42186fd0eba1e5c24d91fd031a05148c28037235604ec030821303ea022c2de85630c0a0e1c5de8677019a4f346d2408b8a6e146c296808b0a85028e84a883d016602dc022808318320444051810b891e042a088c43b0b1e1bea087c34300bd03a605980e880ab015470d410b821a502c4a883d4820b00dc0d991f6820732fc4ea8a9f0d0600dc7fd84bb0206132c3988e210bc6157c760410393aa00dc65f804318ae052c2838bdc8203370c5368a450606295a07eced10089017e2f9852700bd03ee332869e81ef2a9c4948b3d172503d61378277160d03c654e806713d503be3468b7881d300bc5e6405f9d62017a073c6e305c9035608393c4818f169c2fc8a6925620d3452d8527094a15a4718402f816632c4059802f151a29f4624402f81660094063858101aa272407387730a5a2a2c30e88a51be200bc0da88731b7e52a4a1340e7816627240a98025018e03542c080e70ee62a2c30e8217048a545c624864b21ee1cc43c4928d1be1039e05989c91ab6131c0a9802501aa1a0459d82e901ce1d5c0a686ca81cf01ec0cc824104e6085c5458e0e81ab02cc70340c78d1a02cc34f88470eb6031c0a995170601031e34680b30d3e20f43c48025151a381c13b8e0f1516085c87b8c48815715545e68a8d014f07d406a4079861a1372036c2e90dd5011603c804500da1b7415b849d0d5a1a4c68b406d809631ac07780450d261744073806d1a1e1a0c5208b8d1a4209dc2f194d1181101b6053804508aa013c03681e71a424c8c6718af70d0a303c74f40a79a0a0be4077804508aa25f40748d0f009e079c0538d2115ee02ac06382b71e0d03a60da80e909822904022869308aa03c4061d1370eb6030a073c0e7264503c62e88d2081df01e468b40ed8d0617ac20940e985ae03a203cc55514822e340fa8079008903a60258c6a81cf006c022c045009631ac1678c08808b348c2bb8045059103962f783091d1901f62ca8066808b012c6358d231482079c0728d21001603e403e8599008901f60f3804b027e01f2072ca410b2a079c57b8b8d0d1a019a071c6b709761baa070c581203a28f203ecc6b1482013c07c87c300fa002c022caf704de345c9d380e1108e24d40228bc681c30d1495f93a680fb348c027c07d0b4a013a03ec0e103ce1694500807d09e6) (q (ReplayFast.packedGroup 6 0x1aec0418e071c1e2f3462485f114fa0b4465893a70dc60f4441e885b0051007600e80258012008459d401d810609c400480050106008470380251799002600180050026020c34d852700b20f2c1c3801d09a603d40b680e100c600dc41e879703c604240c38145177a002458c8da501a62ea200ec00301fa0074001801300560f2401682d1188600bc1fb8c18805f000c00982d10d36016462a402d8d36000c00980591696000c009802b0792027200ec003002600ac1e493230d360164002801d00c6210c37e883d0ece020c01680e5066e03641f4402d803a1a6c001801300b200149c580d904be4aa200ec69b0006004c015805907920014041858d0b2a28f44468a7f003a29ec6268d9b1be617b425f86b905a200ca015c003000a004c05885270be6078c06f402980421a0460a806c802f00a40398d0c801b09bc5bb4003801a079c002938b008a004c041801700062f4c49a8b79156a16349d3826f00ce20f44238bdb0ece1d6c00580c7033203da001c017001a079c002938b0026020c001800b01a2009465a8b4100fa3862012c58d03ea4b049d34003801a079c00b87c3000a004c8ca81e303d6149c9c580450b6e020c0108047016e00942c681f5274e0004421829d0eba084410980d1017218bc72680c70b4e3cf47788fcb00064aa438282390772175a012c7c3000a020c65a89cf168237dc56f84e6802f004c00681eb0be6011400b801111d5005e00681e303d6079c0228099001a078c0f581e70026011400280830d02011c00882b3005a01cc00a804901b200dc03186b7107a20fc00b81f5126a2f1ca6e8ab4802f02ac70c400d800a020c0108bcd1c0e029c0174005802600940228017001a171c002802b01d20a641f9402b804a005c022800d000a19f4266803b0ca246ac0938040800b00940098021008a00342e38017000a047429686bb005600d49a68019029a30542c082ad0c021f1201ac045001a005c0028035005500ee00b8005008a003401ac49b077900ae0128021000a03a42fe8005004a004c022800d0b8e005c08e87730042053421582ac803314b435d838923ca2afc1218570801b001400b802500260abc01a8096800b005c0128021008a004c041869b01aa00ac00680792a2220f442187970dfa00ec0028605212e006201dd323070e00dc0d983f0801b003428b8044801b004c015800d09f206a4009802514de03a407f91fc805700940108045002614b400b86bb0d2e0e7c01584cb0906009c76c951705e203a414483e7214e14442b7829d23f900ae00b8025008a0354015802101ad00ae00985f5002e1a5c0128021008a218c302839f0106544442186fd00331dcc02d4017804a008402280130d76020c02f801901aa0a9c0158c49179a37c46cb9095107a1e5c01d8037002e1e440a589c880771e5c3eb8475075616dc010803709b6005c76293bb139200ec0a5833a80570094010804500be004c13f8e0e8033004c0128021008a017c13f852d0056080c01e92d90c0a47942c08e0f179a356c994868d03ca3a740b5826705320fdc00c8df0807b00dc01280210026011402f827f029a020c2578e0f1892356c6df87731dea4ca425c840b055a0b4c4e4827d0079017e0328013004a008402286ff0056080c034951700be0084257822f0aaa16dc2bc85810d3e211c3ad883b0efe20f43c480211c1e312465880bd179901a601280212a2e004c29692d900bf181402f4065804a004c02286bb0d3603a481a80650dfe1b9a032c5f70112026c0ab405f810600847078c4919621dcc99482cf061500d6010803480b72cec2f78e0e807b20f43cb8021006e06cc2568387212e37c401acd5b07ee383a012c0130be601140f392b100ca017a009c025012a01ec0f3801300f6009401e805b008a078c95889f5006a3c943698316806b0044456401380f600f401a805b008a236400992b126464dcc904807e80b71ad403d803d00d2176c022805b11b2004a02dc07b007a016c01a80452562024499182cd05a2027658583f71665024662183f7008a4ac460c40698d6a01a401a932300b60244a1180b2812301ec01e8525006a0114534920911b24c8c02d8013059901a601e8035264601ec02d804503c603cc00986a3107a1f5c03482d116962c646088b2280d331546138c11186100f601a9323004a01ec02d9373007a024404e80691a260332048c03d006a009403d808303ce4e2c0348091168e028c5a54091a6e64e2c991805b0122314c16880b3a2f24aa2048d38b2646178405183e905a23152034c0450166070c534403da6e600d4991802500f6016c0419195007a011406e85a71f624574064806901b617841f482d116ca07ac0fa809120f208dc7e540dba6464dcc9c58c5300b60b444b44069a6e6016c5a39323159e2c2c2ef83e90a42018c41d877f107a206401b806905763ecc55a40c996824dcc991805b0192033668383e88193284c6ae403da6e64c8c02d868100c620f453186eb03ce00f462182d1166500f69c58d07007a028c0d88b46807b38743018c5509be00f2055cb411e1e273a051c0a301b500d601a804513f2009201ac07b03ce02ac266807b004a1b9401a80cd019215341ae86d8819b133419682b0819302ac03d802500b60e3ca15855106fe0112055c03717da176403d920926e6002c02d80830156) (ReplayFast.packedGroup 6 0x5c0018009006e26f40ae80908013002404c8683002601a403d805f00a9002e0088013002e002403480990d0601ec001800b05e201bc4de8054802f004400b800900fe01cc04e805f001201a404c868300ca449a00bc0090079004e0088025000a00d4004803d01321a0c84f885d04de0102008c0f50005002e02f8009812a000a003c00317ca035404280a48007002c0018013008200242c085910132005c025801100c2126c00340178082000c004858b0112002c025859101324ac405b4009802e000c009800b0096002400c88d9256200d40308046803300ac02080770015002601580410026001400180990012029c04440098026026401486850082000c0028271003201e4034803305a21a44004852d07760264302801900f23a440419152802f004c00180290d0a0104002801900d203140194013808200a400980350006079c04c85910c5e0124005809f0102101c01b40138086004c03c8033004a00a403482d3002e008401b40178016004c012804b070e27e401680370052002c019804b00f201d407582b3019e0a7c19f823e80270ebc00540038076004c005804b046a005c00181e303d622da001c0410076004c00e800310aa002a001c02f000600aa017c02f0016466402582f3111608d400b80e7062a3ac454583a900b640ac850909d095200da017c00b0096122c01782bd10a900be031800a803b05ec00540138566002e005803b0052004c012801d007900860a580b8803b0b5c03c80690baa1e6402f92a70081004e019803d0056014c0179323059e017c00580ff23fa05140ee87890f320c0401084c3002602c400e402f85e2017c005809300f200bc07f807900b2079c5274059859e4aac051405385e2017c0058079003221b4017c06705120b1200cc08d0051002e01980370016079c527807900be006404e807f005602cc01240198016079c527802f007a4c8c03c801900d20b3c374925501fe061c0a281dd005500be178921d10da53f4037400b807a021c036802f0996002c3708a4f000a0104137802900d201e4353808d00f900be002805300b200f49918079005200bc0204053a64600f40368079000a00a4020868504de014c5458037042e1adc889405380820014991803d010e01b40448053013201a402e405380521a1400280791776014c012808b0f31014e5dd80530082026c95d408d896e00da043c08700820014012803500521a1401e826f00d22172043c04100f200d401e80050052130c1378685010e026401e806900be03b2043c00500d201b4043807d80b6444a03cc07d00f217b4002407980f200d2043c52701f23ac40e78e4d278e521203ec079006a01ee2f481e7013101e603c807d046a01ec04c85dd001221b404b407d80f602642f5800480f701ec00485e1019501e603c803a80f701e401d8053008901e62f1809903ce18bc05a40778566000a021c685005100fe00d8043007e023a021c03f008646bc0838086807f041c00d80431dfa392c03d803f0a9e1b5a01fc481020e38f436a8043007e04ec083811f03f9018e37181fa80872f94083804300f2168405e4043803611fc8c180770086025403e4043803611fc8c1809d0132022428e80d500ee018c02181c5006e0cc435b8436808711fc8c1801b0132022428e80d500ee018c207809500860cc4a4e40438a8a203c3ad8041000a00f402192ba80f3041c057847f006e1adc00d840f2816027472383311c9201dc06a8079012a01f405e8099011a022205ec47f1c7a1b447238353081e333c77f40af88fe38f4368801b081e391c1a98e491dfa16b495b8eff0d2e048408f84f503ae02ba049c019012617a406680988127134c01a4019896600dc268803d00321adc0148041000a00be342805f0825006602f80c7006e1adc26884b3003200a40328e928033134c01a84b3018e133401b86b709a2079c52786690fb21ba43f58099017a03240168029008a080404985a1005e006400440c9806e134401484070d0a13342698035018e1adc25980c90132033402f8041007a104c06540cd8bda032e0f38004819300a4342803d005a17a41aa850100be1efa063c033059e00f205ec089018e02f402040c7806600dc0208089004a00f40a5886b005502f62c384d309a200cc01a80690052138c01e40b9896e447205bc02d07ee00d2024c03b008f0fdc0164021808e012413b8020816b00142f3803a813f012c075849b013e0acc17b81ab027902ce0a580a2810317a404040b1859e1db2055c68308a5029e2c58400801f02d400740a38d723ed204ec0f10049026e025804280ab00b401e853b0049000e00180548133000c70840978006040a048c0030195010e00180428113000c70d408380060b0203fc003083d01f6001826280f7000c0a1407980061062039c00304b501b600182c280d3000c7fd40678006142a032c00325fd018e0018b3880bf000c2af405b80061fea02cc0031bc101260018c7a808f000c6b4404180062a7a01ec003197d00ee0018e20806b000c6b640338006315a017c0031b9900b60018e008057000c5ee40298006369a012c00313a900860018a52803b000c53240138006368a004c0031c3d00165a680038006079c0418021000a381c9d3883b0efe31245e681f51f66005415995168007007401280210012053400180050026))) (q (ReplayFast.packedGroup 5 0x8bc84d83dd273a3d3485e40138016011400680071bee000c2448011800a2422007c00b152a003602280030aaa46540008005001a45c42e2800f22fe2054a41400f800600348b882f10aaa0034007919500020014a41400f80063c8c36685c5091245c434a843f232a000402b8005294e18ac054919307da42ec85c90bd214e4acc27f80c104aa009c0ce8161205900360018555000a003c008801f26420034315919307de0a02006c011001e000c00f8555232a000400280072906486c05d800c801f000c2aa800f093e000c0028007003e4c843158db923260fbc009400f8006003c24f80030aaa46540008005000e007c05d9482802742f427f90ba8023127c001400f800615548ca8001000e43646dc849f0002008c280905b0aca4192006c0010046436422290188017000c752804480130bc405f8002800b000c05f93cf000a00240228003009e079c2d48ea5051246547c340098006006c8a68005009e4f3c0038333008a079c98185a90012127c1449029232a11bc000806b21a500260018693081a1b4c2b340058eea000ca8b93cf000e0ccc00285a30b5654640059029007e4c8c00a81f500122d945bc8bdb0d720b3c28480c28013000c2d19519232a12242d580090006168ca8c93cf002a07d424485ab0019002e00180050b4654642d593cf000e0ccc00d849f229a11bc8ca800103ea002c006d0a916f209dc5ed400b800654648ca849f0013529c011400580061abc81480070666001400d849f229a11bc8694005800600147529518800f000c004913b232246542d484992642001c0bd93cf2a32545c00081f5001a0a24a8a8b4f00163c245ed80030dba0284055400d800605ec0038009232254649e79195000207d489d85a92a2e147478e90290dba126435686710cd61604887829f01d600e48a6840500e22e6a005c27100190026003817b0ee9001e0228037000605ec73d800906ee16a402886090ce239d42c086930cda19bc24e801b1e3a1adc00384250022002c258800f0a22135c36080cf02020cbc205834e801f12c400884250d6e23a435989eb05be240c52a80d10331002e99c8002800f000c73d800906ee001c3048693232a19c473a86dd09f6000485b90b5057e291c7e883b7001e07d45cd4009800639ec2d480510c1219c473a86930036002400980370022002a009c6c10005004625b84bb11e9002e35b8a9d151a02ac54a40098006001c0bd80510c121a4c8ca849d1e3a0004026844d0ded001e0bd82f0800b545c2c393ce8007000c0718007000a000c00484d103be323c0c28044800f002411780450e2e001a004c033002200d4012800b0026) (q (ReplayFast.packedGroup 1 0x42000c00300160034009800f232a000402b8045000e2f0c0f881f30062001c6f98005194609dc85394a7089a128c1468289048a430427b80ad20ae) (ReplayFast.packedGroup 0 0x3056e0024001804500a2000c0228001093e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40977 : (runProg 6 (evenMask 217) (s40977,get4 s40977 0) p40977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h36 h40 h63 h64 h69 h76 h80 h82 h84 h87 h90 h91 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s40977 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7189 u80 80),(R u1 Z4 1)⟩,⟨Z943,(R (R Z5098 u84 84) u91 91),Z943,Z943⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z5527 u36 36) u93 93),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u126 Z2816 126),(R (R Z5852 u63 63) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,Z4218,Z7587,Z270⟩,⟨Z1223,(R Z5176 u84 84),Z1223,Z1223⟩,⟨(R u76 Z2272 76),Z5610,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6128,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4918 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5262,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2461,(R (R (R (R Z5686 u36 36) u63 63) u109 109) u127 127),Z2461,Z2461⟩,⟨Z3339,Z6484,Z3339,Z3339⟩⟩,⟨⟨Z685,Z5003,Z685,Z685⟩,⟨(R Z1868 u99 99),(R (R (R Z5446 u36 36) u91 91) u109 109),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2666,(R Z5766 u109 109),Z2666,Z2666⟩,⟨Z3574,Z6817,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,(R Z7294 u80 80),(R u65 Z25 65)⟩,⟨Z1049,(R Z5118 u84 84),Z1049,Z1049⟩,⟨Z2149,(R Z5545 u93 93),Z2149,Z2149⟩,⟨Z2857,(R (R Z5872 u63 63) u127 127),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4466 u63 63) u127 127),(R Z7649 u28 28),(R u71 Z320 71)⟩,⟨Z1352,(R (R Z5208 u91 91) u93 93),Z1352,Z1352⟩,⟨Z2289,Z5632,Z2289,Z2289⟩,⟨(R (R Z3094 u28 28) u64 64),Z6220,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4936 u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u1 Z1674 1),Z5282,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R (R (R Z5706 u36 36) u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3386,(R Z6565 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R Z5021 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5466 u91 91),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2698,(R (R Z5785 u63 63) u127 127),Z2698,Z2698⟩,⟨Z3619,Z6884,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3861,(R (R Z7413 u28 28) u80 80),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1101 u18 18),(R (R (R (R Z5137 u36 36) u63 63) u84 84) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2193,(R Z5569 u93 93),Z2193,Z2193⟩,⟨Z2909,Z5988,Z2909,Z2909⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4595,(R Z7740 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1458,(R (R Z5227 u93 93) u109 109),Z1458,Z1458⟩,⟨(R u62 Z2364 62),(R Z5653 u36 36),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3183 62),Z6292,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4971 u93 93) u109 109),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1740,(R (R Z5306 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2581,(R Z5725 u109 109),Z2581,Z2581⟩,⟨Z3446,Z6664,Z3446,Z3446⟩⟩,⟨⟨Z811,Z5042,Z811,Z811⟩,⟨Z1957,(R Z5488 u91 91),Z1957,Z1957⟩,⟨Z2732,Z5808,Z2732,Z2732⟩,⟨Z3671,(R Z6922 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z141,(R Z4066 u93 93),(R (R Z7450 u28 28) u80 80),Z141⟩,⟨(R u7 Z1146 7),(R Z5153 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2236 u99 99),(R Z5591 u36 36),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u57 Z2942 57),Z6052,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4718 u63 63) u127 127),Z7792,(R u65 Z427 65)⟩,⟨Z1556,Z5243,Z1556,Z1556⟩,⟨(R Z2422 u63 63),(R Z5670 u36 36),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨(R u126 Z3304 126),(R Z6411 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4987,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1761,(R (R Z5427 u91 91) u93 93),Z1761,Z1761⟩,⟨Z2630,(R (R Z5746 u63 63) u127 127),Z2630,Z2630⟩,⟨Z3517,Z6751,Z3517,Z3517⟩⟩,⟨⟨(R u82 Z897 82),(R Z5067 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u7 Z1992 7),(R Z5510 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),(R Z5833 u109 109),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3719,Z7023,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3778,Z7216,(R u1 Z9 1)⟩,⟨Z976,(R (R Z5102 u84 84) u93 93),Z976,Z976⟩,⟨(R u57 Z2093 57),(R (R (R (R Z5531 u36 36) u63 63) u93 93) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2828,Z5857,Z2828,Z2828⟩⟩,⟨⟨Z292,(R (R Z4251 u63 63) u127 127),(R Z7591 u28 28),Z292⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5180 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2276,Z5614,Z2276,Z2276⟩,⟨(R u57 Z3020 57),Z6156,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4924,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1637,Z5266,Z1637,Z1637⟩,⟨(R u40 Z2472 40),(R Z5694 u36 36),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3355,(R Z6495 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5007,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1876,(R (R Z5451 u36 36) u91 91),Z1876,Z1876⟩,⟨Z2671,Z5770,Z2671,Z2671⟩,⟨Z3591,(R Z6832 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7323,(R u65 Z32 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5123 u84 84),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2161,(R (R Z5551 u93 93) u109 109),Z2161,Z2161⟩,⟨(R (R Z2875 u87 87) u127 127),Z5910,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4518,(R Z7693 u28 28),(R u71 Z331 71)⟩,⟨Z1361,(R Z5212 u91 91),Z1361,Z1361⟩,⟨Z2310,(R (R Z5637 u63 63) u127 127),Z2310,Z2310⟩,⟨(R Z3118 u122 122),(R Z6236 u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4955 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1695 65),(R Z5289 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z5710,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3413,Z6580,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),Z5026,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1923 u69 69) u109 109),(R (R (R Z5472 u63 63) u91 91) u127 127),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2706,(R Z5790 u109 109),Z2706,Z2706⟩,⟨Z3635,Z6889,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7420 u80 80),(R u65 Z68 65)⟩,⟨(R u82 Z1108 82),(R Z5141 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2200,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2200,Z2200⟩,⟨(R Z2925 u104 104),(R Z6004 u99 99),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4610,(R (R Z7751 u28 28) u99 99),(R (R Z386 u80 80) u104 104)⟩,⟨Z1469,(R Z5231 u93 93),Z1469,Z1469⟩,⟨(R u126 Z2386 126),(R Z5657 u36 36),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 Z3193 62),(R (R Z6312 u28 28) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z606,(R Z4975 u93 93),Z606,Z606⟩,⟨Z1746,Z5310,Z1746,Z1746⟩,⟨(R u82 Z2590 82),(R Z5730 u109 109),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3469,Z6708,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5046 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1971 u104 104),(R Z5495 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2741,Z5814,Z2741,Z2741⟩,⟨Z3689,Z6963,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4098,(R Z7458 u80 80),(R (R Z166 u12 12) u36 36)⟩,⟨Z1187,(R (R Z5157 u84 84) u109 109),Z1187,Z1187⟩,⟨(R Z2240 u99 99),(R Z5596 u36 36),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u57 Z2948 57),(R Z6063 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z436,(R Z4904 u84 84),(R Z7832 u99 99),Z436⟩,⟨Z1574,(R Z5247 u36 36),Z1574,Z1574⟩,⟨(R Z2427 u63 63),(R Z5674 u36 36),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3317,(R Z6424 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z655,(R Z4991 u36 36),Z655,Z655⟩,⟨Z1782,(R Z5432 u91 91),Z1782,Z1782⟩,⟨Z2637,Z5750,Z2637,Z2637⟩,⟨Z3524,(R Z6764 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u82 Z909 82),(R Z5071 u84 84),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u7 Z1997 7),(R Z5514 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),Z5838,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3732,(R Z7058 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,Z7240,(R u1 Z15 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z5106 u84 84) u93 93),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u121 Z2117 121),(R Z5535 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2837,(R (R Z5862 u63 63) u127 127),Z2837,Z2837⟩⟩,⟨⟨(R Z296 u69 69),(R Z4350 u91 91),(R Z7596 u28 28),(R Z296 u69 69)⟩,⟨(R u57 Z1248 57),(R Z5184 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2281 76),Z5621,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3034 57),(R Z6176 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z4928,Z493,Z493⟩,⟨(R Z1654 u94 94),Z5270,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5698 u36 36),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3373,Z6512,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5011 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1888,(R (R Z5456 u91 91) u109 109),Z1888,Z1888⟩,⟨Z2679,Z5775,Z2679,Z2679⟩,⟨Z3609,(R Z6840 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7358 u28 28),(R u1 Z36 1)⟩,⟨Z1078,(R (R Z5128 u36 36) u84 84),Z1078,Z1078⟩,⟨Z2173,(R (R (R Z5558 u63 63) u93 93) u127 127),Z2173,Z2173⟩,⟨(R u40 Z2881 40),Z5942,(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨(R u7 Z336 7),Z4546,Z7727,(R u7 Z336 7)⟩,⟨Z1367,(R Z5218 u91 91),Z1367,Z1367⟩,⟨Z2320,(R (R Z5642 u63 63) u127 127),Z2320,Z2320⟩,⟨(R Z3123 u122 122),(R Z6256 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4959 u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1712,Z5295,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z5715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3422,Z6600,Z3422,Z3422⟩⟩,⟨⟨(R Z754 u80 80),(R Z5032 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u40 Z1928 40),(R Z5478 u91 91),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2716 u84 84),Z5796,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3644,Z6893,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R (R Z7434 u28 28) u80 80),Z88⟩,⟨(R Z1126 u94 94),(R Z5145 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2209,(R Z5581 u93 93),Z2209,Z2209⟩,⟨(R Z2929 u104 104),Z6024,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7763 u28 28),(R u1 Z398 1)⟩,⟨(R u62 Z1509 62),(R Z5235 u36 36),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),(R Z5661 u36 36),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3198 126),(R Z6336 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,(R Z4979 u36 36),Z621,Z621⟩,⟨Z1752,(R (R (R Z5419 u36 36) u91 91) u93 93),Z1752,Z1752⟩,⟨(R u82 Z2605 82),Z5735,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3475,Z6715,Z3475,Z3475⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5053 u63 63) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1975,(R Z5500 u91 91),Z1975,Z1975⟩,⟨Z2766,(R Z5819 u109 109),Z2766,Z2766⟩,⟨Z3694,(R Z6992 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4146 u84 84),(R Z7484 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1195,(R Z5161 u84 84),Z1195,Z1195⟩,⟨Z2245,Z5601,Z2245,Z2245⟩,⟨(R u121 Z2957 121),Z6080,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4909 u36 36) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),(R Z5254 u36 36),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127)⟩,⟨(R Z2449 u109 109),(R Z5678 u36 36),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3321,Z6443,Z3321,Z3321⟩⟩,⟨⟨Z663,(R Z4995 u36 36),Z663,Z663⟩,⟨Z1791,(R Z5437 u91 91),Z1791,Z1791⟩,⟨Z2652,Z5757,Z2652,Z2652⟩,⟨Z3531,(R (R Z6783 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z919,(R (R (R Z5090 u36 36) u84 84) u91 91),Z919,Z919⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5518 u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z2800 126),(R (R Z5842 u63 63) u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3738,(R Z7097 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R (R Z7250 u28 28) u99 99),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z5112 u84 84) u93 93),Z1032,Z1032⟩,⟨(R Z2131 u109 109),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2850 u63 63),(R (R Z5867 u63 63) u127 127),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4386 u93 93),Z7628,(R u7 Z309 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2285,(R Z5626 u109 109),Z2285,Z2285⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6196 u28 28),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4932,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1659,(R (R Z5276 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z5702 u36 36),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3380,(R Z6536 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),Z5016,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1898,(R Z5461 u91 91),Z1898,Z1898⟩,⟨Z2693,Z5779,Z2693,Z2693⟩,⟨Z3615,(R Z6847 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7368,(R u1 Z42 1)⟩,⟨Z1092,(R (R Z5133 u36 36) u84 84),Z1092,Z1092⟩,⟨(R Z2186 u122 122),(R (R Z5563 u93 93) u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u40 Z2894 40),Z5968,(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨(R u7 Z340 7),Z4582,(R Z7735 u28 28),(R u7 Z340 7)⟩,⟨(R u76 Z1439 76),(R (R Z5223 u36 36) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2356 62),(R (R Z5649 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6272,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4967 u36 36) u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1734 u36 36),Z5301,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2561,Z5719,Z2561,Z2561⟩,⟨Z3430,(R Z6632 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R Z779 u12 12),Z5037,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u40 Z1940 40),(R (R Z5483 u91 91) u109 109),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2723,(R (R Z5801 u63 63) u127 127),Z2723,Z2723⟩,⟨Z3651,Z6898,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R (R Z7445 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5149 u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2221,(R Z5587 u36 36),Z2221,Z2221⟩,⟨(R u57 Z2938 57),Z6032,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4683,(R Z7767 u28 28),(R u65 Z418 65)⟩,⟨(R u62 Z1520 62),(R Z5239 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2402,(R Z5665 u36 36),Z2402,Z2402⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6404,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z4983 u109 109),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1756,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1756,Z1756⟩,⟨Z2620,Z5741,Z2620,Z2620⟩,⟨Z3503,Z6723,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5059 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5506 u91 91),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2772,(R Z5828 u109 109),Z2772,Z2772⟩,⟨Z3710,(R Z6998 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z247,(R Z4182 u84 84),Z7576,Z247⟩,⟨Z1203,(R Z5172 u84 84),Z1203,Z1203⟩,⟨(R (R Z2267 u12 12) u36 36),Z5605,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z2961 121),Z6108,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4914 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1606,Z5258,Z1606,Z1606⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5682 u36 36) u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3328,Z6460,Z3328,Z3328⟩⟩,⟨⟨Z675,(R Z4999 u36 36),Z675,Z675⟩,⟨Z1864,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1864,Z1864⟩,⟨(R Z2662 u99 99),(R Z5761 u109 109),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3547,Z6810,Z3547,Z3547⟩⟩,⟨⟨Z938,(R (R (R Z5094 u84 84) u91 91) u109 109),Z938,Z938⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R Z5522 u36 36) u93 93),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u126 Z2809 126),Z5847,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3756,Z7172,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7191 u80 80),(R u1 Z5 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5099 u84 84) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2083,(R (R Z5528 u36 36) u93 93),Z2083,Z2083⟩,⟨(R u126 Z2818 126),Z5854,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,Z4242,(R Z7588 u28 28),Z288⟩,⟨Z1224,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1224,Z1224⟩,⟨Z2273,Z5611,Z2273,Z2273⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6136,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5263,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u40 Z2463 40),(R Z5691 u36 36),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3351,Z6488,Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z5004 u109 109),Z696,Z696⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5447 u36 36) u91 91),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2667,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2667,Z2667⟩,⟨Z3575,(R Z6819 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R (R Z7297 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z1056,(R Z5120 u84 84),Z1056,Z1056⟩,⟨Z2151,(R Z5547 u93 93),Z2151,Z2151⟩,⟨Z2863,Z5890,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4467 u63 63) u127 127),(R Z7650 u28 28),(R u71 Z322 71)⟩,⟨Z1355,(R Z5209 u91 91),Z1355,Z1355⟩,⟨Z2299,Z5633,Z2299,Z2299⟩,⟨(R (R Z3097 u28 28) u64 64),Z6224,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4952 u91 91) u93 93),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u1 Z1675 1),(R (R Z5284 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2522 57),(R (R (R Z5707 u36 36) u63 63) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3388,(R Z6568 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),Z5022,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1920 u69 69),(R Z5467 u91 91),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2700,Z5786,Z2700,Z2700⟩,⟨Z3620,Z6885,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R Z7415 u80 80),(R u65 Z65 65)⟩,⟨(R Z1102 u18 18),(R Z5138 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2194,(R (R (R Z5571 u63 63) u93 93) u127 127),Z2194,Z2194⟩,⟨Z2911,(R Z5992 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z361 71),Z4598,(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨Z1459,(R Z5228 u93 93),Z1459,Z1459⟩,⟨(R u62 Z2365 62),(R Z5654 u36 36),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3190 62),(R Z6300 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4972 u93 93),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1741,Z5307,Z1741,Z1741⟩,⟨(R Z2582 u18 18),(R Z5726 u109 109),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3452,Z6668,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z823 1),Z5043,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,(R Z5489 u91 91),Z1959,Z1959⟩,⟨Z2735,(R (R Z5810 u63 63) u127 127),Z2735,Z2735⟩,⟨Z3672,(R Z6933 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4078,(R (R Z7451 u28 28) u80 80),(R Z162 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5154 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2237 u99 99),(R Z5592 u36 36),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u57 Z2943 57),Z6056,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4722,Z7794,(R u65 Z428 65)⟩,⟨Z1558,Z5244,Z1558,Z1558⟩,⟨Z2423,(R (R (R Z5671 u36 36) u63 63) u127 127),Z2423,Z2423⟩,⟨(R u126 Z3305 126),(R Z6412 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z652,Z4988,Z652,Z652⟩,⟨Z1762,(R (R Z5428 u91 91) u93 93),Z1762,Z1762⟩,⟨Z2631,Z5747,Z2631,Z2631⟩,⟨Z3519,Z6753,Z3519,Z3519⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5068 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u7 Z1993 7),(R Z5511 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2783 62),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3725,Z7026,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R Z7217 u28 28),(R u1 Z12 1)⟩,⟨Z977,(R (R (R Z5103 u36 36) u84 84) u93 93),Z977,Z977⟩,⟨(R u57 Z2095 57),(R Z5532 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2829,(R (R Z5859 u63 63) u127 127),Z2829,Z2829⟩⟩,⟨⟨Z293,(R Z4319 u91 91),(R Z7593 u28 28),Z293⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5181 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u76 Z2277 76),(R (R Z5616 u63 63) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z3021 57),Z6160,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,(R Z4925 u36 36),Z484,Z484⟩,⟨Z1641,(R (R Z5267 u63 63) u127 127),Z1641,Z1641⟩,⟨(R Z2477 u64 64),(R Z5695 u36 36),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3357,Z6497,Z3357,Z3357⟩⟩,⟨⟨(R Z703 u94 94),Z5008,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1877,(R (R Z5452 u36 36) u91 91),Z1877,Z1877⟩,⟨Z2673,Z5771,Z2673,Z2673⟩,⟨Z3593,Z6833,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R Z7333 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5125 u84 84),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2162,(R Z5552 u93 93),Z2162,Z2162⟩,⟨(R (R Z2876 u87 87) u127 127),Z5918,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4522 u109 109),(R Z7694 u28 28),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R Z1363 u28 28),(R (R Z5214 u91 91) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z5638,Z2313,Z2313⟩,⟨(R Z3119 u122 122),Z6244,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4956 u91 91),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1703 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z5711,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3415,Z6588,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5028 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,(R (R Z5473 u91 91) u109 109),Z1924,Z1924⟩,⟨Z2709,(R Z5792 u109 109),Z2709,Z2709⟩,⟨Z3637,Z6890,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3868,(R Z7421 u80 80),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1114 82),(R Z5142 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2204,(R Z5577 u93 93),Z2204,Z2204⟩,⟨Z2926,Z6008,Z2926,Z2926⟩⟩,⟨⟨Z387,Z4614,(R (R Z7752 u28 28) u99 99),Z387⟩,⟨Z1470,(R Z5232 u93 93),Z1470,Z1470⟩,⟨(R u126 Z2388 126),(R Z5658 u36 36),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6316 u80 80),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z609,(R Z4976 u93 93),Z609,Z609⟩,⟨Z1749,(R (R Z5311 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u82 Z2596 82),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3470,Z6712,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z830 1),Z5047,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1972 u104 104),(R Z5496 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2744,(R (R Z5815 u63 63) u127 127),Z2744,Z2744⟩,⟨Z3690,Z6969,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4114,(R Z7459 u80 80),(R u76 Z182 76)⟩,⟨Z1189,(R Z5158 u84 84),Z1189,Z1189⟩,⟨(R Z2241 u99 99),(R (R (R Z5597 u36 36) u63 63) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z2954 121),(R Z6064 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z440,(R (R Z4906 u84 84) u91 91),Z7842,Z440⟩,⟨(R Z1577 u63 63),(R Z5248 u36 36),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2432,(R Z5675 u36 36),Z2432,Z2432⟩,⟨Z3318,Z6428,Z3318,Z3318⟩⟩,⟨⟨Z656,(R Z4992 u36 36),Z656,Z656⟩,⟨(R Z1787 u36 36),(R Z5433 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2640,(R (R Z5751 u63 63) u127 127),Z2640,Z2640⟩,⟨Z3525,Z6766,Z3525,Z3525⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u71 Z2018 71),(R Z5515 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2790 62),Z5839,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3733,(R Z7069 u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z7241 u99 99),(R u1 Z16 1)⟩,⟨(R (R Z994 u18 18) u28 28),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u121 Z2119 121),(R Z5536 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2838,Z5863,Z2838,Z2838⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4365 u63 63) u91 91) u127 127),(R Z7612 u99 99),(R Z297 u69 69)⟩,⟨(R u57 Z1250 57),(R Z5185 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2282,Z5622,Z2282,Z2282⟩,⟨(R u121 Z3046 121),Z6184,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z509,(R Z4929 u109 109),Z509,Z509⟩,⟨(R (R Z1655 u80 80) u94 94),Z5271,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2503 u80 80),(R Z5699 u36 36),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3375,Z6520,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R Z5013 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,(R Z5457 u91 91),Z1893,Z1893⟩,⟨Z2681,Z5776,Z2681,Z2681⟩,⟨Z3610,(R (R Z6841 u28 28) u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R Z7359 u28 28),(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5129 u36 36) u84 84),Z1079,Z1079⟩,⟨Z2177,(R (R Z5559 u93 93) u109 109),Z2177,Z2177⟩,⟨Z2882,Z5956,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4550 u63 63) u127 127),Z7732,(R u7 Z337 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5219 u91 91),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2348,Z5643,Z2348,Z2348⟩,⟨Z3124,Z6260,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z587 76),(R Z4960 u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1720,(R (R Z5297 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u121 Z2550 121),(R (R Z5716 u63 63) u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3425,(R Z6604 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z768,(R Z5033 u109 109),Z768,Z768⟩,⟨Z1931,(R (R (R Z5480 u63 63) u91 91) u127 127),Z1931,Z1931⟩,⟨(R Z2717 u84 84),Z5797,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3645,(R Z6894 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R (R Z7437 u80 80) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5146 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R (R (R Z5583 u63 63) u93 93) u127 127),Z2210,Z2210⟩,⟨(R Z2930 u104 104),Z6028,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4670 u63 63) u127 127),(R Z7764 u28 28),(R u1 Z402 1)⟩,⟨(R u62 Z1510 62),Z5236,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),(R (R (R Z5662 u36 36) u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3201 126),(R Z6340 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z623,Z4980,Z623,Z623⟩,⟨Z1753,(R (R Z5420 u91 91) u93 93),Z1753,Z1753⟩,⟨(R Z2607 u122 122),(R (R Z5737 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3498,(R Z6716 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5055 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1976 u104 104),(R (R (R Z5502 u63 63) u91 91) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2767,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2767,Z2767⟩,⟨Z3696,(R Z6993 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4154 u84 84),(R Z7488 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z5162 u84 84),Z1197,Z1197⟩,⟨Z2248,Z5602,Z2248,Z2248⟩,⟨(R u121 Z2958 121),Z6092,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4910 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5255 u36 36),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R (R Z5679 u36 36) u63 63) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3322,Z6448,Z3322,Z3322⟩⟩,⟨⟨Z664,(R Z4996 u36 36),Z664,Z664⟩,⟨Z1858,(R Z5438 u91 91),Z1858,Z1858⟩,⟨Z2657,Z5758,Z2657,Z2657⟩,⟨Z3534,Z6806,Z3534,Z3534⟩⟩,⟨⟨Z922,(R (R Z5091 u84 84) u91 91),Z922,Z922⟩,⟨(R u40 Z2032 40),(R Z5519 u93 93),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u126 Z2803 126),Z5844,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3739,(R Z7121 u99 99),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z7253 u28 28),(R u65 Z21 65)⟩,⟨Z1044,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1044,Z1044⟩,⟨Z2136,(R Z5542 u93 93),Z2136,Z2136⟩,⟨(R Z2851 u63 63),(R (R Z5868 u63 63) u127 127),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4417 u63 63) u93 93) u127 127),(R Z7643 u28 28),(R u7 Z315 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5190 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u76 Z2286 76),(R Z5627 u109 109),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3071,Z6200,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u12 12),Z4933,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1663 1),Z5278,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z5703 u36 36),Z2507,Z2507⟩,⟨Z3382,(R (R Z6544 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),Z5017,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1900,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1900,Z1900⟩,⟨Z2694,Z5780,Z2694,Z2694⟩,⟨Z3616,Z6854,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7397,(R u1 Z44 1)⟩,⟨(R Z1097 u18 18),(R (R Z5134 u36 36) u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R Z2187 u122 122),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u40 Z2897 40),(R Z5972 u80 80),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4586 u63 63) u127 127),(R Z7737 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1449,(R Z5224 u93 93),Z1449,Z1449⟩,⟨(R u62 Z2358 62),Z5650,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6280,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4968 u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1735 u36 36),(R (R Z5302 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2563,Z5721,Z2563,Z2563⟩,⟨Z3441,(R Z6644 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z780 u12 12),Z5038,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1943,(R (R Z5484 u91 91) u109 109),Z1943,Z1943⟩,⟨Z2726,Z5804,Z2726,Z2726⟩,⟨Z3663,Z6899,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5150 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,(R Z5588 u36 36),Z2222,Z2222⟩,⟨(R u57 Z2939 57),Z6036,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4690 u63 63) u127 127),(R Z7768 u28 28),(R u65 Z421 65)⟩,⟨Z1553,Z5240,Z1553,Z1553⟩,⟨Z2403,(R Z5666 u36 36),Z2403,Z2403⟩,⟨(R u126 Z3301 126),Z6407,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4984,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1758,(R (R Z5424 u91 91) u93 93),Z1758,Z1758⟩,⟨Z2623,(R (R Z5742 u63 63) u127 127),Z2623,Z2623⟩,⟨Z3505,Z6725,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R Z5060 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 Z2774 62),(R Z5829 u109 109),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3712,Z7003,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7578 u28 28),Z267⟩,⟨Z1205,(R Z5173 u84 84),Z1205,Z1205⟩,⟨(R (R Z2268 u12 12) u36 36),Z5606,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u121 Z2962 121),(R Z6112 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4915 u84 84),Z473,Z473⟩,⟨Z1608,Z5259,Z1608,Z1608⟩,⟨Z2454,(R (R Z5683 u36 36) u109 109),Z2454,Z2454⟩,⟨Z3333,Z6464,Z3333,Z3333⟩⟩,⟨⟨Z676,(R Z5000 u36 36),Z676,Z676⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5443 u36 36) u91 91),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R Z2663 u99 99),(R Z5763 u109 109),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3548,(R Z6811 u99 99),Z3548,Z3548⟩⟩,⟨⟨Z940,(R (R Z5095 u84 84) u91 91),Z940,Z940⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z5523 u36 36) u93 93),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u126 Z2812 126),(R (R Z5849 u63 63) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3757,(R Z7173 u80 80),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R (R Z7192 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5100 u84 84) u91 91),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),(R (R Z5529 u36 36) u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z5855,Z2825,Z2825⟩⟩,⟨⟨Z289,Z4246,(R Z7589 u28 28),Z289⟩,⟨Z1228,(R Z5178 u84 84),Z1228,Z1228⟩,⟨Z2274,Z5612,Z2274,Z2274⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6144 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4922 u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5264,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2467,(R (R (R Z5692 u36 36) u63 63) u127 127),Z2467,Z2467⟩,⟨Z3352,Z6492,Z3352,Z3352⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5005,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1870 u104 104),(R (R Z5448 u36 36) u91 91),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2668,Z5768,Z2668,Z2668⟩,⟨Z3579,Z6828,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z7298 u80 80),(R u65 Z27 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5121 u84 84),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2157,(R Z5548 u93 93),Z2157,Z2157⟩,⟨(R (R Z2873 u87 87) u127 127),Z5902,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4471 u36 36),Z7654,(R u71 Z327 71)⟩,⟨Z1358,(R (R Z5210 u36 36) u91 91),Z1358,Z1358⟩,⟨Z2304,Z5634,Z2304,Z2304⟩,⟨Z3105,Z6228,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z574 76),(R Z4953 u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1692 65),(R Z5285 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z5708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3390,Z6572,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z5023,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5468 u91 91),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2703,(R (R Z5787 u63 63) u127 127),Z2703,Z2703⟩,⟨Z3632,(R Z6886 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R (R Z7416 u80 80) u99 99),(R u65 Z66 65)⟩,⟨(R u82 Z1103 82),(R Z5139 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2196,(R Z5573 u93 93),Z2196,Z2196⟩,⟨Z2917,Z5996,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z363 71),Z4602,(R Z7744 u28 28),(R u71 Z363 71)⟩,⟨Z1461,(R Z5229 u93 93),Z1461,Z1461⟩,⟨(R u62 Z2367 62),(R (R Z5655 u36 36) u109 109),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3191 62),(R Z6304 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,(R Z4973 u93 93),Z599,Z599⟩,⟨Z1743,Z5308,Z1743,Z1743⟩,⟨(R Z2585 u18 18),(R Z5728 u109 109),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3456,Z6672,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z825 1),Z5044,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1968,(R Z5491 u91 91),Z1968,Z1968⟩,⟨Z2738,Z5811,Z2738,Z2738⟩,⟨Z3675,(R (R Z6936 u28 28) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4082,(R (R Z7452 u28 28) u80 80),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2238,(R Z5594 u36 36),Z2238,Z2238⟩,⟨(R u57 Z2945 57),Z6057,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4726 u63 63) u127 127),(R Z7821 u99 99),(R u65 Z430 65)⟩,⟨Z1559,Z5245,Z1559,Z1559⟩,⟨(R Z2425 u63 63),(R (R Z5672 u36 36) u109 109),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R u126 Z3306 126),Z6416,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,Z4989,Z653,Z653⟩,⟨Z1763,(R (R (R (R Z5430 u63 63) u91 91) u93 93) u127 127),Z1763,Z1763⟩,⟨Z2632,Z5748,Z2632,Z2632⟩,⟨Z3521,(R Z6754 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5069 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u7 Z1995 7),(R Z5512 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2786 62),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3727,Z7036,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,Z7232,(R u1 Z13 1)⟩,⟨Z980,(R (R Z5104 u84 84) u93 93),Z980,Z980⟩,⟨(R u57 Z2099 57),(R Z5533 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2831,Z5860,Z2831,Z2831⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4321 u36 36) u91 91),(R Z7594 u28 28),(R Z294 u69 69)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u76 Z2278 76),Z5618,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3022 57),Z6168,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4926,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1650,Z5268,Z1650,Z1650⟩,⟨Z2481,(R Z5696 u36 36),Z2481,Z2481⟩,⟨Z3359,Z6500,Z3359,Z3359⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5009,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1879,(R (R (R (R Z5453 u36 36) u63 63) u91 91) u127 127),Z1879,Z1879⟩,⟨Z2675,(R (R Z5773 u63 63) u127 127),Z2675,Z2675⟩,⟨Z3595,Z6836,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,(R Z7353 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z2164,(R Z5553 u93 93),Z2164,Z2164⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z5926 u99 99),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z334,Z4534,(R Z7695 u28 28),Z334⟩,⟨(R Z1364 u28 28),(R Z5215 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,Z5639,Z2316,Z2316⟩,⟨(R Z3120 u122 122),Z6248,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4957 u91 91),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z5713,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3417,Z6592,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z749 71),(R Z5029 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1925 40),(R Z5474 u91 91),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2714 u84 84),(R Z5794 u109 109),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3641,(R Z6891 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7422 u80 80),(R u65 Z70 65)⟩,⟨(R u82 Z1115 82),(R Z5143 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2206,(R Z5578 u93 93),Z2206,Z2206⟩,⟨(R Z2927 u104 104),Z6016,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4618 u63 63) u127 127),(R (R Z7753 u28 28) u99 99),(R u1 Z389 1)⟩,⟨Z1472,(R Z5233 u93 93),Z1472,Z1472⟩,⟨(R u126 Z2390 126),(R Z5659 u36 36),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3195 126),(R (R Z6324 u80 80) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z615,(R Z4977 u93 93),Z615,Z615⟩,⟨Z1750,(R (R Z5312 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u82 Z2599 82),Z5732,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3471,Z6713,Z3471,Z3471⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5048,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1973 u104 104),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2758,(R (R Z5816 u63 63) u127 127),Z2758,Z2758⟩,⟨Z3691,Z6970,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4118 u63 63) u127 127),(R (R Z7472 u80 80) u99 99),(R u76 Z185 76)⟩,⟨Z1191,(R Z5159 u84 84),Z1191,Z1191⟩,⟨Z2242,Z5598,Z2242,Z2242⟩,⟨(R u121 Z2955 121),Z6068,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z458,(R (R Z4907 u84 84) u93 93),Z7849,Z458⟩,⟨(R Z1578 u63 63),(R Z5252 u36 36),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2434,(R Z5676 u36 36),Z2434,Z2434⟩,⟨Z3319,Z6436,Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4993 u36 36),Z657,Z657⟩,⟨(R Z1788 u36 36),(R Z5434 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,(R (R Z5752 u63 63) u127 127),Z2644,Z2644⟩,⟨Z3528,Z6768,Z3528,Z3528⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z5088 u84 84) u91 91) u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u71 Z2019 71),(R Z5516 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2792 62),Z5840,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3735,(R (R Z7072 u28 28) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3795,Z7244,(R u1 Z17 1)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z5109 u84 84) u93 93),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u121 Z2123 121),(R Z5537 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2848,(R (R Z5865 u63 63) u127 127),Z2848,Z2848⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4366 u63 63) u91 91) u127 127),Z7621,(R Z298 u69 69)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2283 76),(R (R Z5624 u63 63) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3047 121),Z6188,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z512,Z4930,Z512,Z512⟩,⟨(R (R Z1656 u80 80) u94 94),Z5273,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5700 u36 36),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3376,Z6524,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),Z5014,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1894,(R Z5458 u91 91),Z1894,Z1894⟩,⟨Z2684,Z5777,Z2684,Z2684⟩,⟨Z3613,(R Z6845 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,(R Z7363 u99 99),(R u1 Z39 1)⟩,⟨Z1080,(R (R (R Z5130 u36 36) u84 84) u109 109),Z1080,Z1080⟩,⟨(R Z2183 u122 122),(R (R Z5561 u93 93) u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u40 Z2884 40),Z5960,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4554,(R Z7733 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u90 Z1433 90),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2351 62),(R (R Z5646 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6264,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1729,Z5299,Z1729,Z1729⟩,⟨(R u121 Z2551 121),(R Z5717 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3427,Z6608,Z3427,Z3427⟩⟩,⟨⟨Z774,(R (R (R Z5035 u63 63) u109 109) u127 127),Z774,Z774⟩,⟨(R u40 Z1935 40),(R (R Z5481 u91 91) u109 109),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2718 u84 84),Z5798,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3647,Z6895,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R Z7441 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2212,Z2212⟩,⟨(R u57 Z2935 57),Z6029,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4681,(R Z7765 u28 28),(R u1 Z405 1)⟩,⟨(R u62 Z1515 62),Z5237,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2396 u109 109),(R Z5663 u36 36),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R u126 Z3202 126),(R Z6344 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z625,Z4981,Z625,Z625⟩,⟨Z1754,(R (R Z5421 u91 91) u93 93),Z1754,Z1754⟩,⟨Z2613,Z5739,Z2613,Z2613⟩,⟨Z3500,Z6718,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5056 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5503 u91 91),Z1977,Z1977⟩,⟨Z2770,(R Z5824 u109 109),Z2770,Z2770⟩,⟨Z3707,(R Z6995 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4166 u84 84),(R Z7568 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1199,Z1199⟩,⟨Z2254,Z5603,Z2254,Z2254⟩,⟨(R u121 Z2959 121),Z6100,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4911 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5256 u36 36),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5680 u36 36) u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3324,Z6452,Z3324,Z3324⟩⟩,⟨⟨Z666,(R Z4997 u36 36),Z666,Z666⟩,⟨Z1859,(R Z5439 u91 91),Z1859,Z1859⟩,⟨(R Z2660 u99 99),Z5759,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3545,Z6807,Z3545,Z3545⟩⟩,⟨⟨Z926,(R (R Z5092 u84 84) u91 91),Z926,Z926⟩,⟨(R u40 Z2038 40),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 Z2806 126),Z5845,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3750,(R Z7134 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R Z7255 u28 28),(R u65 Z22 65)⟩,⟨Z1046,(R Z5116 u84 84),Z1046,Z1046⟩,⟨Z2141,(R (R Z5543 u93 93) u109 109),Z2141,Z2141⟩,⟨Z2852,(R (R Z5870 u63 63) u127 127),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z317 7),(R Z4421 u36 36),(R Z7646 u28 28),(R u7 Z317 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u76 Z2287 76),(R Z5628 u109 109),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3092 u64 64),(R Z6208 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z519,Z4934,Z519,Z519⟩,⟨(R u1 Z1666 1),Z5279,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R (R (R Z5704 u36 36) u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3384,(R Z6548 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),Z5018,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1903,(R Z5464 u91 91),Z1903,Z1903⟩,⟨Z2695,(R (R Z5782 u63 63) u127 127),Z2695,Z2695⟩,⟨Z3617,Z6857,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R Z7411 u80 80),(R u65 Z62 65)⟩,⟨(R Z1098 u18 18),(R (R Z5135 u36 36) u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2188 u122 122),(R Z5566 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2900 u64 64),Z5980,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4590 u109 109),(R Z7738 u28 28),(R u7 Z342 7)⟩,⟨Z1450,(R Z5225 u93 93),Z1450,Z1450⟩,⟨(R u62 Z2360 62),(R (R Z5651 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3181 62),Z6284,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4969 u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1736 u36 36),Z5303,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2566,Z5722,Z2566,Z2566⟩,⟨Z3443,(R Z6652 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z782,Z5039,Z782,Z782⟩,⟨Z1949,(R (R Z5485 u91 91) u109 109),Z1949,Z1949⟩,⟨Z2729,Z5805,Z2729,Z2729⟩,⟨Z3665,Z6900,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3903 u84 84),(R (R Z7447 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5151 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2228,(R Z5589 u36 36),Z2228,Z2228⟩,⟨(R u57 Z2940 57),Z6040,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4706 u63 63) u127 127),Z7775,(R u65 Z422 65)⟩,⟨Z1554,Z5241,Z1554,Z1554⟩,⟨Z2406,(R Z5668 u36 36),Z2406,Z2406⟩,⟨(R u126 Z3302 126),Z6408,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4985,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1759,(R (R Z5425 u91 91) u93 93),Z1759,Z1759⟩,⟨Z2625,Z5743,Z2625,Z2625⟩,⟨Z3512,Z6748,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5061 u36 36) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 Z2777 62),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3713,Z7007,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z268,(R Z4193 u91 91),(R Z7581 u99 99),Z268⟩,⟨Z1206,(R Z5174 u84 84),Z1206,Z1206⟩,⟨Z2269,(R (R Z5607 u63 63) u127 127),Z2269,Z2269⟩,⟨(R u121 Z2963 121),Z6120,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4916 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1609,(R Z5260 u109 109),Z1609,Z1609⟩,⟨(R u40 Z2456 40),(R (R Z5684 u36 36) u109 109),(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3335,(R Z6468 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z677,(R (R (R Z5001 u36 36) u63 63) u127 127),Z677,Z677⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5444 u36 36) u91 91),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2664 u99 99),(R Z5764 u109 109),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3550,Z6812,Z3550,Z3550⟩⟩,⟨⟨Z941,(R (R Z5096 u84 84) u91 91),Z941,Z941⟩,⟨(R u40 Z2054 40),(R (R (R Z5524 u36 36) u93 93) u109 109),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u126 Z2813 126),Z5850,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3759,Z7175,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R Z7193 u80 80),(R u1 Z7 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u57 Z2089 57),(R (R Z5530 u36 36) u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2826,(R (R Z5856 u63 63) u127 127),Z2826,Z2826⟩⟩,⟨⟨Z291,(R (R Z4249 u63 63) u127 127),(R (R Z7590 u28 28) u99 99),Z291⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5179 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2275 76),Z5613,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3018,Z6148,Z3018,Z3018⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4923 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5265,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u40 Z2469 40),(R Z5693 u36 36),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3353,(R Z6493 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5006,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1871,(R (R Z5450 u36 36) u91 91),Z1871,Z1871⟩,⟨Z2670,Z5769,Z2670,Z2670⟩,⟨Z3589,(R Z6829 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R Z7322 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5122 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2159,(R (R (R Z5550 u63 63) u93 93) u127 127),Z2159,Z2159⟩,⟨(R Z2874 u87 87),Z5906,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4510 u36 36) u63 63) u127 127),(R Z7688 u28 28),(R u71 Z329 71)⟩,⟨Z1359,(R Z5211 u91 91),Z1359,Z1359⟩,⟨Z2308,Z5635,Z2308,Z2308⟩,⟨Z3117,Z6232,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4954 u36 36) u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1694 65),(R Z5288 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R Z5709 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3412,(R Z6576 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),Z5025,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5470 u91 91),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2704,(R (R Z5788 u63 63) u127 127),Z2704,Z2704⟩,⟨Z3633,Z6888,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3864,(R Z7417 u80 80),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1105,(R (R Z5140 u84 84) u109 109),Z1105,Z1105⟩,⟨Z2198,(R Z5574 u93 93),Z2198,Z2198⟩,⟨Z2922,Z6000,Z2922,Z2922⟩⟩,⟨⟨(R u71 Z366 71),Z4603,(R (R Z7750 u28 28) u99 99),(R u71 Z366 71)⟩,⟨Z1464,(R Z5230 u93 93),Z1464,Z1464⟩,⟨(R u62 Z2368 62),(R Z5656 u36 36),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 Z3192 62),(R Z6308 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z605,(R Z4974 u93 93),Z605,Z605⟩,⟨Z1744,(R (R Z5309 u63 63) u127 127),Z1744,Z1744⟩,⟨(R Z2586 u18 18),(R Z5729 u109 109),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3458,Z6704,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z827 1),Z5045,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1969,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1969,Z1969⟩,⟨Z2740,(R (R Z5813 u63 63) u127 127),Z2740,Z2740⟩,⟨Z3677,(R Z6961 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4086,(R Z7457 u80 80),(R Z164 u36 36)⟩,⟨Z1182,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1182,Z1182⟩,⟨(R Z2239 u99 99),(R Z5595 u36 36),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u57 Z2947 57),Z6060,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4730 u63 63) u127 127),(R Z7822 u99 99),(R u65 Z431 65)⟩,⟨Z1564,(R (R Z5246 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2426 u63 63),(R Z5673 u36 36),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R Z3315 u127 127),Z6420,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z654,(R (R Z4990 u63 63) u127 127),Z654,Z654⟩,⟨Z1764,(R (R Z5431 u36 36) u91 91),Z1764,Z1764⟩,⟨Z2635,(R (R Z5749 u63 63) u127 127),Z2635,Z2635⟩,⟨Z3522,(R Z6757 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5070 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u7 Z1996 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2787 62),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3729,Z7042,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R Z7238 u28 28),(R u1 Z14 1)⟩,⟨Z989,(R (R Z5105 u84 84) u93 93),Z989,Z989⟩,⟨(R u121 Z2112 121),(R (R Z5534 u93 93) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2832,(R (R Z5861 u63 63) u127 127),Z2832,Z2832⟩⟩,⟨⟨(R Z295 u69 69),(R Z4334 u91 91),(R Z7595 u28 28),(R Z295 u69 69)⟩,⟨Z1235,(R Z5183 u84 84),Z1235,Z1235⟩,⟨Z2279,Z5619,Z2279,Z2279⟩,⟨(R u57 Z3033 57),Z6172,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4927,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5269 u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2486,(R (R (R Z5697 u36 36) u63 63) u127 127),Z2486,Z2486⟩,⟨Z3372,(R Z6508 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨Z1885,(R Z5454 u91 91),Z1885,Z1885⟩,⟨Z2677,Z5774,Z2677,Z2677⟩,⟨Z3596,(R Z6839 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7354 u28 28),Z35⟩,⟨Z1076,(R (R Z5127 u36 36) u84 84),Z1076,Z1076⟩,⟨Z2171,(R Z5556 u93 93),Z2171,Z2171⟩,⟨Z2878,Z5930,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),Z4542,(R Z7717 u99 99),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5216 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2318,Z5640,Z2318,Z2318⟩,⟨(R Z3121 u122 122),Z6252,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4958 u91 91) u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1706 u99 99),Z5294,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2547 121),Z5714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3420,Z6596,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),(R Z5030 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1926 40),(R Z5475 u91 91),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2715 u84 84),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3642,Z6892,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3874,(R (R Z7424 u28 28) u80 80),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1121 82),(R Z5144 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2207,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2207,Z2207⟩,⟨(R Z2928 u104 104),Z6020,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4626 u109 109),(R Z7757 u28 28),(R u1 Z392 1)⟩,⟨(R u62 Z1504 62),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),(R Z5660 u36 36),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3197 126),(R Z6328 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,(R (R (R Z4978 u63 63) u93 93) u127 127),Z620,Z620⟩,⟨Z1751,(R (R Z5418 u91 91) u93 93),Z1751,Z1751⟩,⟨(R u82 Z2602 82),Z5734,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3472,Z6714,Z3472,Z3472⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5050 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1974 u104 104),(R Z5499 u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2761,(R Z5817 u109 109),Z2761,Z2761⟩,⟨Z3692,Z6976,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4122 u84 84),(R Z7483 u80 80),(R Z190 u84 84)⟩,⟨Z1193,(R Z5160 u84 84),Z1193,Z1193⟩,⟨Z2243,Z5599,Z2243,Z2243⟩,⟨(R u121 Z2956 121),(R Z6076 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4908 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1579 u63 63),(R Z5253 u36 36),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5677 u36 36),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3320,Z6440,Z3320,Z3320⟩⟩,⟨⟨Z658,(R (R Z4994 u36 36) u109 109),Z658,Z658⟩,⟨(R Z1790 u36 36),(R Z5436 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2646,Z5755,Z2646,Z2646⟩,⟨Z3530,(R Z6780 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z917,(R (R Z5089 u84 84) u91 91),Z917,Z917⟩,⟨(R u71 Z2023 71),(R Z5517 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2795,Z5841,Z2795,Z2795⟩,⟨Z3737,Z7096,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,Z7246,(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5111 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u121 Z2125 121),(R Z5538 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2849 u63 63),Z5866,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4374 u36 36) u93 93),Z7622,(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5187 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2284 76),(R Z5625 u109 109),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3058 121),Z6192,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4931,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5274,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R (R Z5701 u36 36) u63 63) u127 127),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3378,Z6532,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),Z5015,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1897,(R Z5459 u91 91),Z1897,Z1897⟩,⟨(R Z2689 u36 36),(R (R Z5778 u63 63) u127 127),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3614,(R Z6846 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,Z7367,(R u1 Z40 1)⟩,⟨Z1084,(R (R Z5132 u36 36) u84 84),Z1084,Z1084⟩,⟨(R Z2185 u122 122),(R (R Z5562 u93 93) u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u40 Z2888 40),Z5964,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u7 Z339 7),Z4562,(R (R Z7734 u28 28) u99 99),(R u7 Z339 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5222 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2354 62),Z5647,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6268 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4966 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1732,Z5300,Z1732,Z1732⟩,⟨Z2560,Z5718,Z2560,Z2560⟩,⟨Z3428,Z6620,Z3428,Z3428⟩⟩,⟨⟨Z778,Z5036,Z778,Z778⟩,⟨(R u40 Z1937 40),(R (R Z5482 u91 91) u109 109),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2719,Z5799,Z2719,Z2719⟩,⟨Z3649,Z6897,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R (R Z7444 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5148 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2216,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2216,Z2216⟩,⟨(R u57 Z2936 57),Z6031,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4682,(R Z7766 u28 28),(R u65 Z415 65)⟩,⟨(R u62 Z1516 62),Z5238,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,(R (R Z5664 u36 36) u109 109),Z2401,Z2401⟩,⟨(R u126 Z3207 126),(R Z6348 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z626,Z4982,Z626,Z626⟩,⟨Z1755,(R (R Z5422 u91 91) u93 93),Z1755,Z1755⟩,⟨Z2619,Z5740,Z2619,Z2619⟩,⟨Z3501,(R Z6721 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5058 u84 84) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R (R Z5505 u63 63) u91 91) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2771,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2771,Z2771⟩,⟨Z3708,(R Z6997 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4178 u84 84),Z7572,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1200,Z1200⟩,⟨(R (R Z2264 u12 12) u36 36),Z5604,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z2960 121),Z6104,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4913 u84 84) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),(R (R (R Z5257 u36 36) u63 63) u127 127),(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127)⟩,⟨(R Z2452 u127 127),(R (R Z5681 u36 36) u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3326,(R Z6456 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z667,(R Z4998 u36 36),Z667,Z667⟩,⟨Z1860,(R Z5440 u91 91),Z1860,Z1860⟩,⟨Z2661,(R (R Z5760 u63 63) u127 127),Z2661,Z2661⟩,⟨Z3546,(R Z6808 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z932,(R (R Z5093 u84 84) u91 91),Z932,Z932⟩,⟨(R u40 Z2044 40),(R (R Z5521 u36 36) u93 93),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z2807 126),(R (R Z5846 u63 63) u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3754,Z7143,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,Z7263,(R u65 Z23 65)⟩,⟨Z1047,(R Z5117 u84 84),Z1047,Z1047⟩,⟨Z2147,(R Z5544 u93 93),Z2147,Z2147⟩,⟨Z2854,(R (R Z5871 u63 63) u127 127),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z319 71),Z4462,(R Z7648 u28 28),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2288 76),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6212,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4935,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u1 Z1672 1),Z5281,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R Z5705 u36 36),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3385,(R Z6560 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5020 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1918 u109 109),(R (R Z5465 u91 91) u109 109),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2697,Z5783,Z2697,Z2697⟩,⟨Z3618,Z6871,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R Z7412 u80 80),(R u65 Z63 65)⟩,⟨Z1100,(R (R Z5136 u36 36) u84 84),Z1100,Z1100⟩,⟨Z2189,(R Z5568 u93 93),Z2189,Z2189⟩,⟨Z2908,Z5984,Z2908,Z2908⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4594,(R Z7739 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1455,(R Z5226 u93 93),Z1455,Z1455⟩,⟨(R u62 Z2362 62),(R (R Z5652 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3182 62),Z6288,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4970 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1739,Z5304,Z1739,Z1739⟩,⟨Z2572,(R (R Z5724 u63 63) u127 127),Z2572,Z2572⟩,⟨Z3445,Z6660,Z3445,Z3445⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5041 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1955,(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),Z1955,Z1955⟩,⟨Z2731,(R (R Z5806 u63 63) u127 127),Z2731,Z2731⟩,⟨Z3670,Z6920,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R (R Z7449 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5152 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2234,(R (R Z5590 u36 36) u109 109),Z2234,Z2234⟩,⟨(R u57 Z2941 57),(R Z6044 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4707 u63 63) u127 127),Z7791,(R u65 Z424 65)⟩,⟨Z1555,Z5242,Z1555,Z1555⟩,⟨Z2408,(R Z5669 u36 36),Z2408,Z2408⟩,⟨(R u126 Z3303 126),(R Z6409 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z4986,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1760,(R (R Z5426 u91 91) u93 93),Z1760,Z1760⟩,⟨Z2626,Z5744,Z2626,Z2626⟩,⟨Z3515,(R Z6749 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5062 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u7 Z1990 7),(R (R Z5509 u36 36) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),(R Z5832 u109 109),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3716,(R Z7021 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z269,(R Z4195 u91 91),Z7584,Z269⟩,⟨Z1207,(R Z5175 u84 84),Z1207,Z1207⟩,⟨Z2270,Z5608,Z2270,Z2270⟩,⟨(R (R u121 Z2964 121) u122 122),Z6124,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4917 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1614,Z5261,Z1614,Z1614⟩,⟨(R u40 Z2459 40),(R (R Z5685 u36 36) u109 109),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3337,Z6472,Z3337,Z3337⟩⟩,⟨⟨Z683,Z5002,Z683,Z683⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5445 u36 36) u91 91),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2665 u99 99),(R Z5765 u109 109),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3572,Z6815,Z3572,Z3572⟩⟩,⟨⟨Z942,(R (R Z5097 u84 84) u91 91),Z942,Z942⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z5526 u36 36) u93 93),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u126 Z2815 126),(R (R Z5851 u63 63) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3760,Z7179,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40977 ok40977)
