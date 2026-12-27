import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s25064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1105931) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 1103469878763061256) (lf 2885984291) (lf 2885984291)) (node (lf 14027382981) (lf 828752501322055700) (lf 14027382981) (lf 14027382981)) (lf 62129856913457)) (node (node (lf 1663115) (lf 1080966172666970123) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1103478676735262756) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7305676349792728727578) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 105565599039546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 5903633718300100444168) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338139) (lf 792726999885283370) (lf 6510338139) (lf 6510338139)) (lf 3195173)) (node (node (lf 10477894764999764770828) (lf 1026937269984591926) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1144019871287689374) (lf 828747003226963980) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 1138823) (lf 1144008871808172043) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 1103472078054785036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893214411) (lf 6272586621870053474326) (lf 13893214411) (lf 13893214411)) (lf 958547)) (node (node (lf 7526974222789667537028) (lf 1144037459110920203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1103486374122078256) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353741) (lf 936833391868379162) (lf 132506252353741) (lf 132506252353741)) (lf 3219847)) (node (node (lf 5704491029) (lf 131954281152576) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503578646) (lf 6493974564656153624584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926708908190) (lf 936857586492899398) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178801)) (node (node (lf 846763051944411276) (lf 9150449853951027707962) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691323553) (lf 6272640659568023879692) (lf 106115691323553) (lf 106115691323553)) (lf 16040960227) (lf 3408225))) (node (node (node (lf 2483134469) (lf 14630838362) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1103496267847827476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 7231871356900223533078) (lf 114912724082885) (lf 114912724082885)) (lf 1108019663920054450)) (node (node (lf 1695889) (lf 864776894657511452) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 909831586185822270) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 936849888300892192) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 10134634630) (lf 123159932829786) (lf 10134634630) (lf 10134634630)) (node (lf 102816351084699) (lf 909801898499457032) (lf 102816351084699) (lf 102816351084699)) (lf 123709957996704) (lf 3408193)) (node (node (lf 14966595743) (lf 9150593972437638709312) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 891813890684928012) (lf 13624729795) (lf 13624729795)) (lf 1941677) (lf 3309935))) (node (node (node (lf 581639) (lf 16644137080) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 765696606900404250) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 882787997316579350) (lf 5302214727) (lf 5302214727)) (lf 7986798647)) (node (node (lf 2214731785) (lf 954857684640120876) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 134706147213416) (lf 62126769446959) (lf 62126769446959)) (node (lf 2040033) (lf 828759099599880230) (lf 2040033) (lf 2040033)) (lf 3490073)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 666609717644263436) (lf 69823350956087) (lf 69823350956087)) (lf 130307497435301) (lf 3195211)) (node (node (lf 87046201075363972919820304) (lf 8486529214475047567450) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543875) (lf 675621314945531924) (lf 15369543875) (lf 15369543875)) (lf 17114734831) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 837755296490422283) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 134702523547656) (lf 6644129827) (lf 6644129827)) (node (lf 1630345) (lf 8191102047635353419796) (lf 1630345) (lf 1630345)) (lf 1657386792662138928)) (node (node (lf 81000833945388945089052676) (lf 918839882200645643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 134701181108260) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716465226540220432) (lf 765696606027989018) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1720444884563509310)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 6493929528659879837704) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701855) (lf 7453340383171314171946) (lf 69825498701855) (lf 69825498701855)) (lf 3211559)) (node (node (lf 88521223397517) (lf 1080983764853276726) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 8191048000041778364428) (lf 1581121) (lf 1581121)) (lf 1071983720075411622) (lf 3424599))) (node (node (node (lf 1335435) (lf 12483354682) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 101164465954828) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 6493974572352735019030) (lf 13893198019) (lf 13893198019)) (lf 679987)) (node (node (lf 253969) (lf 10469425180) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 1103496269726875696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206673) (lf 6493992592248802672672) (lf 15101206673) (lf 15101206673)) (lf 3293443)) (node (node (lf 85771907383428) (lf 119860458373196) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 720650714149552136) (lf 16644571321) (lf 16644571321)) (node (lf 1144036915530023070) (lf 936859785516154954) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326257)) (node (node (lf 2214846487) (lf 9150593969139103825978) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 747674510937079820) (lf 106115288670369) (lf 106115288670369)) (lf 16040878283) (lf 3539297))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 1103469879702585366) (lf 12416589991) (lf 12416589991)) (node (lf 130306155323533) (lf 8191120063133374562326) (lf 130306155323533) (lf 130306155323533)) (lf 2040053)) (node (node (lf 1302663) (lf 9150449837458353291292) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 999907976779907142) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 6494019616045590200356) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195149)) (node (node (lf 2214780937) (lf 136354072559706) (lf 2214780937) (lf 2214780937)) (node (lf 846779546229620890) (lf 5903624713299868942348) (lf 846779546229620890) (lf 846779546229620890)) (lf 1876195) (lf 3522881)) (node (node (lf 12819095703) (lf 9372062987713613070400) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 7453376395475658784780) (lf 15235375299) (lf 15235375299)) (lf 15906676941) (lf 3457393))) (node (node (node (lf 1630343) (lf 102258474139659) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 1103473178908606496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 6272613645666841002010) (lf 7449731143) (lf 7449731143)) (lf 17114783975)) (node (node (lf 5436088337) (lf 9150666019036560490540) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 6051162634893771505672) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224275530) (lf 909828290939273254) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315)) (node (node (lf 120407194820755) (lf 139654620758136) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672799) (lf 6124994649384040972300) (lf 69823216672799) (lf 69823216672799)) (lf 9003074083391570215076) (lf 3391821)) (node (node (lf 106113677893777) (lf 9371972933313251541088) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758931077) (lf 6493947549655459119124) (lf 13758931077) (lf 13758931077)) (lf 140203907735759) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 1080949679992307723) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1103492968507588616) (lf 15235063971) (lf 15235063971)) (node (lf 1712265) (lf 828759098391920660) (lf 1712265) (lf 1712265)) (lf 132507192107185)) (node (node (lf 95118293082253) (lf 1080969471201902603) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 1103490771497566246) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573325) (lf 8191147086930162090010) (lf 123709085573325) (lf 123709085573325)) (lf 140203773386943)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 7305586267904576503816) (lf 3691405347) (lf 3691405347)) (node (lf 123710025195727) (lf 7453340386469849055280) (lf 123710025195727) (lf 123710025195727)) (lf 3162411)) (node (node (lf 103914386186381) (lf 1080989262411497526) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 6272613637970259607564) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 62129454243941) (lf 3391835))) (node (node (node (lf 1597603) (lf 12885426187) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 1103464382010146836) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 7305631311597431685142) (lf 1679437) (lf 1679437)) (lf 2007251)) (node (node (lf 385055) (lf 116558702215196) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 134703329247300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 6494019613846566944800) (lf 1728595) (lf 1728595)) (lf 3416479)) (node (node (lf 954848892909928580) (lf 139651667968076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629402) (lf 828753600028393480) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818464) (lf 122058139566174) (lf 193520556818464) (lf 193520556818464)) (lf 3506487)) (node (node (lf 4228112411) (lf 9371864829330008408128) (lf 4228112411) (lf 4228112411)) (node (lf 869299194036617376) (lf 7305676342096147333132) (lf 869299194036617376) (lf 869299194036617376)) (lf 130857723248842) (lf 3457381))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 101165137043478) (lf 11879620745) (lf 11879620745)) (node (lf 1062963875027697804) (lf 855785094336987158) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523817079)) (node (node (lf 1695903) (lf 9150593952646429409308) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1103496271471706186) (lf 11745452199) (lf 11745452199)) (node (lf 5570617367) (lf 765702103586127908) (lf 5570617367) (lf 5570617367)) (lf 3326221)) (node (node (lf 153933775536136) (lf 131956428636256) (lf 153933775536136) (lf 153933775536136)) (node (lf 12685107357) (lf 6493920523659648335884) (lf 12685107357) (lf 12685107357)) (lf 1859779) (lf 3227973)) (node (node (lf 1318945) (lf 8486484175180238897236) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1071933684510949388) (lf 55531042086981) (lf 55531042086981)) (lf 69826572574823) (lf 3391859))) (node (node (node (lf 1138699) (lf 116557292929078) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 1103486373048336416) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 7453205266386399789082) (lf 14966989007) (lf 14966989007)) (lf 206716307144808)) (node (node (lf 11879456909) (lf 14227767350) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 5682263782215928414216) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066907) (lf 1071957877524906022) (lf 122610245066907) (lf 122610245066907)) (lf 3375389)) (node (node (lf 8043492070650799079562) (lf 1116994970222805046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 7305586270103599759372) (lf 106115691405471) (lf 106115691405471)) (lf 61029942616103) (lf 3211601)) (node (node (lf 864779649745649808) (lf 9150666049822886068324) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311429) (lf 6493974571253223391252) (lf 125907840311429) (lf 125907840311429)) (lf 16040911023) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 837764092583575563) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 666609718516678668) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 909828289731313684) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 132507124990128)) (node (node (lf 112710479093893) (lf 1008926172627337306) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 1103478677137915946) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353743) (lf 7453340374375221149722) (lf 132506252353743) (lf 132506252353743)) (lf 140203706269886)) (node (node (lf 14161240211) (lf 119859653066816) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 6272586614173472079880) (lf 34638307680295) (lf 34638307680295)) (node (lf 140202833862815) (lf 936853188446388286) (lf 140202833862815) (lf 140202833862815)) (lf 3440941)) (node (node (lf 103914386137229) (lf 1144050653250650166) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421873) (lf 7674566187574735667212) (lf 106115691421873) (lf 106115691421873)) (lf 1621357445551800420) (lf 3162463))) (node (node (node (lf 1409359877) (lf 13691347020) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1103478675661520916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 6272631657866327261206) (lf 44535388872717) (lf 44535388872717)) (lf 2023603)) (node (node (lf 1187979) (lf 126454307012636) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 134704134553680) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7010555469509138186272) (lf 14698586323) (lf 14698586323)) (lf 3383707)) (node (node (lf 253975) (lf 126458065109076) (lf 253975) (lf 253975)) (node (lf 105016045559979) (lf 792708308187611144) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321425) (lf 8781650087062056714310) (lf 15101321425) (lf 15101321425)) (lf 3522875)) (node (node (lf 6375858207) (lf 8486484164185122619456) (lf 6375858207) (lf 6375858207)) (node (lf 6644342851) (lf 8781415867995595816972) (lf 6644342851) (lf 6644342851)) (lf 130857051963562) (lf 3309929))) (node (node (node (lf 1105927) (lf 16107044875) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 1103492969447112726) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465227) (lf 8191210135125922136086) (lf 5436465227) (lf 5436465227)) (lf 8523800679)) (node (node (lf 1140957193) (lf 102266124582956) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 999913474338046032) (lf 16040452263) (lf 16040452263)) (node (lf 1540295950055555094) (lf 936849888569327652) (lf 1540295950055555094) (lf 1540295950055555094)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 131956697071716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787617948) (lf 7305577262904345001996) (lf 864795044787617948) (lf 864795044787617948)) (lf 13134604255219359170628) (lf 3227975)) (node (node (lf 53330676293661) (lf 8412724223781565628506) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940561512599404548) (lf 6493929535256949604372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 69826438291503) (lf 3408249))) (node (node (node (lf 614411) (lf 139647037456438) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 1103496268653133856) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 828753601236353050) (lf 16040714443) (lf 16040714443)) (lf 2007277)) (node (node (lf 14026940553) (lf 15435874358) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 6493920521460625080328) (lf 12953460909) (lf 12953460909)) (node (lf 122060489179290) (lf 8781650069469870669862) (lf 122060489179290) (lf 122060489179290)) (lf 3178785)) (node (node (lf 18143888236565) (lf 1116998268757737526) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 6051225687487578062860) (lf 140200551866543) (lf 140200551866543)) (lf 131407143526567) (lf 3375445)) (node (node (lf 1008911880453079184) (lf 1103463281693196296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165251) (lf 8191075026037589147668) (lf 13893165251) (lf 13893165251)) (lf 140203773452463) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 10470088732) (lf 90117) (lf 90117)) (node (lf 3422855203) (lf 1103472077786349576) (lf 3422855203) (lf 3422855203)) (node (lf 1630405) (lf 738671709728833556) (lf 1630405) (lf 1630405)) (lf 62129856716849)) (node (node (lf 1155085) (lf 1116994971498381370) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 134702523777060) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 7453250302382673575962) (lf 62128917192783) (lf 62128917192783)) (lf 69826438225983)) (node (node (lf 1204243) (lf 112162668904506) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 6051207670890045292552) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825498701915) (lf 8781442906086034505770) (lf 69825498701915) (lf 69825498701915)) (lf 3227941)) (node (node (lf 1279039888305635340) (lf 1144030862041055286) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9371810785588751483038) (lf 7010456379322219577356) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 135805189808295) (lf 3539285))) (node (node (node (lf 1204359) (lf 1105974) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 1103475376589717516) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410282221763) (lf 693636812966674454) (lf 120410282221763) (lf 120410282221763)) (lf 958515)) (node (node (lf 7527046280383705464964) (lf 1144037459983581280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 1103489672657010736) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 8781587012478017601562) (lf 123709085556881) (lf 123709085556881)) (lf 3252619)) (node (node (lf 5704425477) (lf 136352327729216) (lf 5704425477) (lf 5704425477)) (node (lf 11437512780695877238806) (lf 828750301493461000) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1144037465621479582) (lf 999907981276201030) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211569)) (node (node (lf 846764701413179532) (lf 9371864826031473524794) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171377) (lf 828753600296828940) (lf 106115557171377) (lf 106115557171377)) (lf 16040960203) (lf 3440993))) (node (node (node (lf 4630618117) (lf 14630469643) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 134700107366420) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 8191102048734865047574) (lf 114912724082829) (lf 114912724082829)) (lf 991349)) (node (node (lf 1302667) (lf 954848888547098652) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 134702925938750) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 999900283084193824) (lf 46734814781461) (lf 46734814781461)) (lf 3293449)) (node (node (lf 10604437638) (lf 125358956118106) (lf 10604437638) (lf 10604437638)) (node (lf 855787295844221098) (lf 936823496263729160) (lf 855787295844221098) (lf 855787295844221098)) (lf 1859683) (lf 3440961)) (node (node (lf 10671579287) (lf 9371954901322555981888) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 936849886958714892) (lf 14161600707) (lf 14161600707)) (lf 16175177957) (lf 3342703))) (node (node (node (lf 1122439) (lf 17046757502) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 936833392740794394) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 891795196571336726) (lf 6375989323) (lf 6375989323)) (lf 974903)) (node (node (lf 3288473609) (lf 9150422824656682041388) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 5460866824533992112136) (lf 62126769446957) (lf 62126769446957)) (node (lf 16644833492) (lf 855785095410728998) (lf 16644833492) (lf 16644833492)) (lf 3522841)) (node (node (lf 102814874558611) (lf 139653412798566) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 8781316788803793485836) (lf 34638576148527) (lf 34638576148527)) (lf 1099008066820260036) (lf 3244363)) (node (node (lf 106113677910173) (lf 9150612001129799385178) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311491) (lf 8781325800401094754324) (lf 125907840311491) (lf 125907840311491)) (lf 16175194319) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 864776894657298443) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 1103486371437723656) (lf 11208532131) (lf 11208532131)) (node (lf 1712325) (lf 6494019607249497178132) (lf 1712325) (lf 1712325)) (lf 1657386792661942320)) (node (node (lf 81000834017446539126980612) (lf 954868683179196480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 1103478676869480486) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716473473078771728) (lf 8781415875692177211418) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140204310388959)) (node (node (lf 10403094675) (lf 125356808634426) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 828744803935240200) (lf 132504104607889) (lf 132504104607889)) (node (lf 8523604059) (lf 8191210146121038413866) (lf 8523604059) (lf 8523604059)) (lf 3227943)) (node (node (lf 103914654638235) (lf 1117012562409111606) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 693631315408535564) (lf 35738356162593) (lf 35738356162593)) (lf 1108012517094375590) (lf 3490135))) (node (node (node (lf 1597579) (lf 12482723851) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 134702523580428) (lf 11611185285) (lf 11611185285)) (node (lf 14698537163) (lf 828750302432985110) (lf 14698537163) (lf 14698537163)) (lf 13651122103079349665842)) (node (node (lf 647185) (lf 102265050841116) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 1103503966308384816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 7010501426313609642016) (lf 16174948497) (lf 16174948497)) (lf 3318163)) (node (node (lf 954848892909928580) (lf 123158993305676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 6272631650169745866760) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 999913478834339920) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 4228128799) (lf 9371981919621785370682) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118384) (lf 8781397853597086302220) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040878251) (lf 3375461))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 1103472078725873686) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 765694407004733462) (lf 130305886822541) (lf 130305886822541)) (lf 2007269)) (node (node (lf 1433735) (lf 9371810766343270563868) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1103503967784779846) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685190164) (lf 7010528450110397169700) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3244301)) (node (node (lf 2214764553) (lf 139652607492186) (lf 2214764553) (lf 2214764553)) (node (lf 855786745484361882) (lf 6051198665889813790732) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789635) (lf 3547567)) (node (node (lf 14966579351) (lf 8043735291414593568844) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 891789699013197836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906676909) (lf 3482023))) (node (node (node (lf 1122313) (lf 102263909990454) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 792721503199559712) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 6493974574551758274586) (lf 7449862223) (lf 7449862223)) (lf 2039929)) (node (node (lf 5436219409) (lf 12482723894) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 6272523563778688778248) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1558297154224275482) (lf 936849888703545382) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277083)) (node (node (lf 120409073901723) (lf 918836583665713206) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 6272568601973985820684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1099008066820014244) (lf 3457357)) (node (node (lf 123705863938193) (lf 9371981940512506298464) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369674949) (lf 828747003763834900) (lf 15369674949) (lf 15369674949)) (lf 140203907735727) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1103496267042521096) (lf 11476983971) (lf 11476983971)) (node (lf 114362498449544) (lf 7010555462912068419604) (lf 114362498449544) (lf 114362498449544)) (lf 132507191877809)) (node (node (lf 112710479126669) (lf 1144019866924613643) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 1103496269055787046) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 936849887898239002) (lf 132505178595533) (lf 132505178595533)) (lf 140204243271902)) (node (node (lf 12013723795) (lf 139650460008506) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 8191029983444245594120) (lf 3691405331) (lf 3691405331)) (node (lf 140202833862875) (lf 882809992917844030) (lf 140202833862875) (lf 140202833862875)) (lf 3195179)) (node (node (lf 88521223348365) (lf 1080990361923141686) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047604256) (lf 6493974566855176880140) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 66527500755045) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 12886040640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1103469879568367636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 8191075027137100775446) (lf 44535388921925) (lf 44535388921925)) (lf 2007219)) (node (node (lf 647199) (lf 119857237147676) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 134703463465030) (lf 1433647) (lf 1433647)) (node (lf 696403) (lf 7010528447911373914144) (lf 696403) (lf 696403)) (lf 3449251)) (node (node (lf 116558702747780) (lf 119860995244116) (lf 116558702747780) (lf 116558702747780)) (node (lf 1414164371814563866) (lf 8191102041038283653128) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585320401457250336) (lf 130854232637544) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359035)) (node (node (lf 6375596059) (lf 8486457142587358347328) (lf 6375596059) (lf 6375596059)) (node (lf 869298094524989600) (lf 7453250294686092181516) (lf 869298094524989600) (lf 869298094524989600)) (lf 130857723248810) (lf 3506533))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 134702523662358) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 936849887629803542) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147495)) (node (node (lf 1695919) (lf 9371954881531346681884) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 999910175803162698) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 8781415881189735350308) (lf 6375923735) (lf 6375923735)) (lf 3162383)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 828743704692031500) (lf 12953559213) (lf 12953559213)) (lf 1859747) (lf 3342661)) (node (node (lf 53330676293663) (lf 8855419056655101018196) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412128261) (lf 5682272796012252938260) (lf 46734412128261) (lf 46734412128261)) (lf 62129856897071) (lf 3506547))) (node (node (node (lf 106507) (lf 123154362794038) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 1103489671583268896) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 6272631660065350516762) (lf 16040730831) (lf 16040730831)) (lf 16712130745)) (node (node (lf 14026940557) (lf 14630469686) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 5903624711100845686792) (lf 12953460911) (lf 12953460911)) (node (lf 122610245001371) (lf 8191246172719034187814) (lf 122610245001371) (lf 122610245001371)) (lf 3440925)) (node (node (lf 8043618172539944263818) (lf 918839882200645686) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117051) (lf 7674521151578461880332) (lf 140200686117051) (lf 140200686117051)) (lf 57731273252903) (lf 3244369)) (node (node (lf 1008894837821505680) (lf 9372063007504822370404) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 828750302298767380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17114718415) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 918828887084204043) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1103463281961631756) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500821782538) (lf 936849887495585812) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1085498367919390896)) (node (node (lf 112711552835717) (lf 1144034161448697946) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 134702523826218) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206733) (lf 7453376403172240179226) (lf 15101206733) (lf 15101206733)) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 693629116385280008) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612367) (lf 999903583229689918) (lf 140202699612367) (lf 140202699612367)) (lf 3457325)) (node (node (lf 720662262378037388) (lf 7527136375461634375738) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691421857) (lf 6272631652368769122316) (lf 106115691421857) (lf 106115691421857)) (lf 1621361843598311524) (lf 3277151))) (node (node (node (lf 2483101701) (lf 14228185172) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 134702523645972) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920104516) (lf 6493992586751244533782) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1859795)) (node (node (lf 1187975) (lf 131951865233436) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 134705074077790) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 792721502327144480) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 450583) (lf 131955623329876) (lf 450583) (lf 450583)) (node (lf 105015911276715) (lf 855785093397463048) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321377) (lf 999913473465630800) (lf 15101321377) (lf 15101321377)) (lf 3309887)) (node (node (lf 10805829787) (lf 8855419045659984740416) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 7010555458514021908492) (lf 5033746499) (lf 5033746499)) (lf 1974509) (lf 3342697))) (node (node (node (lf 73735) (lf 16643981319) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 936831193717538838) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465223) (lf 855766399552307222) (lf 5436465223) (lf 5436465223)) (lf 1040503)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 134704133898320) (lf 16040583343) (lf 16040583343)) (node (lf 1843413) (lf 101166076461092) (lf 1843413) (lf 1843413)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 136354743648356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 7453151215494289850380) (lf 1564735) (lf 1564735)) (lf 13134604255219359170596) (lf 3293511)) (node (node (lf 4362346513) (lf 8486511200076538052698) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 828744804740546580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503521126143398363182) (lf 3424633))) (node (node (node (lf 1155211) (lf 139646432886795) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 999887086058979360) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 7453232287984164061210) (lf 14966972615) (lf 14966972615)) (lf 2007229)) (node (node (lf 11879587985) (lf 16107044918) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 828743704423596040) (lf 11879686289) (lf 11879686289)) (node (lf 120410617757850) (lf 7010555475006696325162) (lf 120410617757850) (lf 120410617757850)) (lf 3277089)) (node (node (lf 18143888236557) (lf 954875276826345526) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866527) (lf 6125012663782550487052) (lf 140200551866527) (lf 140200551866527)) (lf 127008828350631) (lf 3391829)) (node (node (lf 1008911880453062800) (lf 675614718748180488) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15503777987) (lf 720657311219318804) (lf 15503777987) (lf 15503777987)) (lf 9372026984762097385646) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 1103473177297993736) (lf 6644080675) (lf 6644080675)) (node (lf 13356277897) (lf 6272640663966070390804) (lf 13356277897) (lf 13356277897)) (lf 62129454063665)) (node (node (lf 42334217805837) (lf 1144016568389681163) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1103489671851704356) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 7674611231267590848538) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884563640414)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 6124994647185017716744) (lf 12953460881) (lf 12953460881)) (node (lf 8523620447) (lf 101166479114282) (lf 8523620447) (lf 8523620447)) (lf 3309861)) (node (node (lf 1279038238836817932) (lf 1026940568519524406) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287591070) (lf 7453178237092054122508) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1108016365720846534) (lf 3359063))) (node (node (node (lf 1335431) (lf 442379) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 792710508083281932) (lf 11611185315) (lf 11611185315)) (node (lf 13758980291) (lf 6051252714582900473878) (lf 13758980291) (lf 13758980291)) (lf 974899)) (node (node (lf 7527046286980976582794) (lf 1144046255204073483) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 1103490772168654896) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 8781650062872800903194) (lf 132505178579089) (lf 132505178579089)) (lf 3260675)) (node (node (lf 117108525670547) (lf 139650862661696) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 7231844327605877866504) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9371954918371161129118) (lf 108864000032838) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244337)) (node (node (lf 1302559) (lf 9371900854828492554298) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 7305658327697637818380) (lf 106115557171361) (lf 106115557171361)) (lf 16040960171) (lf 3490145))) (node (node (node (lf 4630814725) (lf 14630871130) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 1103466581167652886) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 747680008495218710) (lf 112713566560397) (lf 112713566560397)) (lf 958565)) (node (node (lf 1433739) (lf 1116978477548355612) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 134703328591940) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304900) (lf 6272640672762163413028) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3326217)) (node (node (lf 2214780949) (lf 126458467762266) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844221082) (lf 5534689831825006821388) (lf 855787295844221082) (lf 855787295844221082)) (lf 6913040483) (lf 3473729)) (node (node (lf 12819095707) (lf 8486529200181396406336) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 101164465848332) (lf 15235342531) (lf 15235342531)) (lf 16175177933) (lf 3375473))) (node (node (node (lf 1237127) (lf 17046683659) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 134700510019610) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 936831192845123606) (lf 7449731147) (lf 7449731147)) (lf 17114800375)) (node (node (lf 5435957257) (lf 9150611975841031946284) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 5682227753418909384712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 882806693175001126) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 120407060603027) (lf 136355548954736) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705591) (lf 5682272791614206427148) (lf 69823216705591) (lf 69823216705591)) (lf 1099008066820260004) (lf 3260747)) (node (node (lf 123705863954589) (lf 9372063002007264231514) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295867589) (lf 6051225691885624573972) (lf 14295867589) (lf 14295867589)) (lf 16175194287) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 918820090991050763) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1103489669972656136) (lf 11476967587) (lf 11476967587)) (node (lf 14027366537) (lf 7010528441314304147476) (lf 14027366537) (lf 14027366537)) (lf 1657386792259289136)) (node (node (lf 81000834017453136398098442) (lf 981890277923356683) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 101166210785318) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078755344) (lf 7453277323980437848090) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140204310388927)) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 7010438362724686807048) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8523604047) (lf 855777394668585002) (lf 8523604047) (lf 8523604047)) (lf 3309863)) (node (node (lf 86322065875085) (lf 1035951066443415606) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 8781343810401557757964) (lf 175926223028272) (lf 175926223028272)) (lf 1108016365720617126) (lf 3539287))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 1103496267310956556) (lf 15369347237) (lf 15369347237)) (node (lf 14698504387) (lf 7010483406417541988374) (lf 14698504387) (lf 14698504387)) (lf 2023669)) (node (node (lf 385035) (lf 105563585773596) (lf 385035) (lf 385035)) (node (lf 8707709976289488486540) (lf 134701986414640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 738678306798600224) (lf 132506252353681) (lf 132506252353681)) (lf 3326211)) (node (node (lf 116558702747794) (lf 125358016593996) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576050203) (lf 6493992579054663139336) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 114361558171728) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 6375612447) (lf 9372062984415078187066) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118368) (lf 6494019602851450667020) (lf 869299194305118368) (lf 869299194305118368)) (lf 16040681643) (lf 3391845))) (node (node (node (lf 10000375941) (lf 15033524320) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 1103475377260806166) (lf 12416508041) (lf 12416508041)) (node (lf 1062963875027697860) (lf 828759098526138390) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007253)) (node (node (lf 1695879) (lf 9150566931048665137180) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 134703462809670) (lf 12819243183) (lf 12819243183)) (node (lf 14295802005) (lf 7305676355290286866468) (lf 14295802005) (lf 14295802005)) (lf 3260685)) (node (node (lf 153933775552532) (lf 125359358771296) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953559227) (lf 6124985642184786214924) (lf 12953559227) (lf 12953559227)) (lf 15369789603) (lf 3178821)) (node (node (lf 14966841503) (lf 9150539935839179931724) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 8781541968785162420236) (lf 1613893) (lf 1613893)) (lf 15906480301) (lf 3539313))) (node (node (node (lf 1188959098322862084) (lf 105562176487478) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745468587) (lf 1103478676466827296) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 828750302701420570) (lf 14027448523) (lf 14027448523)) (lf 1693419988264583272)) (node (node (lf 9731940489) (lf 12885426230) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 6493884492663606050824) (lf 11879702701) (lf 11879702701)) (node (lf 1558295504352788506) (lf 999900283486847014) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293467)) (node (node (lf 120409073868947) (lf 954865381221548086) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 6493929530858903093260) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1892455) (lf 3490125)) (node (node (lf 123708011454621) (lf 9150666047623862812768) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369543813) (lf 6051252713483388846100) (lf 15369543813) (lf 15369543813)) (lf 17114718439) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1103503963624030216) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 792714905257377812) (lf 1663051) (lf 1663051)) (lf 132507057660081)) (node (node (lf 112711552868493) (lf 1008922873824018516) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 134701315325990) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206735) (lf 999900282681540634) (lf 15101206735) (lf 15101206735)) (lf 140204243271870)) (node (node (lf 14161207443) (lf 112163071557696) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 675614717875765256) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195679) (lf 891817192172601406) (lf 123710025195679) (lf 123710025195679)) (lf 3309867)) (node (node (lf 103914654638229) (lf 1117019159478976566) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926222913568) (lf 828750301761896460) (lf 175926222913568) (lf 175926222913568)) (lf 66528037642343) (lf 3490139))) (node (node (node (lf 1089541) (lf 13690830855) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1103472078591655956) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 720658410730946582) (lf 44535388921869) (lf 44535388921869)) (lf 2023651)) (node (node (lf 647215) (lf 123155772080156) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 134703731900490) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 8191120068630932701216) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 6494019600652427411464) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 8191291226307494019142) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391803)) (node (node (lf 4228112407) (lf 9371900858127027437632) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8191120057635816423436) (lf 4765294659) (lf 4765294659)) (lf 130857723052202) (lf 3178857))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 1103489670912180246) (lf 12416589961) (lf 12416589961)) (node (lf 1062963875027648652) (lf 999900282413105174) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 991351)) (node (node (lf 7600842271574581133446) (lf 9372062967922403770396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1103503968053215306) (lf 16040452267) (lf 16040452267)) (node (lf 1540295950055653398) (lf 7010555471708161441828) (lf 1540295950055653398) (lf 1540295950055653398)) (lf 3211535)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 7010429357724455305228) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 3162439)) (node (node (lf 4362346525) (lf 9150566961834990714964) (lf 4362346525) (lf 4362346525)) (node (lf 55531042021381) (lf 5903633724897170210836) (lf 55531042021381) (lf 55531042021381)) (lf 69826572574799) (lf 3252619))) (node (node (node (lf 221195) (lf 126452897726518) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 1103490771094913056) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 6493992588950267789338) (lf 13893198023) (lf 13893198023)) (lf 136905708437688)) (node (node (lf 10805715081) (lf 15033172022) (lf 10805715081) (lf 10805715081)) (node (lf 16174686383) (lf 6051198663690790535176) (lf 16174686383) (lf 16174686383)) (node (lf 122060489244874) (lf 8191291208715307974694) (lf 122060489244874) (lf 122060489244874)) (lf 3490077)) (node (node (lf 8043618172539877081226) (lf 954868679756480566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117039) (lf 675616916899020812) (lf 140200686117039) (lf 140200686117039)) (lf 61029808136231) (lf 3260753)) (node (node (lf 1008911880453079196) (lf 9372063014101892137072) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 7010483405318030360596) (lf 1630279) (lf 1630279)) (lf 17114718383) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 981879282806915083) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1103464381473275916) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 999900282278887444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507124760752)) (node (node (lf 112711552966797) (lf 1026943867054456843) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 134701583761450) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948557) (lf 909811794104107034) (lf 16174948557) (lf 16174948557)) (lf 3187075)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 6051252706886319079432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202699612319) (lf 104465953521726) (lf 140202699612319) (lf 140202699612319)) (lf 3506477)) (node (node (lf 846764701413228692) (lf 7822284280641524072506) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691389105) (lf 7010501415318493364236) (lf 106115691389105) (lf 106115691389105)) (lf 1621361844068098150) (lf 3318163))) (node (node (node (lf 4630585349) (lf 14227767307) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1103486372243030036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104460) (lf 738672809240461334) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859763)) (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 16443179112) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 855785095008075808) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 86871553228934) (lf 136353669906516) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276699) (lf 891813890416492552) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025113761) (lf 1071978764487688286) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 10805829783) (lf 9150566950839874437184) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 792710507210866700) (lf 13356277955) (lf 13356277955)) (lf 1941733) (lf 3162479))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 1103496267982045206) (lf 101166211170440) (lf 101166211170440)) (node (lf 6376005711) (lf 8781505945485701529622) (lf 6376005711) (lf 6376005711)) (lf 8523800631)) (node (node (lf 3288473613) (lf 123156845821996) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1103512764549021776) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 6494019617145101828134) (lf 16711950549) (lf 16711950549)) (lf 3326223)) (node (node (lf 87421711769747) (lf 139653278580836) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244535) (lf 7674512144379207122956) (lf 35738356244535) (lf 35738356244535)) (lf 13134604253569890156580) (lf 3342663)) (node (node (lf 6509830161) (lf 8855446081551400173658) (lf 6509830161) (lf 6509830161)) (node (lf 11953940565911115702276) (lf 7010438369321756573716) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 110621361578709332299202606) (lf 3449251))) (node (node (node (lf 1269899) (lf 864793387331960843) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 134700912672800) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 6494019610548032061466) (lf 16040714439) (lf 16040714439)) (lf 1941693)) (node (node (lf 14027071633) (lf 16643981366) (lf 14027071633) (lf 14027071633)) (node (lf 16174686381) (lf 8191020976244990836744) (lf 16174686381) (lf 16174686381)) (node (lf 999919527894007962) (lf 7305703380186586021930) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326241)) (node (node (lf 15944730714125) (lf 1117004865827602486) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 6272586616372495335436) (lf 864796144299262110) (lf 864796144299262110)) (lf 135805726941383) (lf 3424597)) (node (node (lf 1335331) (lf 1103464381204840456) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 6272631656766815633428) (lf 15503843527) (lf 15503843527)) (lf 1974385) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1103478674856214536) (lf 2886000675) (lf 2886000675)) (node (lf 1712327) (lf 828753600833699860) (lf 1712327) (lf 1712327)) (lf 1657386792662138960)) (node (node (lf 80999653353768227677749252) (lf 918839882200645639) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 1103496268921569316) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644407632502292496) (lf 8191120065332397817882) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1720444884563640382)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 6272568599774962565128) (lf 16174817457) (lf 16174817457)) (node (lf 6510338079) (lf 7305766430581369323562) (lf 6510338079) (lf 6510338079)) (lf 3162407)) (node (node (lf 88521223397525) (lf 1035947767908483126) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019321196232862) (lf 7674539165976971395084) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1108016365720846502) (lf 3408215))) (node (node (node (lf 1204363) (lf 1138742) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 1103478675124649996) (lf 15369281699) (lf 15369281699)) (node (lf 14698520779) (lf 6125039690877872898070) (lf 14698520779) (lf 14698520779)) (lf 811091)) (node (node (lf 7527046286980775231620) (lf 94568469331996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 1103492971191943216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16175079633) (lf 6272631663363885400096) (lf 16175079633) (lf 16175079633)) (lf 3285391)) (node (node (lf 117108525670533) (lf 116561923440716) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 8191075019440519381000) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621381278) (lf 1071965575314260038) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309873)) (node (node (lf 2214846491) (lf 9150566947541339553850) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 7453232280287582666764) (lf 106115557105825) (lf 106115557105825)) (lf 15906463915) (lf 3514795))) (node (node (node (lf 9463472261) (lf 15033171975) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 720658411603361814) (lf 11208532105) (lf 11208532105)) (node (lf 114912724033677) (lf 6494019608349008805910) (lf 114912724033677) (lf 114912724033677)) (lf 958549)) (node (node (lf 1695883) (lf 8486367050803601473564) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1103496271203270726) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304852) (lf 828753601907441700) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3178765)) (node (node (lf 1543675913) (lf 131956025983066) (lf 1543675913) (lf 1543675913)) (node (lf 855787295844155546) (lf 5682263784414951669772) (lf 855787295844155546) (lf 855787295844155546)) (lf 15504023779) (lf 3506497)) (node (node (lf 14966579355) (lf 9371981922920320254016) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 7453340366678639755276) (lf 14161633475) (lf 14161633475)) (lf 16175177901) (lf 3408241))) (node (node (node (lf 1368199) (lf 17046790270) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 1103472079396962336) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 6051252716781923729434) (lf 6375989319) (lf 6375989319)) (lf 16712130791)) (node (node (lf 3288604689) (lf 9150620983040286703660) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 5903588682303826657288) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 891813892429758502) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 120409073885339) (lf 139654083887216) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216672815) (lf 6051207673089068548108) (lf 69823216672815) (lf 69823216672815)) (lf 1099004218327990436) (lf 3342667)) (node (node (lf 123708011454623) (lf 9150612004428334268512) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369609413) (lf 6272586620770541846548) (lf 15369609413) (lf 15369609413)) (lf 140203907735783) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 1026906483658555403) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 1103490769484300296) (lf 12013838499) (lf 12013838499)) (node (lf 1613961) (lf 765693307493105684) (lf 1613961) (lf 1613961)) (lf 132507192107217)) (node (node (lf 112709673787525) (lf 1008911876090232843) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 134702523793446) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448525) (lf 7674638252865355120666) (lf 14027448525) (lf 14027448525)) (lf 140204310257855)) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 7231799291609604079624) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 101166881767472) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326247)) (node (node (lf 103914386186389) (lf 1035953265466703926) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 6051252709085342334988) (lf 175926223028256) (lf 175926223028256)) (lf 9076870067985174806694) (lf 3359067))) (node (node (node (lf 1597587) (lf 12886007872) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 134699570495500) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 7231844335302459260950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007267)) (node (node (lf 647179) (lf 112160655638556) (lf 647179) (lf 647179)) (node (lf 8707709974640019669132) (lf 1103512762401538096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8855446076609906966672) (lf 828753601639006240) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3350935)) (node (node (lf 116558232961156) (lf 136353133035596) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414164371814629418) (lf 738665112659066888) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556818512) (lf 1071971072872398928) (lf 193520556818512) (lf 193520556818512)) (lf 3424567)) (node (node (lf 2080595991) (lf 9150503900445091135552) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305052832) (lf 7010528436916257636364) (lf 869299194305052832) (lf 869299194305052832)) (lf 15235375275) (lf 3424613))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 1103478675795738646) (lf 12416589989) (lf 12416589989)) (node (lf 936861435992506508) (lf 792716004769005590) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543)) (node (node (lf 1433759) (lf 8486511165991677591580) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1103512763877933126) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 7453250307880231714852) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293453)) (node (node (lf 153933775552520) (lf 126458870415456) (lf 153933775552520) (lf 153933775552520)) (node (lf 12685107373) (lf 6272559594774731063308) (lf 12685107373) (lf 12685107373)) (lf 1892579) (lf 3195205)) (node (node (lf 8191210140627843104918) (lf 9150611993433217990732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021443) (lf 909804097522712588) (lf 55531042021443) (lf 55531042021443)) (lf 1957999) (lf 3359091))) (node (node (node (lf 1187977) (lf 105557411676171) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 134702523744288) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 7010483408616565243930) (lf 14027448519) (lf 14027448519)) (lf 206716307161204)) (node (node (lf 10805715085) (lf 13690830902) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 630578721601978376) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 101166210678822) (lf 122610245066955) (lf 122610245066955)) (lf 3326235)) (node (node (lf 6862900449933387776138) (lf 1035930175722176566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 828744804203675660) (lf 106115691405487) (lf 106115691405487)) (lf 61029942616135) (lf 3178833)) (node (node (lf 123708011454609) (lf 9372063005305799114848) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 6272613642368306118676) (lf 125908377247941) (lf 125908377247941)) (lf 16040911055) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 94567328563244) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 134699302060040) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 891813891221798932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507124990160)) (node (node (lf 95118293049477) (lf 1035944471588290644) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 1103512761730449446) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948559) (lf 101165405372442) (lf 16174948559) (lf 16174948559)) (lf 140204243140798)) (node (node (lf 12013756563) (lf 116561118134336) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 5903651732698609958920) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862863) (lf 909831590682116158) (lf 140202833862863) (lf 140202833862863)) (lf 3391789)) (node (node (lf 103914654638221) (lf 1144040757645852726) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421881) (lf 7010483400919983849484) (lf 106115691421881) (lf 106115691421881)) (lf 66528037642341) (lf 3539291))) (node (node (node (lf 872488965) (lf 13690830859) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 1103473178103300116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 8781370837496880168982) (lf 42336231399437) (lf 42336231399437)) (lf 2023635)) (node (node (lf 81605370723245044590002182) (lf 125354795368476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 114361558278224) (lf 3288719399) (lf 3288719399)) (node (lf 745555) (lf 765699904562872352) (lf 745555) (lf 745555)) (lf 3514795)) (node (node (lf 3691241495) (lf 125358553464916) (lf 3691241495) (lf 3691241495)) (node (lf 11584834533905444192282) (lf 765686710423339016) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556703776) (lf 999907975907491910) (lf 193520556703776) (lf 193520556703776)) (lf 3473723)) (node (node (lf 6375596055) (lf 8265123235300205346880) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 765688909446594572) (lf 5033730115) (lf 5033730115)) (lf 129757540335786) (lf 3211625))) (node (node (node (lf 13221798021) (lf 16107233392) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 1103490770423824406) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 101165136936982) (lf 1695823) (lf 1695823)) (lf 8121147447)) (node (node (lf 1187857) (lf 11543167020) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 134703731245130) (lf 12819226791) (lf 12819226791)) (node (lf 1540295949250248726) (lf 792723701350400036) (lf 1540295949250248726) (lf 1540295949250248726)) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 126459138850916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 7231790286609372577804) (lf 12684992669) (lf 12684992669)) (lf 57731139018789) (lf 3211591)) (node (node (lf 6509830173) (lf 9150611997831264501844) (lf 6509830173) (lf 6509830173)) (node (lf 11953868503918561476612) (lf 6272568606372032331796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 69826438291535) (lf 3375481))) (node (node (node (lf 352267) (lf 131948911968267) (lf 352267) (lf 352267)) (node (lf 12550791339) (lf 936836691275677728) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 6272640667264605274138) (lf 14966972619) (lf 14966972619)) (lf 3113076)) (node (node (lf 11879456905) (lf 15301640246) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 6272559592575707807752) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060489244826) (lf 999890383721447462) (lf 122060489244826) (lf 122060489244826)) (lf 3522845)) (node (node (lf 1286173) (lf 1035933474257109046) (lf 1286173) (lf 1286173)) (node (lf 140200686117023) (lf 5903651734897633214476) (lf 140200686117023) (lf 140200686117023)) (lf 131407143526599) (lf 3342673)) (node (node (lf 8265006124671624773776) (lf 1103458883646619656) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106338197510) (lf 7231844334202947633172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203773452495) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 1008900880973791243) (lf 1597573) (lf 1597573)) (node (lf 1315075282931302404) (lf 720652914045222924) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 120410416455883) (lf 101165002719252) (lf 120410416455883) (lf 120410416455883)) (lf 132506990543024)) (node (node (lf 6346382602072256233604) (lf 1080987063388209163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 134702523875376) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432081) (lf 8191291202118238208026) (lf 14027432081) (lf 14027432081)) (lf 3195139)) (node (node (lf 5704425491) (lf 126456722931776) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578662) (lf 6272613635771236352008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144037465621479630) (lf 936856486981271620) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522861)) (node (node (lf 846764701413228684) (lf 8486367067296275890234) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691389089) (lf 738667311682322444) (lf 106115691389089) (lf 106115691389089)) (lf 1621361844068098148) (lf 3375457))) (node (node (node (lf 1409392645) (lf 14228217940) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 1103490770289606676) (lf 15503515811) (lf 15503515811)) (node (lf 1495237412451287052) (lf 828753600967917590) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1728691)) (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 134706147819630) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 909828290536620064) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227913)) (node (node (lf 86871553228934) (lf 139652204838996) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 936849886690279432) (lf 105015911211163) (lf 105015911211163)) (lf 15101206689) (lf 3375425)) (node (node (lf 12819112095) (lf 8486511185782886891584) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 855785093665898508) (lf 13624713411) (lf 13624713411)) (lf 1941709) (lf 3285391))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 134700241584150) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 7305793441184017317910) (lf 7449747535) (lf 7449747535)) (lf 974951)) (node (node (lf 5435957261) (lf 136350985551916) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 134705073422430) (lf 35737416622125) (lf 35737416622125)) (node (lf 2040021) (lf 828755801064947750) (lf 2040021) (lf 2040021)) (lf 3408153)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956091) (lf 8191020978444014092300) (lf 69823350956091) (lf 69823350956091)) (lf 125909316706469) (lf 3162443)) (node (node (lf 6510092321) (lf 9150593986731289870426) (lf 6510092321) (lf 6510092321)) (node (lf 13758931139) (lf 8191029990041315360788) (lf 13758931139) (lf 13758931139)) (lf 16175194343) (lf 3473785))) (node (node (node (lf 1400971) (lf 981886982677020730) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1103475378200330276) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 7010528444612839030810) (lf 16040845519) (lf 16040845519)) (lf 16376496316)) (node (node (lf 14027202705) (lf 17046683702) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 666607518621007880) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 7453277332776530870314) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 18143888187405) (lf 1144026463994478646) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287689390) (lf 6493947545257412608012) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 135805726941351) (lf 3473749)) (node (node (lf 2617548835) (lf 1103466580228128776) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 6493992585651732906004) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856913489) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p25064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39fa6c9c07f1b25362629d8d889b0b014c6c2429180fe0a42217c081085d029e03d80a6814701ec05145658c9615926a8c0671aa10906033824084f701fc13d4d5980fe3562050c07b0141027e03d809e814b01ec052413f80ca04fa2b1c64b0ac515ae325856a8acf192c2b345698c9615a2267c64d099d351603e8d4482e301f40b8416f80fa05ba6a0c0671a813a0616d8e068e231c441334de180ca378273fc075020a05e40ab4e7d8aa200ca73dc109028301940a0471b8f961c6a73cc3530cfe18bc2db42a3854619fa09ec065027937b615c80e707160b920a1c065037a050a389cded0e25354e1a98d529cef19fc1a981f09ceb070429d81f29ce714ec0fa43ff80d20ffa738c53b1cdf07042934e6d9aee149a735c5e10d311cee3ce873a9cd318dc34b47678e7a1d9a372c7e10dc9399e03e81c71cc104f60de813c9ccb06f406a46d988f6163a11cc05f047102de36c80b69cc703fc23780d49cc303fc72fc47101a93976386808a9cb70bcc06a4e5985ea035272bc2cd070d395630184889ca703cc0d14e518eaa1aea36ac0b70ec21b52727c3bb083937a66f480b69bb30af46ec4e4d81fe392a3abc7570ec31f8c3b04e4b80fe0b2406a46d380b602dc36987e10d7601b40038dda86070c0c06a4e4981f607ca723c06705960352722c0370115390e07184610d45390622c805b07760fda71fc05b07ed38f63b784889c7703c430f46dd8dba02da71cc0b70da61f8435d806c9c6f14b47124e358d7e1dca351c05b0d4538ce36980b69bb7376c11c47d18fd21f443154e318d7e1c92717c38b05d537a66f4823a8d43005405b86a10d3d1c563ce87149c5b0424715c065039604fa3a8c7d50ea138a60848e048e1b1c3405b4e278daa02da353c32d016e1a9c0ab4d6b816e35ac2434e25816e122c6b5cd6b0da5388e16786169c431afc3654265865a099270fc4b70a0213aa70ec07704c9386e1af838c9c331fdc39ac7e90e69385e3bb873d0da1385638a879d0d9d384e3ed87428cdb19b43f3c6770fb21fa43f34e118fee1e463f487908fb71f743ed46db8db602da6bfc78b0f4e1ff23bdc7e90ef51c463888d7f05c9383e250861a9c1b196c28286889c1707141c34e09861e0d941984de581de3792703c47301a91c1e07687069ba702f40618dd29c0b01940e4813c9c07099c05b86a10e2538063f087109bff081c2ba823c8e171f5438546bf8faa1afa3fac72105d51cce3fa87329bfb03f429f81f89bab03441c342e78e2637b417346c98fc61b226adcdd505cd1f3e31586771ab61f3a6fdc6b90d111eae6a487aa9be701dc02f82071be6099c3848df98fc61c4a6f4cde90e15379e0f683b28ebb017c6f94759834e05ec05b80890e1b1b4c3f086c68e0f01ec023809e8d5f011c02481a08d571d7405b86af0db91a76383870d0d3a1aac35d875b1bcd1b5e36b80b68d4702dc36986d70d3a1a8c35d87591bcf379c0364df78faa1d626fac70d0f3a1d6a6f9c207047137c60e48def80ca050a6f6c7e30e4537ae040846d01a937a63ea86d68e4f1aac3934de780120fda6f2c07b0326374a375c7bf0dd5377e6ef87068ecb1f8438346e78fc61b9a3aac7e10ea91a9e37386a18fc61b52005c1590dce1bac35086a70daa1d9405b800b082d05ce03e81729bc70e1c16683b29bc3042409e4ddf8fc21aea6eec6ab0e19376e38680b70d561b6a0bac07d02e93766103823682eb04440ba4dd785ca375605b87210fc21b4a6e9c04d013d374605e80bf070d1fee3fd87c98c121ad635a87c89b9f1ae43434dcd890211321c0c07d02e90dfe1c080cf06fd372e2f386949b93085410b86409b8f36f42974dc58cca19d632483270ce9370e0eb85309b83024c22a4dbf8c8e12cc2634db381a6149a3f9c6770a6636cc3f346b98fe61ae43f2c7e50ced36f635887a09b77192433a4db99b6a14c2108c21100651ade3d286b70e8e0e3a6dbc65d0d111df60ef838e8e7f1cfc395c7f50e551ace3be86b30fd71fac33b4db58ef636ce3f487a09b6307641c74daf896e13aa6d6c38f1b571d04358c6b10fce19da337c6430cdd36a62598d969b4f04ec1904da58de6368e3ee877c9b43199434a46e18d6e1b823c7c7f50f1d367e33e83ae9b3b1acc39783209b371de43c2c7f50f09366604981eb033d365e331813b09a936563178d609b270b4c13d4d918b7e109c2264d8f8a5e1f6c3ee87a29b1b19741b0831e9b17191c25984c485230834148827a9b1311ec3cc4d8786e60d126c2c10d0251359e1e08d669b0704240944d8185ce1c1c6bfc7e10e4135f61a783489af702f406085209af30d4c33f4d77818203440f94d75818e03340194d738cee1ebc3ee87ea8423083c10886409ae3185c30f82cf1adf11fc06a4799838214820fdc7e10f3104ae084812a83eb07ec05e81f49adb03ec1864d6b8fc21dba6b4c2cf0bf5359e0408475085d148e04083bf1acd147e29180d10a3d359e220846d085d359633b838d0fce1fa43a04d6386ae19fa6b0c3550cfd357e2748d5d8cee1e3c6adc7f50fc93566109827a8f5b1fa43d64d57850e355633b871b0f961fb26a9c5cd0cfd35462c08d409a9f125425480d49a9b1a1c6a5c7d71a931fd43f94d478c8619543374d45823205c232bc6430cae19ba6a1c30f06ba0cba6a0c21305a2090269fc2e3050d) (q (ReplayFast.packedGroup 6 0x5e40bd8b549f7701440514fb98432086c3204fb78a023ed63c887a10a613ece7a8835701413ec629380bd095d1d5e3ab841c9f5f03fc2574fad80be07fc34d4fab858606e436b4fa9809a3e9e078828f01453e960e2833f02dd3e8e32c86869f4303ec7cfc1bf01a93e7607d8f9b838203527ccc2c9051a3e5e106827a9f2b06fc16683a106f93e4e7c580d500fa0d223f3c43508662d5a32bc6430fce195a709c2e31ac9384670986568c4b3844275432581fa03bc5ae431d863a18941924f91806e10d40444f8f89ce105a70ac2811c293876029812e9c2b021c70a8e1c9f1b1bac36680889c6b38d42444f8b80fe0b4c06a4f898b7e16ca7c3c69f0d791c4e15a82e50e2638727c2c2b5040209fc1334f8388d215bc1fb4f818c060baa7bfc1c31efb044409f4f7b838a0cfc169837c9ef30cfc6c94f7785423dd607880a29ee73524342455b8a8a156a7b8c5051edf38347b6c5311ed71e943fe4133821605ba096c133003604b27b4c1df0a613d9e1af86770e720cca7b2c2d307093d8e3248f269ec311fc2fd4f5f81e612ba7aec6470d593d6e35984c69eb3191c7abc6b31b15132e35984ca9eab170c30f4f538d5a1ad43064f5181e6028a7a7c5030a61376e6ed843e9e9b12cc3bd84c49e9712e42674f4986be0cca7a3c16703413d1618386189e8709cc6be4f418a9216c279fc1ed07593cf60b384f69e7715340194f398f26368c2634f378ca219ba79ac1df0a6d3cce2a6854b00653cc624085369e5f12146ed843c860712e427a42f185e20c0a796c34f0cfd3cae2f086929c27384c1c74f2983d6079406a4f278b7619fa792c2e305113c8e38d87369e43109c27a4f1f896e13b278ec35b071d3c6e13985b29e33193432484e29e2f15242b24f1584e60d0a789c6450fc93c463b686450fa53c3e3218f0d8c9e1f9c3374f0b85f20eaa784c68f06893c1e03a807303b2060a782c05f0eb637dc6ee86d7001a08e2781c07908ca1e9a780c07b01de035277fc05101413bf61dd8efb87ee39440364d4588f606ec6a284f103d6148272fc1c101fa397a77cc03d1def038c0364ef58a9e16c21b5c2b907161b6c39d836a9de7011c0504ef180fa145c28980d5004605c2777c5cd08a535162788d448bb717fc2b785da9d6716f47594eed82de05cc08c84f485cf09fc10082e6853f37940c9804d05420a7c0998eeb8c9a19fa774c62d0cfd3b9e0df81f89d633ac42fd4e7d8aa639f2772c4e50a4115f623885268aef15dc2be86409dc70b3418643c58bc2185a1e1c3c507861902353c077057e1a9a770cddf04710e9e1d3867e9dbf065c33f45e98bd21a4a76ec45d0f4d3b6e0df837c9db30e8c33f4ed79c42022276ac5bf0b6d3b4e2f986929da315242b14ecf8b763b362f085b49ccb01947324ecb8c2a19fa764c1cd06f93b1e19681b102ad3b1616681cd1cc13b0e0e68d6e9d8317ec75fc54f0b6d3af62f180d49d771cf43874e81839201947404eb98472004c1fb4ea188fe3a8275bc47b07fd3ad615b85710c02176a6b7c2db1add3ace2a485b69d63153c2c54eaf8b7616da750c6911d413ab621c8088979f02fc05e837c97932f242b98bce9d571aec0364ea989f614a2753c30f06623a9639987e49d47192433f4d81856e15c43008d81047138f63d38e3c9d430b6c2fd4e919d220df274fc5b70a92154c1194e9d877a0ffa74dc13b046d3a662b683fe854b0cac0ab42a3854a0a8a74bc03b00d93a5632483289d2715cc3f7875c9d230b6c3494e8f8ae63a361da83f69d17129c30f4e8985b60aae23e80d4854f0aac33e82a69d0f17041544e85893a187a173c2b505ce099a731c355033939762df867e9c9f1a4416d83849c8b00b41194d9587ce17246ca85629c8703cc22380a29c7f17041564e3382ee1c1a717c07704fe08043884dff810e1b2c6fac6bf00d937ce0d987a69bd31e942974ddb8eda1f4a3f8cddd0d8601b23f7cdf507ed002e03c800a8e230ad438847ed80e639723f4c05f1bb51f8e02f8de88eb3036c3ac47e180f2390a34ec0610d39099603b82648fbb0ae471747d580f2393a3e5c0611bfd1f0e0348e628f83116c71f47bf80e639123dec2bd1be501b602d806c8abb19142ae415780ea055a11bc05f046d022e039808a84cf01dc133415980ea05620adc07502b50fde03083f6810f01cc043441980f2106211ec05f047908ee02f823a882f01e420b441b80f2106a044c07301110236039808c8997191c26544c98c8e1322263c647098d09a603b8268883b01e420e46718c8619c2262c6470989156632285588ab719142ad47898fba1e22397c7dd0e5d1ebe3ee87ae8ed31fa43b447178fd21c5a381c7d50e051e9e3f08e328d371f8434d475f8fc21ef23a5c7e10ebd1d263a587488e731d2c39c471f8e961c7a37bc74b0ded1b8e3a586e28f4b1e9c3d247958f4e1e523c5c7a70f151e063d387808edb1e9c3b646f58f4e1bd23b5c7cb0ed51ec63e587b08e7b1cf43e147bb8e7a1eea3bbc73d0eed1d4e39e87528f3b1e743e047b98f3a1ee2382c79d0e091e6e3df879a8df71efc37d469f8fc61a7a3a7c7e30e9d1c063f187008cef1fc433b47d38fde19da356c7ed0ced18ae3e9862a802b1ab400a46a98d520052352c6a500291a7e34f80148d371a6c00a4e83865a06c415f836a9bb3017c6ec4e7f834e) (ReplayFast.packedGroup 6 0x32457e4b0b8ae634c257ec6650a4d21e60a28b0a8f3f1e7c0a4814b17b51e7e5f98147185519ce7f580cd019202ec26f85270ce621e43cf832703f121e606480cd0a4e008c00b812f00ca018c43c8b13028a2bf243cc06517f2052c5ef479f80ca018c5938bf9186519ce33984df01923fac0668527166601a4033806311461e7c43c8cf50c26097a3cfc0c9019a149c032879e8ce703247f580cd0a4e0194679867311461e7e5f488748ce73fac06480cd0a4e137c03180bb00ca008c00b867316260c9c0fc8c33029604bc5ef46738ce63fac06480cd0a4e33cc09d879e97f3032405d8023002e051c0a4832703f204bc5fc4b3380ce01940318023002e2ccc6218147025e3022679c0cd019601a4033856d0bf633d467b8cf30ade33e267accf51a6e15c469c4cf58ae615d469e487980d2019c69d8d350ae633d23cfc06900ce21cc43c88750cb6163429785cf1ee61e7a7fbc0691a453fd66f487fc9fe70e347f8c7490ffd3fbe00b80250b9217341194fed82ce06727f5cfeb1fda077c4244fed8cca19d4417486d90e6077c4364feb89be20ec4248823096614d47f1cfe31b2d3fa603480670bce16327f3c373112b0d341d7488b912a077c4454d9b89aa13166cd84c49fcb151c2c54fe38f0a1e7a7f0c5ad0b5e16127efc2b70fd13f7634e82389fb71cfc1c74fd9869e0d127ebc2c504713f4e2438fcf9bea1dca7e3c54f0b71385606880c103f11bb62f7854f0b0913c62228265877e10ba0abc4f107010046196828104ca055c00280111c29099637686eb0e2a1b341328007010d3ef61a8867e9e07139c0ad4e15856a3852770c05d036e1b6a75fc4f31acd08f615e823c9d57015426683f29cf3045409f4dcb831a04ca6cccf290a81340e0a9833099ff22dc090893699fb0d3433f4cfb8bce337633486928abb06fc7c544c38c4e130c2ae4cd58cfa067c0ce804d0145334e2138452999f151c2b14ccd86ae173404e82ac9997128c0498d990cfa1142664c3e107da00ca662c361071d325602880a6972f020403f8ebe9133020403f8eb291073b84036465791322e5c441865710d531de6828bc50502343a5cbc363172e36ea639c7790f0a135244cc89909c230825cbc0c7018a020403f86350cce19945cb4c49824236fa610cb7710c122665bb889910c1304e3348dca981b0c1c602c5bb0c3d226e2a286450f9d22661b1889b09fe2fd45f5889897eb020403e84f891370d8c413889b17d719946dd489b86c63f1c06380c501860e1c293889a9147199c6dd489b80fe01f464a8d1b065a04ec624489991462264282889a9147140428588a297d304ec62a4be5890a371a5ebcdbd0a611ace3598dbe97773524343482d810201ec2df882c977316ec5fa4baf87a215625d6c7810c552e762e1867e9737055470f4b978b6e16e42dd85fa96f3148434c4b778c861ac43ec8d46902f2fcc5f5817b16a50d8e193886106c639e432b8816905b126c22847f580f601f40d0436386c620b2232c35500f601f47e943639f8e01ec03f807d16ee0d5463a83a9073e2de44138be506aa31d41d4839f16f20314040807b00e201fc01487f508ca0d8c5cb828516d60c6c5d04b97988e0c6c66e4363848209341b1446580f601fc67d8285175d0d8e2b681b106c60d945cb8bb316d62eb45db8aeb00ba1f840718bb10b022ee43008464972f15b41428041188e2cd467f805d01b23b3467e85811a063c0c755446588ca17743ce86da8feb0d5463a83a9073e2de41c480c5010201ec03f8029172e332c6628c391736333c66481b106c60904126805d01ba33442b68b2b0fc233342c08cd30c023c0c3fa4b97810201fc13e801900523f3a5bcc27d010201ec00c807f00522e5c1968bbb1f9e2e725bbc27d1f8e020400c807f00522ddc1d4839f100e2f5c5bc8027003204a403d8155065a2fa45aa828118252f5e1cf83a9104e009c00c812900f601fc03e8be502aa3f645f48b4f050a2f5a5f4c83f17ba21125ebcbd7181a2ff418d824518092f965be8c2118fa31fc18d828518ee09146394b9784fa020400c807f00522de666a8fcf16f12dde4038027003204a47e3807b00fa3ef45cb8be517d22d940a28b76972f009c00c81291f7a0314061807b065a05545cb8387073a0e5c4228fd51fad2fa6140828302fe31ac1278c6697cb01ec03e8b4705020a0c5f4824f17c93f6603d807f175a05f46054bbb850609fc5dd4fd7818e030c040807f00fa13ec27c863b0a4e16e434883ae99ab01ec03e828304fe2dfa5cecb9d050233527eac08100fa144c27c4fbd80fe3ef47ea817b02fa2fba7eacfbd00f601fc5a7817917213f4e0f6819e998b332c61c831b19893f3625a84c697bb020403e8fcc97af2f5c5e9839f17b920fe4038121107d2f4e5e98b4502f62f525ebcbd7065a2f4a6d3c6631b4d3f46331813b024213546cd84c698eb01ec03e819e96f301ec03f807d16f231cc1408c749f9f3acc1194fcd897213ea303c6ad0d6a181a73cc08100fe170473c47c98f921ab27e5c6ad0f6215627dec07b00fe01f45be8c6902fe2f9a77ec0371d9b118477e460b8d5a1ad43054bf5810201fc7664b979f7a2fd40be8b969b3b36743fc4d5d9aba13aa7e4c50309d53f1e01380c3027d3f1616e860a9f871ad43564fc18d6613127dfc5e10c3519b6321866c9f7b))) (q (ReplayFast.packedGroup 6 0xd1c03f907ca10301f403f8346a0ff02e406181f918e941f618a8317006541ee1b983aca0f306740d080ef03f141de16a8694a0eb0dcc34b454d8c960c542a686409bd31f4c2828de8a0e7141432d86b98d721a125cec64b173941c60f483ae9fe73fcc343471f8fca3524285871e999f1724667500f896e403a837c3cd1b1541b632585c91f7910f6242808508793f76282900a9b8714146e147938f121e4a3e6c34d1fba1f32835c64d19f941a6026809ea0cf0fbc832c5c90ac5418e0ec8530a0c3171c796505f8c7a0d0a82ec54d044e159282dc54d0452159282cc5050a5d415e02984cea0ab170c1e450538b86185a828c6470d61413e25a8fc0a09b03bc04f504b8c5a18bc2c250498c7218f42c2504789a62d7a3e6c3730f9941163dc875aa0870c1c30e44cb8c8e132a820c5050d093cee127861e87e315ac2b283f11e75388e711861ea07f077c589503d8cba0d842828dfa9f83191c7e0503b86a23a8a81cc3071d0940ae1a88167205540de09d90358f061b8c0a64e5986123962819c49d0c2d40c633286929b7b0d446de502f9b76092430c502d894e185a815c4f7205318c433f428b810a0a2a6edc0851bb5409e16e82a8a04b12f40b684f6a0470f446c550218a0a2f5a2b4c3bf0ad11f363e686969b4b36946df500186a6400280fc65b0a1637ea80ec1d71625406e0688384a0330d4c75150178c8619144ad4e1186c238421c1c2d3038a0e0a24fc49f01a9405632e83610d0d4046017801f025d1ece3c087b28b1f19a42c743c987924042667c3e7199d404e2808bd6a0230efc2b14fdd86e63f72807c50b09d140362a285911f95402e32c85d10d09402612f828d04b9401e3338584a00b03ac71e43919b560e42801c0cf03f13dbe282835f03b23dba800c2f905613ffe32386b29ffb126c22a4ffb80ae11527fcc3e908a93fde321864712793e8e2e88fa29fdb06ec06a4569845a15a27f5c22d0ad53fa611685649fbb16b434c4fd78f0236fa7e9c4070b113f4633286968263042c0984f578c8e0f347ab4fc5837607da7d9ce190d0d3ec60728fd280230ae400846a783621a9a388c0770e213e060758f809f57017c7d54fa188e23ec22edc4690bb53bc60e38ef09a6f01ec69b4c118b823042578c04115e11a7e02f869e9e0706cc7814ead81be3ab27b9c2cd1f413d062598fd09d0b171474247dd81ce1f7278bc4610fa91f2e16087ca99eb116467a4525838e1492616c0f118592bce01f8af28ab716442ad4f1186c236da727c1cd1c9d3bee0798fb29de7170c78b47bf81b21efa6c3c34d1b0d35662de8f4082af071c0ab429185a60a426aac2d11ab10a2e6aa828a9dcb013c1194ecb8aea34ea712c16709f136f60b38db989ee18fc1a44d6f88fe0b5406a4851890a14ba41bc03104811f3631c83428edb1a641d785cf1f891c6632a866c8ce307b42a042898e3216f4428807900e60a24788843c851316f442885bb10b201e403985bf106e121442582890ed635ba144c7df051216ec42c860509c219c442f471f8cb61a1238cc5bf106d0a2614485bb10b10a2603980770b82205438c82888e3b199c33a47198b7e20dc2de885100f201cc38e871f0eda1f3438c885f0b2e1834242884b1adf10fc1e884db10791c6638d87450e321ebc2df88370b7a21446b788550a8a16442ac83d109be20f26b7c6670cea20c4412838d06b60d8443285ed1b41352e2a485bd0ac934f613f8dec9a7721b47ee423d840e08f269cc5470b09055e08c81569a6f018c0768d6e9a6b03b47794cf9897213da67bc1c7026533d61db8433082d33ce1c38385069a0d22639c0450aae0f62292c47709e61492621c1111c0930ce1058240982309cc1544c0198222bec1288c0098630ae407586051c4930b61478c2780a2027a350c075020e06bc3504c098aea3f5a5fcc6cb0e06088258bc6851a9619ba589cdbd0a6d2c4629c8ee4961b13cc0b8429186720a42585c7a50e8d2c161c4832896030b8c1ca4afd849e1592579c17f15e51a7e03b82070d3d2bce06d808895e30a140454ae78b86333a572c5d106c23e8a4fdc2070fd11d7615e875c8e471c0439148978a8e15923acc0750eb116363b087088b13163431a858891173b2c12f4873884e16c2438c5cd013a115234ec6691fd119ce1a883828c570eec20b45438a862bcc571817b15e1150e2a18ae702fa2c5a2a1c17f02f22b92264c1450a610c6626f854302760c640a381490ce61204034806308260f344398871096636e426445438632032458580bb03f219cc240806900c618ac2a1814b09be104c44583cd0cc612cc63984c88a87039406680c900d2019c0328c33186a30c4613852708b615cc34e886d0a8608e2436c013000e3bea315c673063203940648b0b017607e4066806900ce01944368c33186a30c4613852708b615cc34e823b0a870b141618c370d2230b218cc0c9161602ec0fc8673090201a4032806317f22c4c5808afd09be104c44583cd096621b40328063162a01a45888067160a15cc06480cd1626149c4fd8663112e13542c5858d0f16150c348862b06322c325fcc13b10452fa61a88fec97bf170c2b1474f87b21d3c35e4b338a8a1562585c673090201a403184df08260f341938dbb0c9e199c57e8ff716662c2c44bc875112e12cc09d8d9a964f172c33f4afd819a) (q (ReplayFast.packedGroup 6 0x52c0a48bd8819b15242d940cb8bc2186202cc5e10b65005e411866310c6454c42480cb0192016400b831909fe141c280869706b604ec400884122b6137c41d86470966183c1be8829019a0c3c39687d10e6a1dec6df8d8b0246048408f83b906620cbc0ac82090d49183e8a98849019202ec83a81f9105e2fa40ef87db1005005e27188230cc6218c8a9813b185621746a387d90fae1eb43958785019a13fc6cb8627002e0f341f5884f0c1e156200bc85d0276351c3ef86b5002d033634b907506b620a41878320804b0d6c84a401790ba1934260806900ce01940318017004a03344298c57162a318c63083b510ae35e476c823304b5215e630803d0aaa15ac1ed824f0ea6313c3628ef690a7183c768884e8c1f165c2c9885710a6179c8a340cd80c601a4209848100ce183c42b80cd1fde172412d884f05ba165c306460f8c1e451a615c849019202ec0fc832918551f6e03480630e821d0c3a3877b0fb61e946a3885d09be20ec6c591450a6d218e5bb8862a2c31d441ec515f843a09728aec54f1e35456e011801709be04ba431c84910ba218c2828318a2b3196c6ce8e0ca2af18fc1a24f098c7218dc0b38f3d06a23c226d8c21d04b5340e27b830f1a05200e6d88802a2ab0d441a247ef88d207fc3f74c2b80ca20bc6158822a2a73c3c424885d063219942828862a28f018c183806704b6005c0128f45228e170c119515187d62f7a8a7c4d319d945360a381451651053e07280e9029d3e1e7c3806ca2970c3c1ae831ea29317846ac51478b8e0c0430c4f15869e3c5278dc5c11e3545161e6848108253e0615d8f80a23b16ec88e4eef813a3bba7f5c5cb1fd534de0e68d3698230d3c6084af181ba2bc2669c5bf19a5416e2e5905a86d706ac1b547ef8aea1fbc60442ef85fe0bbc06a4f5b82423d6a8a1c6650d260b6c7e85141845a225a2fcc6690bf21a5289fc56320ba332289ec5190a8144ee07e8e06a27307bc89a5137859e3e7289ac37706ea0352899c5130a8141ee1a6907a88a701ec0408452a26301f404084faa25f064433f512d884e13ea87bc07d00f602e406190f6a25718dc31c811a80430d4406180c5070a0082894c0ed0145004606e8010a24f036477e4b098296051458451258186149a2bfc57f0c81448e1aa81ed034544861af8d64a10b41f48428032a23f02fc801508383760e02591c055025d26b64d689c895f706fc0cd41638066058c841487999b62f141418d048f3f1e7c591887915f544762ef85b2a23701f403f8348a233170c2b251098102442288bc1cd068944561ae88fea1e7059487951138a4e13e2888c2c9059e16ca887c2c904f5443602b85629d5b010c756510b838a0e02884c3bf00650f1e1e3842ea20f142c28289dea1bf02f486f510582ba06740de811a935b26b41ae8998a2070d7c1c74e438a92170c6ac85b7041a390a4eac4b70966275287fc16109ed42160928163210925e687f8978a20314144d450f9822a1902721c5b70bca09ea337c0511c851946328866e962f194458b4fb385b209024d0d0f920f125e64d0836512f11a261af86891c320cca4cec35f1f660cca4bac99d06ca25d287fc36106be25c287ec16109f543ee39787f8821f04340878640a1f307040ce50f783f2066a87ac5491fd317047f440918122067a879c4bd09ed36e64768365120115a61ab85490b8209cc2d990f10ad2059c6dc8e4f068d15a62b485c104e60d5c04e822d055d43c632590ee8ad309cc2a485c10b6e16cc23c8569085d43be2e08d788feb009c3fa50ed896e3572875c5930b2e257a874c16709f5439e05f80bd0709095e16b8256a1cb0b341c247f5803204bc3fa50e38cb635fc34250e19fe21a1a312c65b0a1612dc3128684a1bf030429450dd86c2384a2f5c3790bd61a5283bc37920ee0d0a251c4a30922035286dc6051ab5436632d813b1e2235fe6bf84d49857077c09d8c2aa1af0ff42c550d585b60b5c2c450d38b8a1152263c145098d434638b87409c2f385c24350718bce33ec30c8ec50c2d2eee83880d48f2712dc3c984ea8f8b2eec3e250cf8cb612dc28586250d113db67b686889c8b014c72244c587a213146cb50cd890a2c4a865c35b1c25432632286b0a1831ac45eb87412181431e3d1878921451e4e3c984d4a18b11dc290449f891e127a155c069055512fe01884bea1871ac43a081df17ae430627f8f1d1fa142fe0b39084a17b1e2c3e950bb8a0214c285cc3c307fd3cee79d8dbaa16f06740cf90b5809a04ba79dc5c317be15942058f3aa16704ec6df81df206942c627f84d49a9b121479a466f9a9a19ba857cfaf01fe034c18650ad822a050281fc647207d42ae7f1852ea15319a434a4dcd882a37323e4c2e30f91182e171860aa14f0074016812ea14b01440d050a3896e14046cb50a1848a162a7b2cf65017a06fc66a4f6586923d941a2509f85c6182284ec3cd1f811536018854ca137174430450998182149a84bc48109fe14ba84ac4ff0d2d424e2e1856a872b077c1ca477f88761dac3bf46a58dd61a926c7cd8f0cdd42460ce81a101de028a7e4c4b51f91423e117856a9fbf15d47ef508d88e2107c226402180fa0084841454d805a12fc2a6508ba0fa0d0a844c47708f240c2843c5050a02252a066c06300d202ec06684af082542161a89079068a06fc0ce5083868a) (ReplayFast.packedGroup 6 0x46c62b98238a08b074c5b045998ade46c47c190450b3127ee03b89faa35b2d3c7bd8b469f0303ac3a7c2c50e9d2b3e2b88883159d3aee1298b5294332d742b682b71106286c369845b08be11745ac8b6316be32245a48149168a072c50c4883800600344414c89838211ec03488070be2322406a4ddf80f211643694c8981ea2b8c2c08b4d0ada070450d8ebb16aa28645a2840306362d5c6448ddf1df13aee23d8e798d2239c250cc13f1cf2044c2bb479d827e2d122edc6810a4d141e75d823883a746b47c0856f0576116c0e983f70eb61e742ed41d3801e180c15d80eb08b6018450c85db0e7a1d7c36e876f0916074c2838bd6a35b0aec390875f0bb5461e5a882bb01d61d3c5a69187233709145a9518796a22d842b7860301d62d2c01d806d22271b0c3dc903396ee16726bec4690b522d8a5c0cf7f168d26ae2e28cd4902f2e0440b497792ee26ac1ae899692df25dc1b0835f12dd26b6619826092f325e44d64c3b94960a0c50e4b6d869e35f25b3cb67050609fc5b64b6796ce0a0461d48a7914e048446d48378b0211f416c883707fd3f3e0728fcf1005085e018821722320fca7f8c3b51f053f1e5708acd0aea2a5279cc05707e52bb6028864b0c9a0efc8cd48038866200a567c2c50da52a5e57682ae95232a442b88573159d2a4654b856f15211f5e33385df0fad35f66be81c506853c4609088be9ac712d479c84e8997b43243d049b58a7203f41d281c103f1269608b816e9307260c4d2835d136931d62dd91110bca186262cc35502590c662dd8bb90bc2461c818861709fe14e418c4c51810201fc7574bff890a14da229c5c907de114a403cb77100d2bb600c802915d92f761cf836297a73fc47884b2d8b8219fa576c2fd04652bae2e2903290ff031c061808100fa444a435c28305022ffa433c5c705fa186241fc5cd1ac520ce040807f1f8d167e01b859f22c61eec3624807900e2182413ccbd02923142403c83f018a030c03d8027003201f44038aed18ea066c1a8812f06fa2f7457591ad1066219c41380c3004e04fc435887f06c23162413c0c3004e04fc413835f18b22112575caeb1fa12bb641f80c3017213840fc4807907e030c05c81f1100d20fe06280c300fe01f433a8f0b0c7219946794807907e00640138129100e030c03d802700fa04fc5e9813b104d2bae06380c317ba13742904ae995d62cb4574827f15d92cb614082831659316609d850b18b146e6126858aa36f0dcc32b51b5818a030c32b837ca367137c431483f89be20fa8d8cb4b0aae2d5a8d7c3651bf5449606391249e17195c03f807d16552cd61a98f0a86c701fc03e836316570d341a34aeb95d62cac1428b34a2ef19a42a79176a35b031c061852887e317241f84d9d805e12ec27d8d9d09e92eee1ab8bbaa20715240178273062e3c6c7598d7d08f205b42174c1184e60d3c60882af01e20282870c35f21c2440a6b9c28f0e0d156e6b9855aa34f469c49e51ab8c9225928d4c6790c3d43ae23c84f492af43ac4ab859512b1469e1e8892ea34b13cc3cc51a381ca038c55451a19c8e161a5ddc2ef1775467e0ff82b7047146763aa874ca33711141f94eff888e3bfa7e5c5451f95466610687d0a32f10d47d85195805a09028c9c64910c1464689b8616a31f19748c6c3651b9d462e2e091898a9e16ca8c3c5bb0bc2185c8b28618a30b33bc62b831b1a39460e2a791818bda16ca813c35d1a860e341319026a2ff0d746b2517d8c9a358a8bdc4ef0a4145e61b983aa99ef13ec67b84f4a2ef17b42c24ecb879a3b2a89bc47f226d45d62138e24a22f071c88b472381c60ad4100803b04fe0b94391821ea2e714b40f051718cfa067a8b2d0311d8a36826bfc4b30cb638342828d7ea253011c894515b809e3d42197c365061e0cba8a0c5cb228144762a7911c970345948ad8b80a2df17242b5516d888601347a8516b8bbe3bd28b4c07f05aa44ea8b3c67b033945960bf8b809a2b34542b98ce29d9716f42b14c89858608ea4e3c573109d267e03b8075191125de4e3899f06ca25da3a7c4691d9510de01e83b7086e1d3c8b1c0d900d9135e89a869686431cbc3c483210c52135a7f8cff119892e065ca81791701456e0be8c6c97f301041428bf915e1454e0168128a28f0b5c12d51458b7a19fa730c5490b7a398284ac10702b139868888e609fdf0d540cf4fb99f7209ea7d1c47709e609927afc1c5067e3bb2782c02d028139567dc8d929c6338c41724be182922f8271cc3bb08c20fda198c30f066136760e3816e9613072c6f7411f823e2c2457c4b7d80ee01d45be4713840209fc3894d4796a22d2c7178b4e98c308242da4c2b828a2d4a5ecc077056a09fc6eb49c38ea61b42467c3570b823a8a463c8cf03be231a469c0f5037a07e2465d079037a0672431c049025d215e07a81f890a711d41e083fe909f3c141fb800f00261fa2424c8491386075c465484983be075446948418b863d12066c5bd019920ee1d7882f8cfa187a414c51309ed208e16c8c3290071164244480180ae08ca395c6650e561e14190802509a91f7e23b842e8fb716fc75147d78a9e161a3d5cfa30f56156a3e8c05722111eb62218f5e8d4b15d42b88d248c4f19746ce8db68c1f0d441a28633077316fc7de439b81d6395210dc05b1c71082613d821b0b61048e1cd867e823f)))) (q (q (ReplayFast.packedGroup 6 0x477e2bc8b45016a00bc01181b507fe15b42048ae30292100c2038b4916ae2d745b08c89007a3a3c74491d9a3922d445a686050b02086c30e8876a393220c3f14e898af22d1402e80b5005e472416582cd05922d345aa8b4f036a01dc74486d71d1e47d28e4c579168a008c01380c90f813a660138023019203542bc8b45005e286c0db81a9035e2d7c5a48b471a8a045c74c4f03a3d62d3274cc11507fd3a263858e99047938de374870b040e37d618d823698573a245b047d588ae11f423f847916b22d7c5ad84e70fa9160e01180270192035c74780d508e62d722bdc57116c115e60648dee822b15ec2c18640816b00b450d82b3016a37d45b1824118562d1408981150af130ae01382b3004603246fa8b63005a02d412085ef01aa17b471b8b59185603242698b5f0a4e14ec29c91eb020130ae8de824d18562d22754cb5d064a03e4726d1d9169138de05a8e371bea2d8a71bc02f23bd37d605a82bb23d915fe12085798af215fa05acb4d057a2d3c1618b551c9a0cfc71b82c516c6032405a8b5f08371a4475484bd0a5102d65a682bd169e0b145b185ad16b60b0c5aa8e4d067e2d1c19580231bea2d7405a810309ce3c0c3778767083a106c1dd91f90fcd39365a682b716a2032401382b31c6e0b0c5aa802301aa0af45a7802d1b260bfc1be4e37969a0b0c5aa82b3019238dc1c382c516c611e45ad847d16b20eec23f8b5f057a2d3c1618b55016a040c195833f168e3c0c3748df7239138de16285f316c537d61628b63019211cc7264ddd8d2618d42d8484f835a38da284c571058a08e438787770e7a14223e0d1cf01aa2b8c3cdc0fb23e11d6e2b685810f822d62390c2cf1c0d1b4e5a782c180ee09fc6ad40c9909e2d74064845d16be0b046fa8ae28193032457182c18f363772064c75b1692032403a8b470386478a064c84f16ba3a3c39080c9169a069416086d28eb7213c5ae8e8f0e4203245a681a50eb606ec0df8ae3168e2d5403a82c30da53a3e07280e923f91c863cd8b590e42102457147218e4203245a682c185860b045aa47218ada1e6c5ac81a508062d5c01e821b00f21c823cdc0c9169a47a45a281c916aa0b0c4278b5d037a2d240748e8f15c6116c69d857516c6213c5ae91e9168a06f45a480e908b6070c5a38075034a03245a6805f03922d5416187a70ede072c5af852d1d1e2b8c24384311c6e17f405b879b01a2033c2b685fb0d02143c27284e716b6086c132803d16ad3a3e4278b5d08b647a45a281c3168e01d40d280c9169a017c0de8b4901d207245aa82c30dae37dc74751e9909e2d7422d80c9169a017c0d291e9169203a42698b5f039a071c5aa8b47058601d436b8df702922b8c747c40f16c23a3c5ab51e98382411a427c84f08222b8a427cb61109e03845a481bd168a07048f48b5e909f47cc0648b4d034a101c5ac8573109e0b0c8fd8b54a3e737d45af8467159d47962d68b5a9beb072c0e091e48e43214c5ad40c9834a03245a491bd037607040df8ae3168e2d7c5aa807516a609241228b511696038c15c803b0e4237d2064c0c923e537d65ae840716b2119c10d40c982922d145a98245169600ec0e18b4700ea09245a881c916aa0ae40e58b5f01922d8c07081a51bea34f45a78d411aa215b45ac84670d4537d66fa8724a3ff039c07191fd969246f457151fb839207348238b44a3cf0aec8f351f988062d628f7c0e50e43117410d40c9a3ee2d840d280c9169a0b142b88721168a05245a481bb038206fc5a38b5f16aa01d418d87e301ca2d748f4c4d3159f101c5ac4721858a06940de8b4901c22b3a064c05b00d606948f780c905822d145aa81c3037a2d1c5a4807501c21e9c5a9872123d147de234845f16b247d62038b5ca3df47bc0df8b49029247ce7498ae2a3df3a4c57191ef00ea2d1c0dd91f182922d228f7cae316aa0b1c0d2814916a62d24124824503822d445a58b5f01c600ec235821aa3db2d448f5c24916a547a61248b510716479e30082ea858306fc8f340c981a202f40648ae305820b1c5a78b550aba479e0e491e59692478e0a48b449d1301a440380d51f160acc16b82cd169e2d345a882071d1208e4387873d1d691426162845708f611bc23a85dd16be2d745ad80e51bbe142424551e181ca086a8efc58123b711f41ff51c181f6399220cc459076e10622cccb57076a1662822c24b208a2d428dec75b1d2709345a9475b8eb637762048b588eb73a4c5af840f16ae47045a68b61100e03d40318573076a119c1fb875b1bee37743b9875d169e0b548ed8b45037a399489d847916ba2d6c8de8b5123bb03ac3028802a3b73a4c82351c196c210442048b5d23822d62744c8070ae615c45ac8e8916c540163019004a1f304fc08990f8a3b3052457151d7873a393a8eac1490f39474e269879c9c6f117471b4ea9839a1a442d68ea8a3a33aec5a551cf80c603dc06a51cd80ee0afc36b4c8988b6116422e845f16b22d6c5af8b630102214c89b8c8916a1393615b82bd16a239345a751cb88e61a4429c85269d27018c07a840f03822d5c204841116b22d741da845b16c2201c8e0847f01aa0acc16a82d9169e3a4c5a651c987ee471e2b98b60970306dc0d98b811689471601d91c381ca01b28e0c40f16ae0ed45b181d30bfe2d441288598a37f2d448dec25516a546ee07586050915) (q (ReplayFast.packedGroup 6 0x3e440391bd1692018c0648b590b1a10345b1847301aa0b6416a82db169a2d3c5aa875d0e161c9469e91d0881b2d642bf8b5d16c2180475d840d0b31163607c8b61100e018c06485730ade2d345b182d91c0d15fe7448023019215fc3ce4583856e116c2b991bb0ee637dc3858eb88aff0adc8ff8b61237a2d240d4840916b2116c4e3452188b63a3220ecb510c0a47fc120820b04262d2c1738b4e8837016c03c82bb08ae401410d87e7006a0ef46ba436d88062d5c429803d16b62d848f58b510c0a3f3a165c7650eaa30240098f82847b12048ff8a1884772b8c0b2c0e1169247fc5a88e8f16ba03245a9815b875237f205ac0ff0e41008e50d85db16b2056c5a381170232008c234846708c2116c5b18b5f16b62d742d486410d1614e4292402385962d3420e8b5f0bb62d6406480231d1e47fc2c18b5d16a2034c29c8c2b059e0b242908b63169e15d411e858d0f95008e2ed8b590af22d141658b4d083a2d7c0ad8b470046009c05a81a9036a2d245aa91bd0a761f045718b6302ca397c5ae8f8116a23e741d08e1482cb14ec05f80d31ce21e641ba81651f8902d61658b4d0bb62d6411d8b55016a0b3416982db16a22d3c5b18077040e3f7a05ac0b508360db45b140b585962d3411d8b550bb62d648e382cb169a056c5a38579168a017405a802d13f61fa45a781ff067e3de47bd8b4b1f3209f41c48dd716a108ee2ed8b590af22d141658b4d063608ec5b1841b238e02d416587e3169908ee11d82cb169a176c5ac80b50aea1f8c1b6c5db16b20b2c5a685750b9e10745af815b168e008c01380c900ee01e442a8b4f16b611dc27980d521be16bc2c7423b85962d3420e8b5f02b62d1c2ed8b590192034c11d807700f22d3c5ad82d509e62d8c29485af0aea163c42a423b85962d342bc8b4500ba02d436b870b04762d8c16a8dd9169d08ee2ed8b59016a15d411d42cb883a2d7c2bf82d1169e01dc05a82cb16a247fc2bc8b4500ba0b5c5aa81b50dba1d9c3e586db0e76034c06486a316920e2c0da85290d0204ec1b647cb82b62d1c2ed8b5909ca13cc78b8b5a8d4715fc1688b4f00ee02d41658b5123fe15e45a2805d05ae2d540da86dd0ece034c20e8b5f02b62d1c2ed8b590a761c243cc8b5b09ca3c5a2bfc15b168e046408b802d143615fc35187cb15c6176c5ac91eb230d15fe2bf8b628f97176c8228b588f8311fc73c470988ee4692351c41d16be15e45a28023004e03245ae84711d51160e01180270192035c74780d508e22d7220dc07700f247945a7436b89a62d620adc5db16b215e45a290470f82106c2c1857902a644ac2ed8b5902b611845ad8d7d0b15056e3518b6306d62d5434880270f822d443848023019247fc3e580d50af22d140d7807500ba02d40818e270dce0e1c195815b09ca437a1b5c7c116a2160c5a68579168a0c6c1b547c18d462d8c2bc8b450046009c06482cf0f821f2e3518b630af22d142ed87cb16b1106e3518b630af22d142ed8b5908361f2e23f9046883b176c5ac857909a62d1220dc5db16b215e45a280c902a61a8c5b18b510e1210742c18b4d06362d545a99047004e008c017801b0d22393c1c3839720fa106c1a4441d96a20dac5aa86a316c615e45a285db16b203242698b5f1d42472c602436b8e1247fc3518b630af22d140d780750bb62d6402e80b50046009c06487cb1c4e1b6c1b587610e76134c5a78b5f0faa03542d68b5b0776107427290df0a421a0429d836d07162d223e5c5db16b215e45a28023004e03248244709a3fe1a8c5b18583169a15e45a281af0bb62d6405a81030192034c16d82d516aa2d3c18d832d1c6e0dac0ad846709ca2d7c2fa85288d47160c5a68579168a06bc2ed8b59016a15d423486a30e122d448ff8e9906363a4c5aa47098d46034c2ed8b590b062d342bc8b45035e040c06482c9059a2d3c5aa832d0636134c3e58e9916be1c2474786e716ba2c440ad46a38d4615e45a2813b1d33176c5ac84690af22d140d780b500ea160c5a685750fc51a8e2ed8b590af22d1401180270192035c74780d516ba11c48234583805a160c35191ff16a23a0e16582408d47160c7418579168a06bc03a85db16b202d474c8b6316a609345b08ae30ade1a8a74cc583005a3eca741c5db16b200b42348fb316c539ce34890de86d7176c5ac8579168a01d40d78103016a134c5af805d0db61cec71386e71d8e0cb4741817706d60e247398b488b07054c2ed8b590af22d14011802701923a6416c85832093115c22d8ea99d5203522c1c5790bb6054c74c82d90b0615b42bc8b45035e01d42ed8b59016a2d4c12686a315c53a6689590490b0a18ec08d4e93859a0b4c5a88b4f23fe27ea744ce93169930ae2bc8b450046009c0648ec501fe2d54723831b1699176e2bc8b45027615e45a2805d016a176c22b847b08ea11bc23e8b5f16b62d745b181b700f23a3c36e877708062d5c5b085ff10051cf677b8007046d176e2bc8b45005e032450d91df16aa476405480b3036e06a40d78b5f16922d1c08b81191d322d341ff85db0aee0c94387cc2b16c5176e7448b51016a00bc0648a1b07fe15b42bb823b16c61c3c30187770e7a122c2ee852b0bb53a6616b8e98a3b3477c5aa8579168a02d40178023004e10241ff8ae30ada0524201840716922d5c5ae8b611ee600f47478c8923b1) (ReplayFast.packedGroup 6 0x3a476e40638bf611e42db403588860292011c421001f16fc77a4007888a3eea001c579168a018c57191f10006019407d8b5105722d5415d8b630af22d140038b5909a61f045af400780060ad45a782bb16c60adc6a88b4c8007019405d8003000e322419240078af22d140318e4c800715e45a2802316be0dac0118003000e2d3400780650af22d140318ae302922d2407d8b5116a60e7c873824516960c9406b805b065240c45b08d510c0a1b4a011c003000e2d3400780650af22d140318ae302922d2407d8b5116a602fc064839f06fa09145a5832501ae016c29d8e4f03ea2d8c30182c1169e0cec8c390bf1b122d62007c06315c615e45a28b5300ca02fc064814916920e7c1be80fb064a06bc0db8b4716be0cf4727800f04762d8a007c065064a15e45a281b716be06bc5a3806315c6286c1b68d450229001e2bc8b45000e2d2c0ff80230d761d9411b8b530006019406b806315c6016c0a4813716921e9c1cf800e8047001c5a5806315c600ec03340078af22d1403280bb00c62b8c011814916920c9401a86bb05ce2d5c003870b00d201dc03c8b4f23322d6a034c06315c6019406b805b02721b5a003c0650af22d140318ae302922d2419280350d763a6c0318ae3000e470a01ac00300c62b8c2bc8b4516a605245a4839f00ca035c02d8a1b0eca003c3d38137035e08dc6ec8b4703fa2d3c7bc8291052a19fa007c07700ea46b2001c579168a01940318ae300061e6c5a8400380ca035c0318ae300b615e45a28b55036a000c36b870b0f4e1aec0078b4d06361cf2007c579168a2d540da806315c6016c03280d700061e9c35d800f16ae01a401a803b1696082c03280bf017602e40318ae3004609042b6803322120ef45ad87e116b101a62bc8b4516aa06d40318ae300b6019406b80030f4e1aec034400396aa15e45a280650176008c03b8079001a2d3c5ad8003169608343e88b57001e1aec3b28df523362d32007c06500c62b8c01180c905ce0c940b2400385ba018c10e825b00ca08f45a4832501fa018c5718077169e003c00182dd01ae35042b68b610c0a01b435d86c30eaa1d7c39387b90eb60bac2ce8b630c3a17747088876847b018c571857923c501a60318ae300cf019406b806c80cb0aac5ac806500ce11ec5c08b5e80cf0aac5ac80650af22d140da8b55047a03240d78b4700fa01a40db8b5f1d861c3a032c40d169e01fc11e82ab16b201a40328067169a0adc0318ae323fe016c06482cb0dae01e45ad847501aa0b545b1841b0ada220a20dc067169a15ec42a440d847a01940338b4d056e018c57191ff00b601dc36b82cb80c62b8c1658b5d0d7e0b9c5ab82ab23f10b9e01e91c285970aac567423d85562d648fa806315c602cc1558b5900ca019c5a6845916b608f442942ab8046032415580b3027e0b2a09bc023019204dc3ce42ab80c62b8c03291ff00ce2d3415b82aa8273008c06481390f390b2e0328067169a0adc0318ae323fe2d145a982e70ada34ec3f0846716b62d7c72682cb16ba14f438489b5034239d2173cb4500ca019c5a682b723fe0b9c5b1857508d2215409d87e285cf0b2c5ae806500ce2d3415b806315c62d842b987e116b616b45a7875d0eca1aec77c840b16ad0b2e0328067169a0adc0318ae323fe116c155d1c71a7508ee8c38b5883a700ec03686bb1c023e12033c06705a22d3c16c8b6300ca47fc5b0860123360b9c5a5406780ce03240e98b5d1bd62d6c155823b16b10aae0e98b5d00ce032423782aa8477074c5ae8067019208ec5af84710557201c06a423b83a62d740338b6100ca018c57180c9100e03542398b630ade0aec5c087e083a7019c03282dd01922d8440380d5083a018c5718b6100ca47fc01180c903a62d642c0847b08ea2d8c5af8b5b047e04fc11d841a83a701940e985ef16c508ee0db8b44847300f47e7406596a201945b04165a3aa2d220adc1ff0076470c11087050d8501967818065100e03242b8857316c62d6416782aa80cb018c571823900ca019c0348b4502ca2d345ac815b10ea0c6c5aa8b53049e2d2c01d806d0d760b2c11d8b62858b00ec3f8415b96a608e40ad806900ce16245ac8065168a08ee8eb904682b7018c5718067169a01a45ac8165004603245aa82c31a76116c8ea8b5316ba056c5a4423984722d8c403806315c603242848b4d058a103406a823b059a2d542bc8b45036a0c6c8fb91c88a131424403806315c6032472383fd16b2090c5a581650afd14262848f028aff018c571803b004603247668b5b08ee474c5af450984722d8c0318ae301920b142068e4b169e08ec3ae87650d7614245ac84691a7514260318ae300da00f474e8b56881b0b14403806315c603240698457081a34ec5ac87c308f611d45ae8b5f16b617fc6ef8509036606e41038b4716aa2d3c19f8f9903fe2d2a206c063047508e6403806315c6032405a82cf16ba0354747845708fa11e423f8b5916b62d7c72080791bee3b3401d8b4b04862d342f9806315c6008c0648fab16aa47541c283a11691018e8df8ebb0b1a2d8c40380630afe2d7407c80c9081a11bc06a8b4b1d122d8430082b323fe46f45a4857103fe08e46c0870b04fe1c945a787dd05a62d522c6c80700c615fc5ae80f90192103423780d523fe0b748de8b4905aa0b6c5aa838b1d76351a206c57f16ba))) (q (ReplayFast.packedGroup 6 0x19b27cfc017225a05b479084270b760cfc3e085b51d861294047c08f08a13256139905f0521029e0538c95009a133a7cdc0a7192a013c3f14f8fa2223e36078830c9f033e0419f912c9f0316fc213823d0b6a153c7504f5f9e4245d431d8427047a3d7c27c4f798a2618ec31a84f50b523cfa6dece252056169c6de4f4786a23d1a7adc317025139f600b8e7c9ea717b48ae4f3f8a261a4a78bc2c10b613c461bc85f50d293c2e2a887de819716ec06547cda0ea18dc3e684f48127024c22846b78d6e14da66ec5ed19b93c0e0dd818703e1217619f8172802f005c42e47ef876a1fba6f3c3551bcd3bfe0a4814513f13bee32591449dbb041c272815896eb15cc5ba4ed18146066a763c5c122f93af60ce8efb03353aee1ab82a89d730d847b84b0ba13a2d4a1c9cb0b072521765bb885c9d5f2f6c60b84d318393aa61f58b52802f138400b409183d2024274dc63f1c223a6613c83489d2701548524e918c8a4032747c64106823ee2746c5b10b6e0b547dc4e89861e23d273ccb091be23f42736c3e720c9046608c90909c9f10d43df4e4d9a623494725c4d318ad391e03e8fec9aa3421c6a889409b3f367c30c43878d260e1a1ecc43900860ed4290919d07b12e160398079170923562778477078d233646a850b119938de1a783429c5f272428589bc93af191432389d69c2312f425d80328a531a54294448b88be180c2454e0781f60e841864e038a9230e44d54dfd852211e478d4df5817a02fc289837d0d3137ce2e0855304e216ca6efcd410b6537661a782731c7d36760b684bd023535be03f8d6e9b1301d46f94d8183fe46c26bec1c5067a26926a8c50b12a9351e28589e89a8b364484b8f209a770dcc1a6834291d316ec30c48e781ba38ba435c86b0005239647388e90b222392680c695226e1a5a67bc077056a1b5a5d8c07700e62ec2115c5cb0456416c6644c2788a2309c2264cd7818203440f84cd188f2099264bc427001d23462e786a291932344464473f8e7e0e3a306c4850c191df61f38b528dff17b477a40258d621e843a081df004a1df2110c69b0dfe0882012c0250a612ebe0aa8bae845708ac2b14c899e2224fa623c027025130e62f88ef484573ccc118856a844b08941158032985704844824c09917a048449e48eb86c20d7c4754bbda22a244a468c1df11a12ebe7528e08973f0d741984b8197f6453461a4b7d8c8e245a15fc2c3057e337a5b3cd4104820b640664b63822638125b0c3651c192d7e1b28db696bb196c331899893cb441c4f24a1981fa28625adc2c31be92d6632d904096af46dc7854423884636721cdc45f07351a7634e8c12802306c4008462b88c218aa033c0ff00cd2d560de8dfc8f5b00dc8b1405988da1eb2015c5bb00b10086015802089e3064c27846dd830e1b725a9c5bd1da12d462dd916a969f01cc5be4175838605d25a6c0f31dfd058e1a88162935b199c2c346a180ba1a8234ec69d20e118260718ecc8043006401045d3935a097a160c4f305810846029821087330e6433f44e98a5e373427442e185c2174c30447b38a8a408c2c887b3175d2bee2828afa94b7296c80e4b4b8ba2181a5a4c505235d2d1e09d8b108bd3146c2f448978cce225c1228fe4968b0d547754b27838239b2588c365061e456257dc1d917a52be61878da695ef05546ae4af58b9a3cb2571c64b164d2b3e2598a1b8c8e3d6a359c1210d652866239813893f715142acc3d120461ecc2ac4827904e2cea4e3c9c701aa147426b49c78a363b4a4e1c4a709c526d61f38bde935716dc2d882d50bf5220e8c8861e90eb01dc701475f8ebe2d9c5b541f981f607e2439ccaf187e052459847f185ae09023f4c545175d1cfe39f831e8fcf12147a947e38b7a15aa3f0c34d22f11f7622d848887af010c1eb89c301111f5611e863b22591676030859c8f970d7c70647c19cfa3aba3dcc305076519ce16d81cd0d2219cc34881cd05b611fc3cec52902ce0e1a339c19f1fde19ca308c6110cfd1e6e25c842719ee133a11dc549047a17242b58cd3009e0a4c11d45f78cd2145c2fb86928ecf0f9c8b7475f81062d9c61c8285188d1d7616b8ec88eb722e409089388e7b03bc052473b8cd21a5a392ce910d2d1c8657b8af904fe2bd2389c0e707160cb4389470f88da10ba385c4631f1d1c260cf804d03390686029804f03411c162e090188ddf042c0b846dd821606ec0b844f181de028602680a089d7140c7da84ea855f16dc157847909e11b6e2dd85c106191b4e88389ee8d57145487f46a38b7e21ca2eec4271d9d176e2a9823c8b3b3fc423486aa81b7010c06d817b1f1a05622ccc5c71355163e28f81cd182516362e08273069e0aba2bfc5e10d2915ee89f905d1e66332484745798bca3af2284c1d51b5911161ab819c883b3474682832d192d106e017801f0251103609088b4877b24ec09088ba86db24cc1b5c12111650c9604084771f3502ee05d8bbd173e09fc5db42eb8cfa0eaa165cc531836051c59f42c1838e4312155c3551e7d0a560738d5a8523170413985b6847b109c76a423b813e03cc6c8423781e6027a0b2c45d03721e9a09cc2db1f3d04de096879e822b0d541d740c988ba037c21a84e702b21bbc37587670d9a105c0048088817702ec680828319ad02ee142828119a101a60e28afa80cf0b3c309830c80cb) (q (ReplayFast.packedGroup 6 0x1c3a1e3c5e1078e1a4a80dc6690bda406a752c2550c3d340e187865d0c8a19dc6fd889b0e7213fc2588d029aeb3a9419748c99aea23227e5c6451f951ade0ef86b6a04f1ac433b87410e72409a8a6c6ab01a9406e2a78f891aaa161a1c2c343070a39f61a181c506912ce66df896c95ff1d7c0a38ae893372ce48a68afe818b154c06249738a9e30e47cb85b692d725ac1b28361133525ae4b5835f12e52d062be9164818b39f4062807f237925e65bb89788db71b6c33f47b182ce12ec21684fa8997034c80d44c38d5a132c7e087b10985260e05f80c10bf5031673e85ab0b4203145a04975859e0c321fcc3c107f226aa4b6c98312ea0d7c1b0896c9d070984741825ca37f16fc76a91bf0b613ebe2df84549aeb075c0ea89c097c3033c05e830c9687101c2a04b418aa246f46ba85fa9637109476a49e5881e097a369c6d30a022792577c4731f5d150e57f8b4315de2c6c2a18b41170304140644b399702052c5f04b37965e2ce413f8b36a29b453458a51c3a3c2086c06c8bc29a4f470c2b885731a4d470e673856f19e1018e03185b2a37f0b5413d51bd8b6616d40408e7ca37302fc06781f293e7278c28589f2a36f37c45848696a2e7173473b47c38f8615026eac0d31ba945be07e84ae9a67349c67885731a65156e10e855aa20b0b6434a4a978b8e01fc03d8a97055913a628084e89e67049c0928f32a10345bc4aa506fa0de3faa83ed13b0c3d3b466f78f7f1cf602f40de8ed09f9307547e45045828237bc08991049c0f0dcc83e448b81d6122a5aec65516b9085e105821687e303a482243e387c60fc242ec1c510b932561a78c948a970b3470343e38a960f8a5c2c0751709275e32189d6855f0abc2d94f8780b63e1a190c663064101960d68064842f007410b40c983660322608c5c1182141160d691729cc322647304fcda10241127e4c1df1169015602a83f29f27179c67d83751cbe18721bcc37b06f23e4a7bad1b908253d3e0f6912302163fba08cc641021e046272bcfcd1e9e39fc7e44753839a395a14dc29b1ee90f6e6f78df1037a0eb200ac0150ea60f6a4c9c9910b26264a8dac1d70a6d46c62388473070d46be1f58feaa35b0ca412f49d98a0a27628a2c16b12ee13e431f911692ef05ac27d496f92de25da6cec3290ba530ce18b8d9c93630c1c130825f18660b6416b9144934726c41ae89a2a34b145472c519d86ea44ec30e519ba1e608ba8ccc12d000505a6708816909f546461ab8ae2a30f476c75b869287c70f8c8325181819a3acc2f9842ea2fb02542285179809e014c0d1422f845e089c0195175817e034c257516f92120d7c48d4cc9900e33247998562a2d7178c1325169a3b6185a846c1d5118d27ae28089ea8a4f42342934493894a124c06a5165a132309a6a3c01b014527666a389d8a2b31c240518feea28b0bac30c5099817a426289fc5bb0bbe185a89dc497095603527a6cf4d0fed44e63bd90229d573aac20951378cfa186289acc5302922cfa890c5cf1b9d445687990b6a21712dc2858af69deb1ac46b287f71de94426288842b09e9363e0928032962f141458b85ff1b1d441e15c8164a1ff0b8c89047b983de1ee200bc709002d2d2632e8b48a1bf177c7a250c586ae02740cf50a583da045277ac6010d0d1bb62f785f101a911d62f786ed08ea3bd21e3c5e10b760f1c2bf4f178bc216ec2bf8e6b0c7218d478b8344a13b19341aa8f269d9f19342f443c7878e3b3a84bc5bf1dd5423e0ea8b0085f7170479642ed85da0bec06a4edb9db61a62725ce4b1a61422e1d08d00a10f0ad466f5085803a09ea83ed1b5208141c688583810a321a5a82fc3811fdd3f6e3268b2c9ca70d740ef8fdb15f11bfe21386fe9b3336647948e5301a9396e1828e5a8f9b144c3e64e9b81e2029200bc0171d3535be00b8d6e9c8f005c7234e11802e3842108c0170421340600b8d00844b005c112422b802e08aa50cc0171431271e00b89c69107005c4414e59802e39623e0c0170f810c9600b83249b33005c6cc4579802e15e26f5c0171bd51f4600b87d0816b005c05a4139802e04e25ddc01717753cce00b8f329cb7005c72d44d7802e135a824c01722c9398600b8e60a08f005c8b45045802e422a177c01705dd410600b9134a057005c89c5019802e44ea806c017226d15ee00b857a82c7005c0b15005802e4212251c0170945127e00b849e9fdb005c83e43f1802e0fc2664c0171991157600b855c9f3b005c7ce4f8b802e3e2a7c9c0171f253dce00b8f7285e3005c1784f01802e3c02794c0171e51397e00b8e5e9d87005c7614ec5802e3b12733c0171ccd35c600b8d7081ab005c06a4d4f802e353a019c017006517a61a88f268bbb076486642098b8a178421385dd0d46082431a82d30afd024600b83550bc216ec5dc8f270c5a18bc2f4857f0d2616c489a84f3061607a48b380911fde45b430d4fe58bc239ac34986370c6a13dc7bd802a9ef317842898f3f1ef239ac31b802b1ef620a2776ceed09f13f7e5cf8d4302a6098c3ea4fcf802e19a42fb84d69f8b173480c4fb58b761a723edc3550fb53c2e2df91808dff16fc37f43c785a608241e38e549d9f3b3c785802a9f67005c2dd85e10c2e032c5dc8ddd0b623b1431a857e9da70bf406544bf805a12fa1e3c637078e235476945b98a9e17b42dc4fab8ca6) (ReplayFast.packedGroup 6 0x3d54183819b024a109446385250b860f24040919b06b111de118822900650d6617e819b08ee3e6432583590c22033223bc19b024a109446385250b860f240409025045d066e2e1896d223216a430b41258b8615242b285c307920204092819a85332dbc18d8ba2833713dc25e822e824b0c1c2798d4b0b8625b45ce86170b520a642d68081118e10945ef83bf00ae11dc0e589d9079a173c441829b06b208bc128824f03360494474882693b33fb41a5447788ee020472c442592da02042e18f550c2e388c23c85a917be1594132805713b213cc212854093b3469427b82271c2126fe7cc861892db102c5a948e992da42047a68bbd1249231e2e18e6b0bc211dc5a986170c32099428e8e608daf018403c84610dad1a160d1819f0216218a13bc8c71c06075c4df409988223a92034c04f0b8a127404c8bcb00a715244da404f9dde2f2c0258057003e013c253913f0b7645a2027c8e91d9e3bbc5e58053009e23a47a38277003e46fc2dd83510096015c03f91bd16a245a4240913b02be01a40cd834503a218f42d885cf0d0a19144ec8d511b8d27664a0871f12a91a1681486b10f421fdc29b89e90cb627643425169a2d2104a24bc4971f6d46fe8de8fb29ddf192c2e18eeea37b16ec2d691d29ddf3ef4474c20d04f63e642f288e89797083411945c99796109c77785c89f2f16fc8fe91f694d71ffc3e545519d6615447cb4a2594d61cf451244c98a0a12cc5ac90e30fee1ff43bd87a5099236fa8bec3551cb933de06e8cf6a29b00e47664d5b81d6356c71e827d086244a2893c2a323e5400e0df81c11fa1260e70a8983200617ea88ac3c3230d41263099048a21311cc2fd50df8ae6449a031c5bd00c51b6623f86d8a13f00b400d8232a09f339c2338cec90eb0ef464485d10eb50af610382bd10e93f76324883e9ed7370c7b58fdc87c7027c00d804f07c517262e485490fc6109c8eb4dcd8a023732031c54900c5373625a904f1b8e357c1e68dcca0171524833452f8a0a14bc7b5900aa11b13fc8798d50a0eb077c48e50578466200482b50298c8e24da7fdc4b71abd3ede2dd85790c2d3a4e3ff8e0c87230b741c84c0b9f6e387a275c4b509d521ae29b852f0a0a2122267c00310d60a1460543b38cfa0eca093c1271d26133a7fcc9650b2225823e2c7c5213d3d367a68b589fbf109c6c88cd3237e007411b4fcd80a608ca7cfc5bf084e364424789ab0c7644b479081c70af93d7e03f807b0559109607d8e4687bf16fc21283df0899026604c8ffa9de302647fc4e9f8466083474f4e219c421eb25e5c5bf06a240a45e54e7d8c6e44226f1cde307590fe61fd83f89bfb0c948ec4d4788f611f434c4c39839a071488a4bcb884e43a25d4c109216d005e0b380171e79108e21181629637455418b90b690ff45646a383808aeb2ea42ba8bca8607136c18143799fbe1a8c39c85cf1ebd026e2df834f04e6163404d8095163601ec7f68fcd1cfa0de48f884210b691bb61398384884709e47e642718a9e16fc43f8dfd084e108c61c800f047a09c401981690dda127c8be4c0d8942303243fc87f0a4d30b6131833489470d3472e862d0c6616fc1b98d871a7641dc83a8695038e3bc42d684a303de47942268c2d075d37f604d83e919a532562e7915c8a4f109c1488c950c7637f2181c4270b7e12e41f28303225a071c2934f9384e645742f883849e8716ec7a14f81882a098c2db4f5f8ffe40527a1c5e12059304631d84f696af16ec86f44ad860a0bcc5ab80d4893344dc30e84ad0932381c34c853d075d1906334864082d3006c0b445518b7a3042214c55108512c6e2a88b1a962f196c58b4e679f26304a427c0e9109d05a606181689c070e248464dfd9f3e3e047af4c1181a6380a1b6c17706d9036e0d380da83a7038c0e9430183de39d217bcfb3019617842dd830105ee0c2c30b8deb06ee1a5473586390c5a399c28e8d8723792c862329109229905c61398c1100a22c8400d801f1e9637f431e81711e8537f61488dfd085d45ae16d83aea0bf15242de85b722d60332799c63b1e66133a6a3cd4720bd45660f6835522b1417e0f68f4f20bd0fb61f683e102c547fe2f080cc9e2f0d341b98f16a0f70dcc1a685bd0a9241ec57e83aea3fb109c3518291135611fc0688eec855f0d3c13982ae80a33044028858ca3f7071c06a51f7884e1a8c4d5898308e6309a785c0cd1ab209ec06982648c83153c785854f23ee19028fcc5c31d1547de66e88d50b7147d623984710d312db68f885b482e32db40b851f3834242428f8c5f50be6035214dc04f05353efe2dd8fbe8bf30dd42fc51ed84c6105475949958cc6197c4ca4b2f995a30f40a48b2ea3d70ddc0b751e989361c3a8f2c4a308a1478e2f08aeaa3bf3b8c34c51db8aea1f228ecc4790d25475e2db85b10bea3e5a8c0d181077e3aca8eacd4f0a81441612087f12209474e387861697e338ac5f84c298b6616d42a8842e97e3381434b4429885217cc2d84b21982201342c6411f823e2fc4590814718512ff64358bfca3a31a2c3ef85b0a26311fc2a04c51a26231428e5c033085a1f028e4c5e117723b162bf86930c2e3b1406551c7a21e032a898c63b22611d7633485ed0a9e161c2f6866919ba1d7434a4991932216544c751bd8b7617841e391658c6a00ac2d885bb0bc2032c30b910f0062))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4a3f8c60519dd1f7e07880ed04bd19ce59891c5198d101667687df080a33a43f88ba301e219ca3f8cced0fbe101467487f1166203dc339cce105760ad43398cf08fe303e4675845d0fe2338407d8caf0a52052c60347f18e7a1dcc3b3c6bf0f5914a603580bd0fe1101607c8ceb08ba02f43b387730ee21afc3b086c9080a338407880fb01ee2e8c657843515e614a23f8cde110e5101607c8ceb05720ad46718cdf0fe22e8c41b8ce50f5a1014598483799ea3ab427284e702ee217463c47f181da03bc5988caf029621cc7148c068ecf03e467580d7090e10d45d180f10ece33823efc0f919d633b422e8721174603b407880ef19c21d9c598805b01f233ac22e80d70ede362443987c19efe31e239ec0f90ece33aa390c0f919d633b422e80d700e61cf461f805d036e1e9c390473d81f233ac676845d01ae030405f80b90e7a32bc07a91c11662338401b806d0d8a1ddc3b3d1bb19dd1d7e598803701f233ac22e91968e7b01cc07c8ceb19da117439e806500b601bc598473d81f233ac06b87218ede121c21c87208e47017461f470f980e1c3c674472188063392389cc791efe30fa387c17702f631e40858b0c8ce716b466f40f981f203fc12f462990e6052c7168c068a5314a4439461d95e6301a308ccaf166214de4398535829614a66f08c0689b319948188ec90d29133e521867e898f124c22844998cc20d842e88ff287c73e2c6b7852882db05b48e54397a0024044112432380d2447218ecb77181108d63308659133108562828ff516b104ce1ce919c823713cc3ef40bb8c7618f408d409f899a2c8a003c007042a04cc05d8323013d085e4a885911299027e10b84bf013e23e448f895f0cba0d8477a409f842e08d425f87d30d621e0439687f7013e164447d8921127636341b08dad0c52131c18e40bb842a04cc05d824509be25844b4832d12ca1d9c26d892f12a61214297421792c6259c2c8895c82670e5c26f8245072e09341248e85042e13641f18649100e133c3d28133226e3c9a099c4a70902350424c82d92276090400e802d00623d44768812f0f8204cc387853702c2074475e44d98816424a24cc5c71d750f8e12483971d0a0854003824d048a0f8c27082170902102c24c9093099f12fc3e942178c3a0b6441b8241042e104a25fc645205112663c087a510d624d42068dbe87c7137c1cbc0bb0646405c10a8969072e12042538de912a50e5e05d8323072e08544b482490c3a173c05d901709b641cc4a9439781760c8c80b821512d209242dd8e8b12a602ec49e8007124609241cb85cf0c3a120481f43978d621fdc80a88fc864709146a54215848a352c10a42379236254417188dc842b02ec0038237065a19243329105003a00b410a8dc917e20c8c47b891d09c2137c4a684bf025e41d409d8e53121642fc0fa8cff17a90c8e016801d09c2137c25f812f0646164447d892112a2077c09d8e53121e42fc0fa83bd17a90c8e47c891f129e0c8c09d8e53121a42fc0fa875b17a90cb67fc895a8647247c0ef894e854f04ec52390c082670a9c09988dc846f092406540bb8cd6001c194409f923a23dc5728958800f2ddc6a083270492093412283970ce6237c05d809f1652001c0a1875e800f2ca4122824d04920c9c1cb86730176027c47e8d41000e25a411b90a50312254c5958b11122108de12283270176093412483970ce6027c07788610e7a0f8c11b4007848a09341248327072e19cc05d809f01de2ca443088fd1a82001c39e904d07c6007447482411ff20b6424c91b8800f03bc0e889610cc2218411a90a503c606244a98b2b12220c3c19187310f161e94851894923e21a6434a84ff0c6e14d426c84fb09020fd40038412846f3a147fc88e882672bfc2678bfc823f00748a9409f91be35041c4809f023e04cc0a4861115d104ce46f8d41065a32a46588cb905062e4c099818d165608dc635432d91be35041968ca7050a18445c8432d91be3504140827f171e32ac099818d1656319c11bc32d1221047e09a811f046e05240a38bed0e462fba11bc135023e1c840a28b1f04fe2c7204fc8df1a821c4c3f882370482027c4f4811f160609fc5834237803a2dbc41d8115046d27a616c809f023e27a43008d9f12c927a661b814b17c5027e06780bf1efe04fc00d8e63013d1fc66a0875f0fe2033c6f747f19e0a0902389c8df1a8218443af8f7f1bc2033c120801d1fde360a308c115026701348348129017e465205dc3270ce6237c1cb8d41071209241268245166e02ec3f8861113d2052c59783af022a39ec1a68dd30266316c61e8c4b189e1c4c61147f19a821fc446f4b2f9806303c13f8c148fe323f40a1813b187a312c13f8c4e8ce73504124824506a63a1a1cbc3271a82092412283970ce63a1c46f46738fe200b4702839f1a820e24124824d048a32b45978b3713d219ca656c27d0fe200b4702801d064e3504124824516521d7c5b790391ea230125b7cff91a96256a594c327027623f24f4c61102922cda474c32711072ddc4ad467398961c8c6274611965232b465d8723196d172e69b86728ad317fc244442f89ca147a212c0b522610d662df8c26855f35646b38d3880a3172c2a4856904e61f8c157823d00a10c7e32e831f21f636da0cdc3551df5049604085c312da0f24092842f018203447db412592da) (q (ReplayFast.packedGroup 6 0x80400a40b980ea33bc67082590c0a356c24482b9056a1dc46718cdf0dce083414982a51b2502360858129025e05dc0c684c11746019621c83d680833dfc01f8b311cf62c240a0801b0812339c030841119d6116c0748cef005e009c016840f19ca31e4603810502f2069c676852d04222e8c0208df119c5010603a835b18621a9c6708cdf05920a3c6b9816304f500fe03581d10296301c73d8872800302f40808001174603b43084001817233b40808caf01f233ac296845d01ae01cc08984870ee21dbc3ba86c90df600fc1f880890002010401b8065198e2cc41288ce105be023201fc03f180e0404657810d017a05dc0bd8110822703e467584390226339201fc0f919d602e46768101195e14b422e80d7007e05fc1088ce50226385c0444113821a03e467580c1086210d41328ce88203045c60380f5166204040a38113187d045e08680b919da1b7463c81b30202045c10780bd017e03047808ba300e603d4598803701f6338407c8ceb017233b422e87ad23861af415c82bb056a1b246718cf119be0cec13d85ad04fa393c6744117817a02fc0608f01174601cc07a8b31006e03ec67080f919d602e4676845d198e1eb48e182850d7a0aec15a86c919e2337c72785ad19d1043605c81010c7e139427b80bd021a2e8c07680ef0c210436080810d02ee045c05e816f0682337c03b8d7d19c60afc05c8ced037207ec59880f5195e05fc1338c0683f703e467580b919da117401b91e0821b03e467580b919da040406b810d174601cc0fd8caf01ea03ec5988ce100b600dc1748113187e101484a8c79082e0ec40438ce3220e1b1a202c7670dd10ec607a8b31020235f40c38147180d044e089813c85d302e467681b30e2507ee0868ba301f233ac05c8ced08ba040406b852d03f6338c5b18c3f0422101467242118872385c75641fb817233b407c8ceb03a204345d18101017a07ec1f8838b19c203dc4398113027d07ee05c8ced035a03e4675852d00e6117406b86f90dfa07ec3bb850f090e1a0c21a8cf119d216b415f87210f4e0184673410d81f233ac05c8ced08ba040406b80ed01e203bc5988ce1195e016c0868b6319c60e2c15c83f10df236243e0410d81de03b443940b9821a0ba405c8caf020202f40768ba3042205ec0bf8c79180e2694133c0491eb508461088ce501f233ac0768ba3087203dc67082e9020202e465782671d5a1b1c36886e50eee0e6c67883b116c635f47398c3f1dba31e21d8c0f719c20ba408080b9195e18f431c80bd151e338c1d8838b21f230fc09d88c085d3084467280b9195e03e4675817705d231e408680f701da33845d19171008610e47568dc10da21ddc1cd8cf10b96338c1d8838b0572221c3ac845b0907102467342e9821a05dc1088ce5020202e465782670c7a18e407c8ceb01ae02f454780f701da33845d1804308723ab420b86cd0d9e1b4437d87270eee0e6c67885cb19c60e2c15c81e105d2120c87c87230fd90846108840f1661099e0d581a919c62d8c61f421180d6043641b80b9820218f431c80c1017a2a3c07a8b310172339487c8c3f028e39c429d8c07099a2fac27140b9817a02fc0608f01174603d459880b91f3a3384080863d0c7218fc54790f9187e051c29d8c071af60434133827d050a0a046638cdf041e08446c287b104f5099e07c8ceb0872099a20bc1010c7a18e431f80bf151e09f41408e8f19bd1016080840501ea105c657440582022cc40a38404882f0514202cc07021a027a088c6ef18f1040608880f919d6035c0808ce700c2116c2458ba3080a03dc07a8ce1195e105c6728439008614a46718cef0c0a1f743b987711bee1d84364852109de349c2728e728a5303d465780f719c201cc07c8ceb01ae0ae40d587f11c79105e207840589162e8c07c8ceb0202339c22d8111018202fc05c8b31082e32bc7ce8ce1080a04442458ba301f233ac21c8ce50172030405f8417195e3e744f2441783a2105a277c0d7017a2bcc044862b0e1d122e08880ed01de105e65786291661040608087df1745040654780c1022233bc2018ce501f233ac06b84390202338407d80f71662122c2778cf1082e214c85c8ce90d16200c2fe8d6889df117c2b4441799ca03e467584390106044406b8a8f0aee105c6748459090e14ac2f69098891732bc3b886c90a52187220bcfaf11a90406088840319ca03e4675843901062a3c0608cef05ba18142048b310202101429d87990472117c6748cf110a613bc2bb440581f233ac06b8cef0f5a181471a4111822203e46758ced0a5a32bc07a80fb04bd099e71087be822333b42028ce70fbe2e8c20b8caf01ea04443af8ce8822303d45988037091603e4675845d1f6203ec67080f5166201cc03080f919d6117406b80bd087216b46728cdf056a04446fc87151c4e3b840d98c3f1efa31e2088c281056a01841338f8503fa331c3e8876719ee06cc0db8c79022230fa20bc07300c203e46758417109e14d459880f70fe2338220bc48b01f233ac22e8535166203dc67082b9056a338c66f873d0ee21d842d68ce9077610d4385841709a631e42728c3f067e05d229ac06b03a202f429b448b99e2122c67080fb195e03dc29a8b30907713941324535817a134c29a8c3e906f02f4308448b80e6018407c8ceb08ba035c15d848b0ede1e9c6c48713836e) (ReplayFast.packedGroup 6 0x17042db40318062007c11940c992ae0cb205cc3611fe5010e7bf8b09008502c679480a98a263cfc16d8696811b194c11a408b80021a9469940659a2a347202ec0c3038e02ec0194049817e0b3c8d0404786ae2cb2021d0ad09ed01066688f0a802b1394291401380f211642198d6a80230424431400b8b323a8a000c01119d6005465780010a7e002c0f98e75037a33b461f840709a6339a005c177002a32bc0088ceb0a7e002c5d18013166200dc06c8a8f008206542058ce51116101c3d68cef04be339c35d86bd076a1d543648f83011233c42188aee80830054657801300862cc2005c01119d6002c2088b30801700446758047088633a42248431002a32bc020818918f2064c603810502ee2a3c0a38c3f16aa01745848123074e33b46718ce108c6139c15c80e30015011e009804705360972023c01119d6005465780410326301c0098b31080e339c2058ce5076a33bc0a38c3f1612413c0c48c7900ba06f401c8075020a01ec67080e31f0e086c43682b32032349a020c01119d600546578001008214fc0f9404180262cc402d801119d62d346728015195e06940dd81c1037e06f463c8ced19c630fc03a8147180e0a7c2788ce10862110c07182b919d20edc23186d50e15004e008841119d500460098011002a32bc0008a8f0082022c598808d0002004c00a8caf008207c402380a901620e245478011011609f473b82a3054233847188672808301246738015008232ba023c0650026004400a8caf00022a3c0f3808b1662011c046cde5209a301c00d8147027e30fa023ca8f000200546578011002601940f3808b166203941c4804919ce116c03082a31cee331c14b82a1008d022e69a91730e0d01960248ce7002a32bc000801303e601060de8c3f0382453a009c011002a32bc0c98c070082004a02ec1b3161233b2023cce117b2337a020c015195e01246738041187e011c29d914e808f01246738011002a32bc0c98047008230fc0c481971342453a023c011008e0054657819700922a3c02e83a71cba3dda02eccef195e0e24673845b00c23384075860500ba33c469391e70e521eec819405d8312065c0c9825919c203ac6038c79020a05dc54783ab224e34dc2188ced036602e2024c409002200546578049180e01340c9800100ba06f409584db03e501760088015195e012460384f11bca173413e81931662100c672803d01ca016c0008a8f187e39d46768cef08ba06dc73b81bb037e31e4671807500ba338415c90da80bb0a3c15f91ee80930054657801380262cc2021cc070027051c0a18c3e802300446728403002a32bc00981c119da339c02084d3187d004e0088ce50026010461f805d1746037c00a8caf00022a3c2078b31028e301c0218ce3009207c40fc8f0302ee065429d8c790cfe33b4083806480932a3c0008015195e00446728013008230fc2078b31028e301c02184cd00920aac0964049802600546578041187e2a3c000801119ca103c5988147180e010c67181b500ba2e8c06f81f302ee061c6b08c79020e0124676806588ba03243538ce90b4e337a024c0df00e600042018ce708b61a9c66f82c91ade0c946788ce9058e1c347c84043859a0e847ca81f106a21b6a020c015028632ba01fc109013d004e00889e519c900465d18439079a12040088013007e02042278838807f0b74598805b0872010c06f8015195e2a3402082e71f621af436286bf0a561b243bb8ead0f7e12240bb827d0bfa39242a581a519c647348af8d56802700445988ce117461d9c21c86cb0ec61dcc3df839b050233c466f85ad083233a2008cba30872010c00880190036012c6638cef0aae00fc6708af117f21b2c0099160807f120c00a8caf07ea0f64693900d19da134c09e8c3e80230054677801117460944663803f18f201ac21c8a8d00921d4463983b5090501263658ead02fa1ac436f81508083117c22e8cf1201a33b201fc807002a32bc00081bb007e115c22f82ed1cb2396c4ba8cf0807f33bc2ab84390086037c01f8ead0d961c0c3a88c730026088a01fc015195e06ec000817703e614ac26d848702621dcc603875102420f72008ccef174610e402183cd01be120400a8caf0002338412c8605002231e40dd803f09121dc43648ead011605dc13e828103e6337c26d8bcb02623d541de8c06807f120422f845b08b211746788ce719d233b41e0811b0b461152008c605100e10e406f8015195e000401f91dd073612342448ce919e214ac22b845d027233b4671832523720b540bb801119bd00fe21c804301be1dcc3b887510d923ab4045817702fa09f41408c0719be04b45e584c10aaa0f7200ac03f1662010461f8145180e102420780490822339c6728ceb076a116c0748cef011a31e40838015174605ec21c82111d5a019406d80f90a5a1b446b18ce10eee477200ac041187e0514603803f166201242078ce5082233ac2048ce7076a03a40468c79020e01d422d81a900ba005407c80b901da38ca07cc041187e0514603803f166201242078ce5082233ac2048ce7076a03a40468c79020e01d4677805d151a0944663804518e61d343aa869b0a42080c102865f09a21f3a00accef000210c4051827d01da09447d38015198e337c1e883d304020882076ccef19c209643028d5b0526421a00ac2511f4e331c66f80450aae))) (q (ReplayFast.packedGroup 6 0x3b2c7e0418f92aa126447a413196ee254c1938111017e253c33a8beb11ea18dc26f813082232ddc4a983190b7602fc0888307064e187c0c3c4111361044647a89551236061c08889411aa212dc86c418786c222d47e48cc50e861cbc6d386230a1104465bb89530c9216ec4aa88f50276246c0888361017e253c426908d1f7a15ec4848d031299044647a836117a6189c7e48e891f7a242205fc84d017e3ed405f8b7712a617b46d0835b0a9e1c74803891b046e23d41fa813b071a0c843a140bf96ee254c08880bf021b199c3eb85bb205d02fe05f894d0c8a043448d895511ba254486e88f4822304342e780bf129a246c4aa90c90fee044205fc10d123625542a788dd0b7a2d4c6a583cd043a333c1f5892b126a191c7ae86b1017e1c6c3fb88b50646254469f8263019a173c088d01511e904365bb871d12a503e62de80f8820b0d843e240ed916a2b3c49a40bf85163e046ed40b189723d2c669879b031a44b2028c10500a1019e3338dbb0b8603b457340438a263374270810d065202c489980670822010c3cf40a98aea2f42033c111016244cc208851300ce18dc31686651e1213d441486ab031e3ba408685131fca168c59686991bea0df477182d72359019e05891331faa02a403386ab1a9d019e2898697021a019c0e281670e49019e2898697021a36f45e780a9016244cc28984f91bd612e434b841118720d5c79f810d016244cc03380a909c23672058cfd50a2602fc0cb81eb030e20a427c8637015237f40584197817e044626d812c81bf037c10840bf821a3de47ea8513017e1a5c34c8637105206ec8f880bf0a261a5c31b88291efe13d44298fd1021a07ac19484db063a3aba05fc111034a02fc0cb41a5837e04347ea8513034a04e416d847903520df20d2c1a50a2640c408683291e7e18dc4148f7f09ea214c0648e4c822304347ea80fb02223e540df8f7303f23cfc78481f083f306fc086851308f206a671281f0822303ec28986970d3218dc16784f508f204420d2c10d0a26013c0d280fb03522b8c1a78f950d320b3c8c88cd7022106a64ba91de834b043428981a509f213d431b86971ef63aca0d2c513034a043434c8f3f0c6e20a47bd80cc834b11e42fa8111032f03d4270810d1b3904467ea85131c8e04e47348828821b3f542898111021a079c81581ef01aa17d434c410d8222144c899810d032e1a62086d13309520434899896d09b63f540888e070a26135c31b88291efe3f3c7e883af226639ac62c84110192266a086c10d226604442898fd501fe135c31b862d09ea20a42d18f7f09b6104476c8136821b44cc28981a5214a1a5c34c82cf01fe04320d2d1330222065e2548e068223065c28987cd01a6030406881a5226611b424891f508e6044477641a581a2144c3e681ed08563bb20cbc5130f9a06940cb81a909ea10ac28987cd034a065c0d484f51faa0d4c596862d0d2e02a479f89c7205616b417f913301e638fa0cbc5131faa19c40d28161032e0dd41a987cd03f236646e590f321de19e4326839683f339f48d841a98c6e12f48f58696834b20a431890ee832f42948fa82ee8257137c09589488267431c85d412b89be136c099812b09be136c4a9896503ae077c28088bd12460d540cb9097125d065e5f289528257137c26d812b032e254c3588787214623f20cbc4df09b63b3c4ef909d134e26f4729898a8257137c4a484df09b604ac4648133a026254a095c4db1e2e137c26d86570d621f943c3878f025625840cb89951292069425b89a91d12226c4f3412b99f6304c2f3858f026604aa0d2d0a31c3e23140aa8970832f15248a8404d99a612e47a5804d225905fe886856482fb0ea4194404f8a9226d4027417b8b5a2762027d1f91132170c027902d094e04942f18f730a820c24761404f96a235642f185c30a92158c74e8d4b0b6e0a34027829b048608742f0826305ba2bf427084db025a00040bc8c09114e322479b87d90e2e0a1a0bcc003183e300460c90df182d05b61b8889482d716ec4df80cc812b1144613870701e2096a047c0950b8a109c62887d50bb616d40b6816b0bca15e4249808e812b109c2e28095093a114204ac0950b8a05e47de817b093a309a0bdc5c502f219fc07884a5105d05e603f85c50c6219ec319862d12ee13d40bc817b08a105e631884f512ee18b4319867b00fe05e40bdc4a1092641dc2be41798c6243a404a85c51c76309a04ac5c5069e05ec0bc9145173a2a5c17e817d05620aa404a826b1ade124c30d417d82f217141a7867f173a2a5c8a2817b02fa09ac14984c682fb0bf4319834f152e17141568e37012a3b0c30c417982f60d3c2e284f3083e05f433f834f0c660bf488b8fd906923e2c04a84a502f105f60bd841f01020d3c18b911705e23a120bdcbf50a4d05e61a785c5055a0ac4869826f0fa105be5d68c4882c707bc0f385f90bee03520a8c519095904ae183812a827f39ec8569044826325544a885d1027624d432384b321c613fc6a881310d6622d2098c65d1e7a4634484412b8d3a399c1d941298c8e23c2091d06707de114c799411b9812466208bc12111e1044e0e6879c82230e1c43f810d8c6e2c82083c22d00a104162a48291045208c4881842d006504062e4823a809b0134085818d025103e62a3856301db100c44b40db805201fc00c80810466) (q (ReplayFast.packedGroup 6 0x355463d85ed10aa1994324807500f2445464d85731939081646781570cca192403a807900ee36841028c83193216942d5857f1dbe3e3c6388c8d04130e2c4184205919e055c32481f9832207e20abc6650c9201e4039807717662e141028fd11b42055c2d285ab1d190816039807900ee2ecc7bd8b848407180465041fb96f62e342b88b8a832f197434441859e4a43445804095812a217c26e883d0c9206141448d61100906160c286f31b4631220c2c07500e604840c2418186e642a204ac1fb10be192404a82891ac2001c402807500e6075c0908da50301025604a834d107a0a2477540959056065c324800710ca0a246b080951009065e0cb88a5113e220443b807500ee0c3c1b283370e723a4a0cbc327032d02a642a807300ee02a41028ba1174a16b42b78baa81532154101807300ee2edc2d680a8840b01cc2b88573179a16b45d8420380f201cc5e48ba6840319240fc41fb9b8a217a0fcc2890cfd061e5ab8307030e30120f8c019188d065e45189b10cae371418381970822187c82183b305d6375409c41b38b8a383a0d7cf07100906b640b8bf31982330c5ca8c6d170232fa0d4ca3b0cfd045e08b88a8832f12ac1858c04831f3dcc6804171865209720b5c16b0b2e04ec4c9416b827626420b4c59712c1041624290aa818b30bc592814717ed0256282809517ca075c340852b018a025421885fd1f4212140bb8b2714ed031604a8431090a08542ea85d10a5614142fe8ad903ae29ec299916f0f4211bc236879115922b4c5cd83bb0eae38e204acf6b02d205dc0b580951ede05c42df85fd0d0214ac21383031f3e3e5c1e683e90c760314790810516823f147ac89b2812b05ac33381690b7e2e5c2a7817706561a04295818f084e09c411e8d5512e63f7c2c584010129063e0b4854f032e063c0aa8b9b0c4a1e5c3c785cf0e723e2413183350c461f920c7c5050cb6063c4c2836503ae3db20b8c1711ed6065c3c890c9173627820b5c1691ed605ac4b081970a0a196c0d4817102d61e448648b9b13c506a63408c970606173c4eb86b8832f1df40b4c197034a06a40b48e0c8353137c1b2897a832f05ac0cb81a51d5227320d2d05102e1065e0b589cf031f43240b8c7a11b8505ae58b871882d31ff43d28dc282b7199c157410d8bbe0432028c89900a104c60219070811f023c104403581e600d208cc1af212904462dd83c4820b00b40b440ed96ee2592011c5ef0045039e33e8118819b18d48e840c58a9e031205fc0cd04c634fa05cc16b1a95001e0ad80070e0a02fa003c91b000e253c05f85c101ce242405c918304c603b44a986430cee1ce46a188f481db02e405f85c1032d02e64aa88f50cba039c4848e892102246c003894f017e09f442380ed1a86098c8c585cf01721ef418f40ed800e253c05f87331e260412073c007129e153c05f891b01da039c7a9895505220d3c2e0884d11ea3e4c09883170fee35248288f13126a25340b883c908ed039e0d289350c8e02fc1ab85c11236039c4a681111212063c10e902711e9063e076892b126a191c1e884c2822303b449581a5126a039c4a683d1000e253c2a780bf0b82044448d884d1ea63c6c14889550b9e17c420a88f5031e405418b83150fee1da421f843b010612046ec858d04a21f4411283f90825069676380be8263325480a40ed826204444a88007129e02fc8a0894d0b2e254c7ee813102222544003894f017e45044a6859712a6137c076413182b604c405f85cd032f001c4a785ed23063d4c13684d88263001c4a780bf020a191448d895511ea0d8432e8007129e02fc09888b5032e2424890915c832f001c4a7854f0c8a246c5d78379128104c6003894f0222254432288f512aa246c05f813104c609cc6ba89088263462c66685cf05ba1fec80a4111800e253c2ef8867017d04168a0894c81cf001c4a79141017d001e08280bf01ce001c4a985951da62542003c10501ce02fc0038feb09be3d5c49a40078ada2fac003866511ea02fc4a682170b8e0bf4742861f09be24ac2058407236e24d409d83d1188215cc62f40e791ea041448d80bf12aa0d84073813112a604444a682170c8a171c81d8196826302fc2c9813081cf255448d8909034a23d474490150ff21cbc1b08da6817340543fb8735173e06cc6a187f90e5e02e48a590e101ce143415e41a592123a2448d88f512aa0d843308105017e211c42585d10bae17642b8831f06c209f48a5873f0e5e06b43a182951c350416082815b96ee254a082c10512aa246c0ad8951034a2b9447a41a58fee137c828893482b7137c0ad41978a1222d20adc0bf0b8e056c1ab8ea2831f0d3c376415b92363f240fa8935025a10345fd4131a1ea2532088d0f5017d04160828fab12a504162b68105129a02fc82d866504fa23d48828e79027631141168feb187a103c2058b1502b63192082c5450c9202fc26f89350ab224ac41f8acf116902fe46e8b7712a6192405f894f022225440c7863d0c6a15242a9894d042e191447a8131123604144aa9105236e445409d8c4523b6318a082c6610ba204120c7c11112a202fc4a78131123608dc0c78b7712a61994098891b022208dc05f894f11ea46dc09d8beb09be24d432384b322fe24247888197049e09546b68d4b042e30d458a814b1ffd065e0888131046e02fc4a78c4f042e) (ReplayFast.packedGroup 6 0x3eec2b540758bc2210405c914920aa47fc5a983ef237e47fc8a488c71ef60b4c67c80751d9102e68ff80b91a9601a409640b9a29241542f091490a9222646a58bdf20a6085c05c80cb045e11042368c331cb20724092421797be148c829400d801a16720b2c00d02c90846006821a841f00347d640b7801a02da106c00d0f4d082600686a8840b00346eb42039c5e075446642018a2e0f8a05fc4850c161ab46a585cf0e36087405f41fba31225820fcd1830cf219020dec1c5038e3f420d7cdc51295068e0d1894712962ddc18c89488347068c4a54041844e2d4c2de854923ae0f9c02041a3834625240de85970b2a06bc4a18945199e19a415741bd8346252432a81a30cda25220d7c5950bda25120d1c4df0cca19d448c81a3097e138486180068347199427091b70cea24cc00388f30276077c72989070a9a068c09681f506d62f520d1c007108a41b45a9892907da12141ad86b6832f065c14182851531065e53f82811501064685b812c830b06f482341579c8a387205ac51b21d61a62057cd310ae6348a054c699016a150204ac935139612144e9408588e247ea03cc35506e2057c0b6819d033e183c7d48b2a80ef192c2de8cfc80eb192c79391ff22920ce44634073925e22f404288de80a319f422591710346042c04f400d96ee0644028881500e6055c03a800d03aa0a240038859035e1bdc37a87a90e8e0e5416e8f310c3d01ce03a807300ee3c9438d8745211d01d6006880480a301d403c80950de21e3c78f8051108502560c8800d00ea01cc054880480a30144432885f001a025402188051062001c78381d90dee1bd43d48747071e0d6c7e8807189fe418a028c191030a065c0c2800d00e201e403980af0a4e0144406880f0c8a07e4797881083f3217c3249060815f00340c28809015e1ce453541979e0e1bdc3d48dc283230254418418590be060e270800682af138442f40af801a025403a807710123d2440540a983aa060a006c85f012a13840068351040100360068157119e01d403c807300ee0dfc05480af103222144348361193234245e381911ec622041718d1105923e32057c8cf02ae0034054837f0c9201d403c807300ee02bc410887b06ba0cc464c8bc70e6e064438d8f251e4e2292057c157001a02a41bf807906be2b0403a80771ecd02a603a887d1126223c4378e090e721ffc5b0400d80ea003427f80a9015e21f44378e091c322d7a057c0a9001a13fc03a80771056065c41240a98152055c006852511422214449864900ea01cc1bf887b06ba2e0c2d38edf03be31ba054c157001a149403a80770152224c442837f10f60d7463f40a982ae003429280a910fa01d403b837f10de0d9463f40a982ae0034292807500ee02a41bf886906c231fa054c07500ee0d7c1bf8c7e801b055c467864900e601dc00680a9015e2ed40c881851e4e08320c2c077015202bc0068073176a062465a8157030a077c449418580ee02a4057800d00e62ed40c48cb5030a077c43e418582ae02bc03b80a900ea196c344807706fe21bc1b28d0a815f061442a80a902ae233c057911d041902be46781570152061442a80af0a0a01d403980771126208444283330e6e1c6c792911d114902be0ab88cf015e141434181f8830b15b4054800d02ae233c039807710a606140fc8505040607ec5d8420391260624057837f00ee077c65941858ada214c05481570406061403b8d070ade3432101c15706fd07ee2698f7f16d5061634180af912622141ae887a8153233c05785af0b5a35544d68d5510a602a2057c5a7001a1924897400d840a16b41028157119e01d403980770b4e16bc0068b89194a02bc64f86171f1e324430188a51122220432d8688815f16bc02c80ad18ea4212006c2050b4e233c6aa807500e60614006910f059203fc00e830d021a21540fd80ad88863d42006c00d0c320162006c00d015e02b403a807316f62e345c58b7f1d6a15c42834185840a16bc2d38157119e01d40398185170e298c65182090c2e083c7c78203191d08260ab8208830b08142d785a7119e055c0c2820d017222743228208830b061430b820f8a0a22920c2c52d090a083c0c288931112140c351888c841f206c41086a30a0620720c2c07300ee0612106c07500e601dc108420580ea01dc5a78c87040a083c1068c848423223c4508909103e227c7a48f231e49083603b807514c2055c324820d0411083e02c844308da16ec6148c110b6508365a7807500ee14b463482891dbd082603a8077111e22847b38908840b01d403b8c870b9e2d3c0ab88cf0c9201d403b85a31dbe31a40fc852d190a110c8b6912917ce052c58c41f980ea01cc03b888f1142242440f899d1e92196439b88550e360434792889e82af233c038807500ee055c84481f9040a3f4481885a90b5a321c5e7813918d22d3c03a80770b46178402c8f8f190a31f4296888f103e0b8c44f420583f2055c46786650c9208141068da100ee01d463f8b4f0b4615fc2d48edf1f1e31a41048c7c841b055c46781f9040a1a4403b80751916083414485b2841b01d403b854f10aa214c640856f133d081684486650c9216b46d081cd22f639520fcc15705823f448a181c506f9055e467864902ae07e410288cf00ea01e403b8c8305a608341448c60841b01e403a80771906233c1028d930432)))) (q (q (ReplayFast.packedGroup 6 0x283c2b9816b96ee2582097ca050c9618bc3168649080e129c0b58a0e81d32814325862f0c5a076c0748a13080e126c2058f51141e162c50682f90ae6155c4e2401781f6012412a80f7049e0924325862f0c5a1924326801714ce29a409781151492138c0bc80e514f2101c2538a7502d7162c2b9816b12c105e60ff86491d2e1aec3b28b5b14e20e74194412f8cf628cc0ce81471efe292200bc0fb0cf605240a58017033a3dfc518401781f601240a480e102ee095407b824f0cf619243269011022a292c271803b1d2e14ac35e86c10d921bec0bc810b031a027c0978a1d14aa007404385571d5a10dc13e8c3b14ba2964526853923d2005c887417981c205dc3248a45034e2c140f041158cf619347bf8ba881ef19ec326867914fa285c0d9814b14be133c7bf8114809303ec02480f702c72824537867b0c9a19e40b1814b038606a408ac109032103de55e862f0c5a092c12880011506102455985730b16192c33d8115027e103c5298ab10276155c4c740498c922af407d804902fa03dc1258001031e25840dd8178831f03ec55e804902fa192c31786791bde444452991cf039a05aa024c0fb02fa0124317862d0496435c8e7417d94de19ec33c8a0902c6052c6f081a881f705f40c780fa837715cc2b88ab308fa2afa0bcc17901a9063e316863101a207040dd818f157613dc08a81e5039503ee3178679222219240be8abd01f6192c31680d5039a11d4064417d8c9205f20f7c67b0cf2285c53e814b0292133c01f8a5e839b03440608496839719240dfcb770da5058e0b18a528367052412a8a16835b27e40a48a32822b19ec324864d0cf204b408a40498c5e18b4069804883430c74519417f8c92193418e8a3082f318bc33c911082df03ec0fb4163941205245374115863a06a207ac1df1d71037606e828505c903be03f80811da903360d08232816b0c5474c40418c9616f47de40299e1e00a405a86690cca2584066804102fe24bc4fd895a819b00c4021866500523fdc31a8923019a256c02780ed1fd2237c1718d4b043a355c5a98263230103363328031005224bc3348961016a15547a180c913f500a605a8031008619947fb8635105a16fc78789d50052178425085b10366108472c8519227a3dcc73540298cca19a44b080cd12b6151447e885b0c5a16fc32780ed0192126c077892321921ab43e78fcb0f8e1c6c189830f06220f341ea83cf05c2082448884550e2a00a404182691e4a237a077c5bf1ac2128c45e8911061e05ba066c6351cd902d6332809196ee24f2018c0310cca3fdc786404b80323f9a014c6350c7200a2018c6650cd225847fb8007127a00c4076804112b61ecc49785bf009637344a4404b8c6a18dc351868b1e410106332893d09662c2a018c665127a18d4018895b1eae2f7a018c665127a18d42f085bb0b6210548f18111125e469c240877f204500a678a868d1e35006600c871d003219a42f68695073e20cc8458cdd0bf2397c7df816309fe07445bb8007125e03b42428ab70fe500660e88019064e00c40f6839f00522f740f191f10d3213fc0258b7711fa0104497404b8b7602440664041800e03b424290ab0c424332018c02900320e7c5ee803103ce47c429d8698806300a400c8143064e2ddc1cf81f31aee0704735916f01da001c47e892f117a121409d8a5a805300640a1832716ee0e941d481ef03d203bc07e8fbf01da001c47e892f090a04ec5b980731fb6138a00ccbeb003215247f48d4b005209443f080411d52010c2714029803216f482e8b670c960e9c12f401996ee2fac4b0801906a60be42e08f5f166a0dd41bb85d301ea41048f88df30482022c429811480332ddc5f5838902f200643f08d0f005200c412f912900962f141198bcb01ba07f46828c770e2100c61058d551dca31dc46f40299a1e098412c8cdb225235545e288e71a0900660bc8beb16ee0c1417983a10032218484588fd0c6e18e40148d41048234ec00e802d016a028c20e887911c500a60a19184803305e40188243035a00a400c8232835b0e841798b7717d6258410b8d25011617cc80691c11c9505fe17b80c8816b391c05a908282f30bdc5f580c8824b3b947e68002819b1a5434c8b790852033208ac47b1bb902e60f68465214a017428b80a880d30b3c8b5405d86aa04541d683631cb5014e4578121124d009e18c8027009e170c0299125213215f46b84053804e07340e581c70186170c82e804f09be014c2bd851f024a006c0178e1121fa04b402e912b1e75019e70a8e64804f3bcc11390f50b86014c05c80270cd615542fe824f04a236ec31a8bdf08062cf4692859f1781009e7798227004e0c1c87a804f049e36ec5f586370c6a2f7c0338053024a07d403484f520bd019e0df90e4804f009c6f8831909be089c18385c321ca0dfc06181c50af63bcc2e182270c96093c6dd912b1f7a04b2013c227004e093c77940278b8641746dd863502fe137c66480271b7618d45ef82272232094410e85c302fe417417a806704820c2418382dd21ea013c029840b0146049411483ed025a0fd43cf8f7f000206b40bc8277029602bc2b98542845336ec31a911921ea390a113cb530b86102c30f422584722cea111c1d702aa302a0c3c327030d08861a884228437198c09d872a8433140485542179a8e0ffa05cc29b01e2) (q (ReplayFast.packedGroup 6 0x2b842c08acd08262af4122803c807700d400e80170076160456d8ae100b3192430180ec8077005c02c823f006a00742b6864b159a412c2098801151200ec77b86bb0eaa38e456b85ad013d016600e8a16807b0ac45448aed00763bdc56b8e511c8100d600e80131559007601a8013003a091454f4035806a004c00e8a07002e2aa42b68a812226471201ac013003a281c00b8aa901ca15b42ff8aaf0b022a94209845b006a09144368a81238a00ec35e8ecd0e022a9c57685ad00fe087a01ac013153e00762b68017006a015c300860515ba160455c8017158e104c00991a30cf619e4122803d00763b345688aed145a0ac400e40578c9203b201eca87048a2ae201acb77002e284c30291aa803f16440b4401d96ee192414288de802f201c00b80130c5e19ec324864d0cf218c4203840b00ae017c03080db08e60b6400e856d003e0ac415480f3042603548bb85ad04e613d41e580350396126c29f803d075e01640ba809716ee028410181a0812f045422240598cf2004c33d82b1100e01640e7809702ba00ca01ec0130cf619e400b82a90b5a201c15880f30b9e3a041ad8017007a192c32480ad13e619444ae40ad80ae03740568a730aae299a06eca030aae2832056c14901c2295c7668a5880b3192432680a1063a06b40bf401f880e017c03080db003a15b400b840b00ae18b4318801f1fc245dc27a80350396017c00f8d5501b60b644038017002614fc6a7816d1d2a098201ac013142a2b2c555860915a9007e02f80db05b211cc40380170cf619e406e8ec101be01fc079803500b202b406a853f003e1c240b091e881bf2ddc32488de81bb036c203805f22ee007203fc013032e289c510827f1445007616c803d002e004c325862f0cf6192433c8b771a82090415485b7003a23940568197144e01fc51040db880e017c316862f0b0a19e46ef40618a723c6202fc017009100f650b80170816015c0098aad1dee1aec3aa803d0c92193402f853909c5017e2038acd08162b141da86490c9a2b7c23383f709a6297c0e4805f05b62ddc8c98d4f09c5017e0e4856d0c5a18cc06f869305ae3dfc6a08cf2807b285c01e856d002618bc316805f080e102c2c58acd20962b1455682d9076a038c74b86bb0d861d5439383f71c72119c56b8adf0102397c0308a7c80bf005c544403d802e00f450b8a8900762b0c29f8a7d080e017a04fc1d3153900f6316803d0d2e005c04f91752212004c50b8aad15122b0c56f8ae101c600ec15c81b908d6084204fc62f0c5a00f434b848f0cf226ac02c8431002e004c50b8aad151228bc7108af080ff27dc0e98a228093004c12d403d8c5e19e401e807f009100f623884ff002e004c01e8057142e2ab45448ac301c60ae404f80fd0a7a12bc218806d0d761af435f87550e961b245788a2f00b22b5c2038acd0dae38e431581b50362197c3c9409f80262ab450b80171512038c01e805714fa01b4361872704b601860098aad15860e2c15c86330cf634f46f680dd153a09f451782d11aaa03cc042834480bf06ac0098aad0572038c566806d04221b0c23484610e4e2b8456b8d3d0b5a2a7202bc05f141a0114501403d802e004c50b8aad1512038c01d81ef1cbe14f48ba806d0862111c35e8a2f0d922bc200bc0130c9618bc31686490cf2005c01e80570802027c122858b16ee258406f847301b63a7c2db89ab04fa09b40438acd15ae285c5568a9500c2118407182b7025e1a5c5618e5f14fa06ac1c58204825f005c01e82450c5a18bc200858b16ee19244b080df0c96036c0438a1903dd037e5488fc6807b005c01e84070c96192406f80c881f728fc2b98a36810f192c32480c8807b101c00b80130cf619e450b8aad158a2b3401e83b5010e133c0a38a5f048a03ec35e8ef681f7004c55680e3159a19ec324864d152a1d3c57080fb153a1a7c081813d1efe42dc18e40fb830a03a60a58a7c810f004c55680e30c9619341228157025a2a5470e827d02ee3bdc08186bd0d3e1b2454e8087052628ba06fc62f0c5a428204fc64b0c9a0efc22083f2802f005c5048ab101be2af42008ab3013e15b42b78823157d027e55884011566004c54f80e30c9619ec3268679013e3ce41df8ab5229a40440d4409f80262a7c0718ab10882027c77e8ab481bf004c12f4017802e004c54f8a09157e2af477c86bb0eaa3fc42038ab2802f004c12f864b0c5e19e410580df1dca0a4c2db80590a7e005a06fc2d90416101c009864901be03a42d68a9f14562a6c14080f796ee237a074c0130cf619e42d682ac81bf09042b68013153e28245598ab5007a182204fcab1088e28aa02fc03d00762a12009c01300fe19e43178049810216da00bc16302f9004e324864d01f60124124824f04aa03dc009812d063a28d451b8a3313f200ec070814900da05fc35d8df109c61d9451e82c31b022c245a18a3e802703ec024825501ee0924324864d0cf205dc00b8a0100263dfc4fe8eff02160634271809f13ee3ff4295812f141a104c509854101be3afc22c8a108027012412a8249002e281402f80fb1402093c50180f70c9618bc316867b0c921934318916713fe067c384811d202204540d380f113fa138c29580e9025e284c2a084ff02f2162c2c386d908060b3c7618a0d01aa282c2ab86ab06360b0c4c089850026358a0bcc6491d6e) (ReplayFast.packedGroup 6 0x17842dd91e322ca03920d4c1a91a8200ac31a8553220906a62dd8bb90d39068e26d802883430d4c04f405596ee015201dcb77007501ce5bb8072833f2ddc880411b96ee046a0cbcb771ff106465bb8812831f2ddc2cd418d96ee27020c2cb7712f9060e5bb892e82ff2ddc4d7417d96ee248a0bccb77122105d65bb88fc82db2ddc4f6416996ee27220b2cb7713e9058e5bb89ee82bb2ddc4b4415b96ee22f20abc1ed06e601e405c413d867e0e0a09cd0f3002504be25c8012825707b41aa82ab1bce1ee46f18753038a19c424d9158824716fc77883df0441045627a8012821f25ac4d140fd824240dc62440fb97d2004a079c355013d03761a680dc81d7119426b80f3224503a602185190401039e02180128023004487740e580220f1a071c01101cd037e0088d6081bb004472e40db802217a2056c0111aa502860088398813f0044793409d80223ee204cc011107d025e008810e812b0044830408980223ef2043c0111e5901fe0088ed880c3004467e405b80220f0a02cc011054501460088d78809330ac455403989be2ddc01c80130092014426d8007117a088c4884055800e22f45cd891080a3136c024803900aa147c0df805100af00448be405186fe014202acb770072048c80b812a80a30ca44bc8d1a809b004433f404980220ee426d85bf0072012428f8b770da641ac19488c903ea330a024cb7700920f945a9895a80931914095803987ca013200bc0111ac207b402840138346005c009805709be01246ca84e1002e009c01c80070992025410a4039802e009c2e7803913ba17440ad89da8073005c013850500721e243d1894710a224a201cc505002e009c2aa805500b2174401c8da913a501664c38da913a101562e7815b002d012600b805709be068c02a8917009226dc2648017004e01544dd81a30b9e17444dc8ccf02b5015e00b84e10022250c0d18681002e004c26f80071aa224cc32d88f3168e04ec259890709aa0ee43c391391251015600b84df126623cc0d18361027635fc0c1404989c2005a023c011077100f600880468077173c2e881fa807326140138988806b004417d4013802e004c48c88b303aa00d4479813b09ba24cc1b69035189100d600388b311e6068c0098afb123100760088af480272ddc0098948802f2ddc4a44013802613744598acf1265004e0d786810a3e001c28288f302762c44483834d064e0f6c62a40118022004c33c8619002e00d4129801c806b004400b84092096192c32480c91579007600b8409081e004401a801d15c100d600880170812412c043401d802e2b345628a89049a1fbc54a4011802e00741298017002619e4208861f081e102400e8b770c9618bc31686491eea03245568a890022237c02c85ad050a11348948a2e8023005c00986790822187c008864b0c920074317840f0c5a10247ba80c9158a2ddc56d864d181219ec15488710b5a01842198ad68023007401a80170c9a218c0858011049a004c2088409081e00e45628aad15122b6c54a8a5f14ca2b3402280eb056e07fc1da845b0d4100e6317801d0c5a005c208840f08123dd433c8099010d00d600b801d049a2ddc317862d0cf6192433c84cf082210242078f7501f6258200ec6490c9a138c55e8013153e00d455c801d0a56005c32586490c0a10242078ab31562160c00082471506155c5bb89f0806b104400b401d894e007200bc035002e192432689c2806b005c00ec0132351005e02b8017006a00f400e803900761814074403b829629e201cc01d00ae005c01a803d0c9a012401c8a7914823874084814914b900e633d864d0cf2181453e84cf1c3a04240a48a5e803b00e400b801d0c9619240648ada8073005c00e807f006a1924326856d007600e4520805509c500e600991a30c961934096815702ee064c13e80891459007603f8057007a0074009862f0c5a19ec32686790c0a00e42c3858b07fa3c6412d8055099e04b43fa81e503d604e404b40558c92193419481ed063900e601e80570c06181403f8013002e00d48d1801d04b619ec3268679152a2b8402d86bb0f5a01b4517803900aa133a02dc2b700b6027456f845d02ca36241068ac314ca06dc6218a5e813b1d9433d867903823a8423f8ac3012e133c01c806d0d861c9c0e082b70c9619243268329063a0e240f482e51ade09f454e909f040e38ac5ad8a5e812f004c325867b0c92193433c812d02ae064c3fa82ad05aa2eec1944089806e37fa03fc013003a097a030c64b0c921934496805f96ee469a02ac1930259012600e8048807b005c0098aa9140e468c00e8a8b007a1af436486bb00b6004c02a8a39028e293c6f88aa1058605945848aaa80ab004c325864d202204b40bb805f144e00dc7568089154610c402a405f8c9a04b400990b5032604245368149149d00f6009864b0c9a0b9c5518e970f5a01b45408a27007228e40ab9011025a027402a403b803a005c0098a1315262aa454391a3058a467a00ec01d007600f46a0808700b3004c5568a8904fe2a7201ec01d1a82004c00e867b0cf200ec1548059006a2a2400b91a31d2e1aec700803c80b3192c3248b7711c900f60098aad15123e1454e403b803a18bc33c8d41104616ca01aca1716ee19240098a07002e284c3028964803b007450b8013002e00ec01a801d0ada19ec33c8adb00b2))) (q (q (ReplayFast.packedGroup 6 0x4294180889480471384011815d02ea0d940bc402389c213fc80b8017802e0572007c057181a13840ba802309c213fc0078c2102b6198c09d879302aa128c0bc400f89c2008c2df806102b605740bc8baf001e3fda011c5bf01ce13fc270806102ea05740bc830f06ca017200bc0851bf5000e27082f9060a018c011807d0006057405c8c21060a031c1558153038e0d6c72d90cf020d000e03e8003002e01fc1a683ad06e20bcc8ea401789c2119403d400383ce13846108e5b03da01f403f834d07b6000c00b83fd09b604b4757407f89b601f40118063060a0be4270812b014501f6270802300c6000c1828249049e0e741d483a306c601fc03e80bd0b9e16842d185a51a96405c060854109b6101c2c58637022a02a40ae40a3814a028a060c1c70202031c1a3815d02b6442c0bc40bd800609241d4839d06c601f4011830505f2138405081c7018e02e605284db014701cc08d40a19fa6150203ec2f31cb602f42c4847b0f85008e27080570046079c18282f9002e00e424d809106b2150420a816709fe358a03dc07d00f606440f888168047000c2708c210046396a031c003060a17dc70381510e75000e05085bf0142018c18282f9000602947bb80c7003602e40af84db005204c2001c06309c20c14001815b0346028a05cc0e701720dcc0d0400380c6068c0bb806309c205ac17982f9002e01cc0ba8003023e106c1209187236e04ec5b88b7516d1028e0638f4f02ae04c2050c0a309c2037c17c8305014a0bcc00b8073000605d403f80a1023e39ec5df82410531028e27080df02b6018c050806109c2039c00b817902aa05d418780a30ef236fc01c8090814705e425b878f0e6636bc276833509fe105413181b30d2d018e05185bd060e0be4179806120ba443c03140a389c20c1c16e816b0192405c7e1815d213603b200bc01709b6138418e405d8276189a00bc11d224607b400b85410022037c224915b22520d540ce8f7f00ba07143cf81ed0a8211941ce91471a9d017608e8011224644a40f68355033a3dfc00b854122b619bc15583af064e09244cd805d0c6a159c44180a3018205145928557163903065818557161d028e08e814b028e03142ab8c2480bb07b400b8541092a101c08e899b05e6448c008866f01e603ac7588fd316a6032200bc11d03da0d540ce80112246071c05182ab075e017412a80f108e211ec20980171f75028e08e81ed06aa067427080112246015c29c81b709b63fdc27f8153014643b407340a3a25204741aa819d01460dbc08980c108f63eec20940a3a252374470580a305ae45e412d41b783da0d540ce8f7f0022448c1ce879f00ae44a20dac78b09a906ce31a8ed483631eac0ae416398a6051466040dd9a56139c64940cb835205f204ac0c71c16429201dc50b0a02058a007c03501ba05e40ae815b01da16fc00783ef0fc6025420a816702aa442c80786250c461e5c01d87391859003e06e817902ba056c80b80cb2216003a0d7c4db01220c747ff41ad82ba1974343800f0b7e2ebc03081788353056c0ea81ad035203b20d6c02b02ba06b46d6836102e906b60ea815a8357173c8658698801f057407685cf0ba205ac0b3800e835301443588741160203da038c1670301015601580ec80a3056c028803502f200ac0768055030600440be80710bba001a038c7e50e66039c0aa81a880ab02b40d5815b0d621e84003817d00e206b40d587e50f1e056c02a8013096204bc50d809080ab014402a41ab806a01440bc815b01ce02b40aa81aa835b01440bc8153015a06ae0be86770e7206a65cf817482e713940b941a189ca0e02009c4f70025060627c801282e313ec009416f89fa004a0b3c427002505860b08012822310b400941078a22004a080c515002503fe0b3801281cb12ec00940e3897a004a033d11f00cd02f606880bc80f3078c03c40c78022456205ec0c70849026e00d80e2812b390c2a84051806a01447a985c1069e041c0b5802b01da220c7488eeb00bd014601a802b01da3d4c0b590f50136220c80b855a806b00d40768095006a03b40d0817d02ba05e41af80510b9e171c87a9017009a02c66b282dd226d00d62e090f5202e05743f28733006a05e405e8051806a05e42e0815d21ea405c02880b08197463c0ba40bd8076098c1978174816305f41af80851b9d02a67fb871e813b02a40768007017a1f4c05887810f4a004c04e80911b160f340808d911a8a0324240863b11a2181a05ed01720163fda058c16b01621df406440b181621df444140b180721fac3d787d30f4a1f943c785bf16660f3404884b509d2001a054c27d2035027637f80b102d60f341f78e911105023e2428182810b19740ba40758bda0602021c35102fa03dc610802b008603b4009813f02ea0ca458084b70276198c1c681d114a231341ad87eb17c21e2485880a8806300ac5f0815b00e605f40ec8e9b02de42bc5cc402b805604440d480950196023c1bd86130d3218540618ec50c7202f406780851b0e0d2c7a1803100ea18dc824841104f2415c0b8408f811e17ac31a8c74811f032c7d980ff1bd500ae2dd8ed301ca00ac31a91c8805700ac8e385bb0bc216c4215802b177209d40478e6b0a3a396483e408f805609d401685bb0bc216c404781ab0d1e235404e41ab9e863cac0188cf91fca03cc7d240e59da6) (ReplayFast.packedGroup 6 0x24fa019c327000500c6451800280473714001401f89be000a00bc0ff22a90056490896701ea23ea009c56d0bfa01944298403080e102468b8d13044a3462007c98d0a0a265a001c0031d52003a001c00f09b600540ae8017002605e4001817d06be220c86487f71c1a001a00bc8830c8a000c0654015801e00e400a400380060054056801700ea406a001c003001e3aa400f9017006100860108324803f00d4026801f009600cc076815d000e03dc0ad81830046010a026c00f1d52405a025c039001d010e80b86b10f42001c6e1815a808310bc695401f96ae005e001800f007200540ae801700823d142e7800f00720054754816b011a405c00f8dcf0d72067c1b28174803f01040304017801e00e40768017001e3aa4441801f202e010c5a5816a8087003c01c801502b901060078039002a057400780391d52220c80b85bb02d6065c0768017169500c60ae800702ea2d240bc40298b7e01c40b38161093e024c06a4021819e36ca00cc5050209003e2718003001e03b4048801902b605f4323801900a203dc8288741211d006600c803302f100660be817506ba3fdc3f28ea70e66054c6a18263003200d400a90c5199a07441c8401982fa05d400780ed1fee0d7470980f6801f00ac7fb817d001e057400386b10fee008400c87cb02f100860038ff702b60764010400f9fee00ac007401986a22e7400940158032005429584e2803300a400a852b003200ac020801702b6088c8da901d03ae04bc3d09017006243c40268073014e287c1d28a288083060c02187c70e5a01040148355002a00a42958019005603b400b8bff10a2074427f8175061e369c1ad876c808700a40188b44808300a45a287a1006343242de8882805300a400a803100aa01043d087a921921d24441817d03be2c048d780f68083121479a817c8063006400a817f1ca60612014c019002a3fdc065817d0306015401e80f700d200ac014817c802b001c00a803d00ee014200ac0150006001a00ac00700320cac015817d0052220c2de854901ce352c5a991d71076005406985170be63b6c2a0401982f200ac0188019009601d483d82dd202e0104076818301921f9a020c04301ce001a018c04301ce001c0bc8033019605e401980410062056a021c04302f200cc0ad4043808601040bb804f019600c62958177005603dc076817d00e6005c17181d900622892027c04302fa001c03b81770351010e0018007000600ac00b807d02e901062e0808702f100ee28589ea805300a40c186450aaa03b407b90c90fd61f1c3d7803b02d6032402187e900c6001a01dc38906561d72014c03b007200a201dc64501da03dc0ae803b21fe05f201dc6450d621fdc2df815d01be056c0ba8365035900a607b832b013a00a407384b7007603dc195809d01ce191402084ff1aba357c0a98415009e2bdc665815a809f146461080e90b7e2db2020c64501da06ac3e48cdd032d003e0ae800f035e2d746e785cf013e03cc058817c801f013c007803b800605f2007c1a906be003c0bc40338082004a011c6ad1a961dac10e843d23da0a2a00bc05f000d004e044800f0026005c01184e2802f01e444180130c8a003c3e987a50f2a19dc3a485bb002e0d4401981d10e12054c70f8006806742ec0c68b0102d900860ae9021000d005e1a88017223600f4019822106b6008400980890b76011c03c88830c8a00ec07f8f648077407c0b28e1302d100ce00b807b0042004c01e800f0112011c441864506a20fec0198057068a054c07f803b21d9015e26590e7027a157466a4033868643541c2402186a2005c88d803d011201ec2a7804703f219a413c809b0066016c8bb401780f6220c3228639002e33742f684ff10661a547f6833b067a16e402b84151ff5005e00980211fda005c07f8056802f004c441801702b901ee06d8013001e011c03c88830c8a1ab40be80070d6a03b40c1804385c6007c3064013801e001c023801300863b3c25b850102ea42ac02fc08f01d9010e01e8c2100f5004e023800f1106017c04881831b161dec3d080db000e03b43d9848502d601d482c815c801f000c00980890b7e003c44180178c8a407c0ba836102f9004e0ae802b01da000c44180790c8a00f40be82e31b56010a007c03d06a203fc044801322360d141a4807b05a6169c0078171020e038c79490b680270d4407f80b500ae022404f803d0c7e0c5c0098171019a041c04085a700660d1c38486af03da3ca42a5801680fb12dc10c407b86a203fc097812706a203fc02b80b51b1e424203cc03d01ed01a605f888280bb455c009405781ca04440b8402386a241fc07f812f02e202d409381112009005e194825680230374694400f81fe0602001c00309c206ba001c00f0006119433890a500220dd41bb8d4e8023003c2708355013e066c02b8003214a19c4232801100f20dbc6a7401181da220c852835b0ce20d540f68dd1012a01a416b8411014236c40d8816a801f004400784ff000613840118175002e039c28c804b161205e402e813b02b601cc0b981551f362d9200bc4e1002e01de26d8ff6802f13840ba815d004613fc00b836500ee05e2011c02309c213fc001817500ba056c7a0806389b6024202ec13b01ce12dc33181ed214a3f9c1ad817915f206d4398402389c2405c27f802306b6005a011c0230006)) (q (ReplayFast.packedGroup 6 0x2045f94013800200140a0802f003637bc06181431be22c2401a8009006200ac68d8cc300d608840404001800a05040168009006237bc06782410002034401783ff0036030c6f88b09006a00ac00980af002e088409c850100e5005e004802b006a00147bf90ad161237c46f780c30282006c017802d0062033c120801301a20ffc0458001015e005c0a18e7b003e01940348bf2802f1414285807302f605ba004c0051bde03440a0803f00ba01bc06785fb005a090431a80090ba601d47419009053a16ca004c005001237bc0a0840f019e01d4016803f00ba090412c8b53213d00260028f7f009600d4004835700cd00260048031000a007c25f8021028200b46f780d1019e102412085fb01161f4c49c875b1fad005632d84b30a0a366a004c40f1fd500160048b53006a007c2078005009e04da002c0350012005c2af83e1004e0064207840b000a0f9c2b08021012a025c7748351032a01444138007002a12140074095807e44ac774818b0f3d0066403822e802f352c004c035003e025434080170032016409d8007168e14140d28d7f0072315402a835b085e002200cc035000e025400b801f097e40f200bc041007e18e400f8095006a001c47881df034a3dc4454835b0032455400b81531815025604d8095006a007c010800712ba23fc49f8e53027600cc4898c57117e0d442c8809f001d026e018802112c5025601080428127003c242893111de03d402b409189663f8c7b440659912045c1b080550242016201bc065006d023e00c8bbd008501c6323800a802b023c038897e801f003c00a4003a186000a047c00f021d023610d8002811304340014027804e000a043c1bd00050216007911e810703e40014081801e09da03fc00f130501ee801800280f3003c5be4077801e43da03ac00f17c101ce007908080e3003c4b5406f9cf2000a036c00f0e4901ae007896e80d3003c4244067801e232a032c00f21cd018e0078e1480c3003c83c405f9fa2000a02ec6670005016e332800280b3003c48b4057801e245202ac00f11590146007837e809f003c0fa404d801e2482022c00f1239010e00789248083003c476403f9b76000a01cc00f1201009601288c2806f003c7734019801e23ac6dc401186a203fc02e400d801e245c1b088f0801700944584009a1320d4407f80191635001600780030016138400280091c2a050c16584df2022228c1ff400980162cfc01c8cc0800b002c59f8413000a33040a59135007e306a002c00f0006348469680050ade34bc2b9800105b215b427084df006e201c5f58e151306009c602800d2382314a002c003001e138400584df006e34842098d2d100e2cfc008855507ce063c3da87bb0eaa1b1400283f70012458c0368bc301ae03847dd8cc104563fa403384f1031202ea002c0031a5a138400584df006e00442aa818f0f761b143db86e708260f9c0bb8d2117d62cfc05980ab08ce11840368d2b1a5200142178fa302b2324a01bc00f00162cfc0fa812d1982052c60d40118016104c59f800d18a600fc60d814b02863302006c00302ee002c26f8b3f026a05241658cc1032640447558bc30862036401b8ed722c5002e0018043001a314c0b18c1b09c201bc20784df08122fac696812d1a3e218c8538d2102ee040c0858c93009a2f0c0cc800b008a004412380010ae601042aa8059024900460018c9302ee34b45f584e119b209642ab80410ada15bc69782d90bf63d8423c8011027101060c787b70dce04642698040808b0ed46968251049633640008557008a15cc10787b5031d01360418003001e010c00681631836137c0968beb156e1a141a8837f0fa634643c08b38801b000c0078135008633047bf8c93034e007c270840f08122fac69680071a3e34840ef81dd122e24946bf8215058e0032025c003021246ca021c00309c2003c4698c5310ae0704695840909a6348201cc06b029644d473d8c1a804b003c48b8035126a009457d88f0804b000c0078917006a24d449f8665007204a40124039801e000c49f80350cca245c49a81d903ea46dc153403589c2000a011c00f122e353449a402197d6000a00cc021085e03fc1a2863f02e1003e0018019001e1384003801f124e008c49881a5115e0d542648505096620d4477813b168e42ac6cb8d7f1206117c3c3878d0f120d9c1b4877b0f221b8c3d1814f041a02dc3b786eb0912395c6df85311cfe17fc07f813f184500660018dc500061384003801f0072006449f893b090a14bc38e8938803300640cd80030966138401c8007006a1214025871d0085012e00184e1000e121429787b312b9010e47c89630a0a42aa01ac00309661384003896712b223ec28284c4803300e401a8003096613840038043006622fc00c88ba806b000c01c801f116200d449d404380061384003801f11e200cc4544039830e000a007c0030fb6003c02183e70071010e00184e1000e007c49b88b703ae03f447b4039800619d431a9064801f40e4007403383ae069407e88fe801f000c00f84e1000e003c49d88bb03ae03f447d400f807200cc00188a3003e04b42708007001e22e42c88beb183e22fc43a84c8801f000c451801f025a138400381d702422fcc5f58c1f02862c9c2c88bdb183a04ec00740398006007c4588035864e000c00f84e1000e228c49c80231ed6) (ReplayFast.packedGroup 5 0xc00f8005000200ac01a8007001224fc47f80331ca622fc06d89128013001400381df0a0a03d42988cbd11ed0016009801f0006011402c800507a2015c0008aeb0056173c2648042800b00040158043003e016400c80148007009c000c0010016000c01a801f000e0d6c08e8065011e0034007800900ee001c259801100861414855848102460012008c00703be008409980631cde0042004c35111fe01040ef8505001214c41a387a904e61d2458088d6800300d4011801b028600040058003000e00dc03f800f003a009400b813b18b500960a1813b18b9008e00f801b0016000c01a8007003a008c07a8c888047047400e802183be03d4729813301f6244a00ec01f00b2010c6bf81451ee1006e00f801b11ae23ec0948e130081006e00f800b007a045a006c01f001a24fa00bc6010bfe005a00cc13b0081002e00f800b1ffe0162005c01f00163ffc478400b801603d4009400b8006007c7ff893e8007007c0018035000e002c02088f103be00746df400b803e00d40038003003600640058059027636fc25987790f0602343c286e3061e365c0a6803909fe07440eb8055027203fc1a890b6803b1e0c3bd87490f423da427f8f1d00bd002e01a801f000e077c09d814d0dbe1b8c370877b0f521d1c6df80231602236c0058099124d006600f893b21660132001c01f003600d408e8007000600741de804d0042006200ec01f000600d4003811d00360094038800b024201540ef8e530122012427f805f06b6384c453801f069e002c00e8ae300a633fc5ff8db52045009600f8021004a016401c84b3061e023400f80790fc9009600f805b1ca62414323809109fe017c036835b00f6021c2228e1311b1000e00f8035000e04a40018040804300d407d80ff06a201ec030401b803600d40108029000e077c099801f03be42ec3d087a90ef61d24580802d004a0264470402d9892235c04c88a8805300d40038041003e01e485e90a28037006c010c04d006a001c0ef813311f5006e01080350036001a010c035000e008400f81df21761e843d187a90ef61e243a490a31602235c83788f08043007c01a84bf000e000c00dc041000a01f200cce53121d005e0ef83931e69004e01a80068003000401a804e800300d401e801f00c6021400081d10026005c73780070a9e03bc01484bf2025005e00980472035004e000801f097e0744044801319ba13fc5eb80068027007c25f800701262c4a000c083000100260a984eb01fd001602b8485009900060028141028639ec584801f006a0024018802b0002004c01d81390eb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25064 : (runProg 6 (evenMask 217) (s25064,get4 s25064 0) p25064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h43 h46 h54 h61 h64 h76 h84 h90 h91 h100 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3911 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z5970,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),(R Z7085 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2885⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4411,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z6358,Z1079,Z1079⟩,⟨Z2030,Z7336,Z2030,Z2030⟩,Z3211⟩,⟨⟨Z386,(R (R Z5327 u26 26) u90 90),Z386,Z386⟩,⟨Z1223,Z6749,Z1223,Z1223⟩,⟨(R u43 Z2402 43),(R Z7641 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3489⟩,⟨⟨(R Z674 u46 46),(R Z5467 u91 91),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1602 u91 91),(R Z6922 u28 28),(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2658,Z3713⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4251,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),Z6046,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1900 117),Z7176,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2936 57)⟩,⟨⟨Z295,Z4671,Z295,Z295⟩,⟨Z1118,Z6498,Z1118,Z1118⟩,⟨Z2070,(R Z7390 u116 116),Z2070,Z2070⟩,Z3320⟩,⟨⟨(R u12 Z453 12),(R (R Z5349 u26 26) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1364 u28 28),Z6782,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2449 u107 107),(R Z7749 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3545⟩,⟨⟨(R Z703 u110 110),Z5519,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1640,Z6959,Z1640,Z1640⟩,(R u117 Z2746 117),Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4282 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),Z6150,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1951,Z7219,Z1951,Z1951⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z322 71),(R Z4953 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z6577,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z7448 u28 28),Z2136,Z2136⟩,Z3355⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5390 u26 26) u90 90),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1490,(R Z6872 u116 116),Z1490,Z1490⟩,(R (R Z2504 u110 110) u128 128),Z3615⟩,⟨⟨(R u71 Z740 71),Z5636,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z6994 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u117 Z2807 117) 126),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4308 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6245,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z7270 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z339 7),(R Z5212 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,(R Z6710 u116 116),Z1191,Z1191⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7578 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3437⟩,⟨⟨Z629,(R (R Z5410 u26 26) u90 90),Z629,Z629⟩,⟨Z1560,(R Z6899 u116 116),Z1560,Z1560⟩,Z2605,Z3663⟩,⟨⟨Z782,Z5823,Z782,Z782⟩,⟨(R u100 Z1741 100),(R Z7051 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u117 Z2853 117),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4067,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z5990 u28 28),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7104,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z269,Z4427,Z269,Z269⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6394 u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2053 u36 36),(R Z7341 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5333 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),Z6753,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2411,Z7654,Z2411,Z2411⟩,Z3500⟩,⟨⟨Z680,(R Z5485 u91 91),Z680,Z680⟩,⟨Z1606,Z6929,Z1606,Z1606⟩,(R Z2662 u116 116),Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4258 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z6061 u28 28),Z897,Z897⟩,⟨(R u117 Z1909 117),Z7191,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4937 u26 26) u90 90) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,Z6514,Z1124,Z1124⟩,⟨(R u100 Z2074 100),Z7400,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3325⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5365 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6791 u116 116),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2453 u107 107),(R Z7754 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3551⟩,⟨⟨(R u7 Z710 7),Z5570,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z6969 u116 116),Z1649,Z1649⟩,(R u117 Z2757 117),Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4286 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),Z6174,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1966,Z7235,Z1966,Z1966⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z327 71),Z4989,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z6641,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),Z7501,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3373⟩,⟨⟨(R u12 Z551 12),(R (R Z5395 u26 26) u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1498 u125 125),Z6886,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 (R u117 Z2538 117) 121),Z3619⟩,⟨⟨(R u71 Z748 71),Z5652,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z7016,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2815 126),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4315 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),Z6298,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),Z7295,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z343 7),Z5310,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1206,Z6717,Z1206,Z1206⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7591 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩,⟨⟨Z638,(R (R Z5417 u26 26) u90 90),Z638,Z638⟩,⟨Z1572,Z6904,Z1572,Z1572⟩,Z2611,Z3672⟩,⟨⟨Z798,Z5842,Z798,Z798⟩,⟨(R u100 Z1751 100),Z7057,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2859,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4111,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z6006,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7118 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2908⟩,⟨⟨Z287,Z4459,Z287,Z287⟩,⟨Z1107,Z6422,Z1107,Z1107⟩,⟨Z2058,Z7350,Z2058,Z2058⟩,Z3257⟩,⟨⟨(R u65 Z424 65),(R (R Z5338 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z6757,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2429,Z7699,Z2429,Z2429⟩,Z3517⟩,⟨⟨Z686,(R Z5496 u91 91),Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),Z6934,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2667,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4263 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z6102,Z909,Z909⟩,⟨Z1924,Z7195,Z1924,Z1924⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z4942 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,(R Z6538 u28 28),Z1128,Z1128⟩,⟨Z2083,Z7423,Z2083,Z2083⟩,Z3331⟩,⟨⟨(R Z491 u90 90),(R (R Z5372 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6808 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7766 u28 28) u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3578⟩,⟨⟨(R u7 Z719 7),Z5607,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u128 128),Z6975,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R u117 Z2766 117) u125 125),Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4291 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z6193 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1974 u110 110),(R Z7248 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z331 71),Z5040,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z6654,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2204 43),(R Z7510 u116 116),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3380⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R Z5400 u26 26) u90 90),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u126 Z1536 126),Z6890,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 (R u117 Z2550 117) 121),Z3635⟩,⟨⟨Z758,Z5763,Z758,Z758⟩,⟨Z1729,(R Z7036 u116 116),Z1729,Z1729⟩,Z2830,Z3835⟩⟩,⟨⟨⟨Z194,(R Z4330 u91 91),Z194,Z194⟩,⟨(R u117 Z1056 117),Z6314,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z7301,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5317 u26 26) u90 90) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,Z6732,Z1212,Z1212⟩,⟨Z2334,(R Z7596 u28 28),Z2334,Z2334⟩,Z3451⟩,⟨⟨Z647,(R Z5429 u91 91),Z647,Z647⟩,⟨Z1582,Z6910,Z1582,Z1582⟩,Z2620,Z3690⟩,⟨⟨(R Z805 u76 76),Z5860,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1757,Z7071,Z1757,Z1757⟩,(R u117 Z2864 117),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4199,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z6029,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),(R Z7131 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z291,Z4624,Z291,Z291⟩,⟨Z1113,Z6450,Z1113,Z1113⟩,⟨Z2064,Z7364,Z2064,Z2064⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z5344 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,Z6767,Z1352,Z1352⟩,⟨Z2437,(R Z7736 u28 28),Z2437,Z2437⟩,Z3530⟩,⟨⟨Z695,(R Z5508 u91 91),Z695,Z695⟩,⟨Z1634,Z6941,Z1634,Z1634⟩,(R (R Z2689 u20 20) u36 36),Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4272 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z6126,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z7203,Z1937,Z1937⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4947 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z6550 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z7435,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3341⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R (R Z5377 u26 26) u90 90),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1475,(R Z6837 u116 116),Z1475,Z1475⟩,⟨(R u108 Z2485 108),Z7831,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3596⟩,⟨⟨(R u7 Z725 7),Z5627,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1669 1),Z6981,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R u117 Z2771 117) u125 125),Z3799⟩⟩,⟨⟨⟨Z88,(R (R Z4303 u26 26) u90 90),Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),Z6210,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1981 7),Z7262,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z5194 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z6677,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u43 Z2214 43) u44 44),(R Z7526 u28 28),(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,Z3386⟩,⟨⟨Z621,(R (R Z5405 u26 26) u90 90),Z621,Z621⟩,⟨(R Z1547 u90 90),Z6894,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2581 u54 54),Z3645⟩,⟨⟨Z774,Z5817,Z774,Z774⟩,⟨(R Z1735 u36 36),Z7042,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2843,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4366 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),Z6330,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),(R Z7322 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5322 u26 26) u90 90) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),Z6737,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7631,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3469⟩,⟨⟨Z653,(R Z5441 u91 91),Z653,Z653⟩,⟨Z1594,Z6918,Z1594,Z1594⟩,Z2652,Z3707⟩,⟨⟨(R Z809 u76 76),Z5958,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1792 100),Z7079,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2869,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4058 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z819 1),Z5974,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7093 u116 116),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2888⟩,⟨⟨Z247,Z4416,Z247,Z247⟩,⟨Z1082,(R Z6362 u28 28),Z1082,Z1082⟩,⟨Z2038,Z7337,Z2038,Z2038⟩,Z3231⟩,⟨⟨Z387,(R (R Z5329 u26 26) u90 90),Z387,Z387⟩,⟨Z1224,Z6750,Z1224,Z1224⟩,⟨Z2404,Z7642,Z2404,Z2404⟩,Z3491⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5472 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1603,Z6923,Z1603,Z1603⟩,Z2659,Z3715⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4254 u26 26) u90 90) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z6054,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1902,(R Z7186 u116 116),Z1902,Z1902⟩,(R u57 Z2937 57)⟩,⟨⟨Z296,Z4672,Z296,Z296⟩,⟨Z1119,Z6502,Z1119,Z1119⟩,⟨Z2071,Z7391,Z2071,Z2071⟩,Z3322⟩,⟨⟨(R u12 Z455 12),(R (R Z5350 u26 26) u90 90),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1365 u28 28),(R Z6783 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2450 u107 107),(R Z7751 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3546⟩,⟨⟨(R Z704 u110 110),Z5541,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1643,(R Z6961 u28 28),Z1643,Z1643⟩,(R u117 Z2748 117),Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4283 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z6162 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1954,Z7224,Z1954,Z1954⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z324 71),(R Z4956 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z6594 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R Z7450 u28 28),Z2145,Z2145⟩,Z3357⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5391 u26 26) u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1495 u125 125),(R Z6876 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2507,Z3616⟩,⟨⟨(R u71 Z742 71),Z5637,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z6996 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2809 126),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4310 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z6273,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z7276 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u7 Z340 7),Z5233,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,Z6713,Z1197,Z1197⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z7588 u28 28),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3439⟩,⟨⟨Z631,(R (R Z5411 u26 26) u90 90),Z631,Z631⟩,⟨Z1564,Z6900,Z1564,Z1564⟩,(R Z2607 u116 116),Z3665⟩,⟨⟨Z787,Z5826,Z787,Z787⟩,⟨Z1744,Z7052,Z1744,Z1744⟩,(R u117 Z2854 117),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4071,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z5994,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7107,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z270,Z4430,Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z6406,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2055 u36 36),Z7342,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3254⟩,⟨⟨(R u65 Z418 65),(R (R Z5334 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R Z6754 u28 28),Z1228,Z1228⟩,⟨(R u43 Z2413 43),Z7657,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3501⟩,⟨⟨Z681,(R Z5486 u91 91),Z681,Z681⟩,⟨Z1614,(R Z6930 u116 116),Z1614,Z1614⟩,(R Z2663 u116 116),Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4259 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z6062 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1911 117),(R Z7192 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z306 7),(R (R Z4938 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,Z6522,Z1125,Z1125⟩,⟨(R u100 Z2075 100),Z7402,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3326⟩,⟨⟨(R Z488 u76 76),(R (R Z5366 u26 26) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z6794,Z1447,Z1447⟩,⟨Z2454,(R Z7760 u28 28),Z2454,Z2454⟩,Z3572⟩,⟨⟨(R u7 Z713 7),Z5580,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u128 128),Z6970,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u117 Z2758 117),Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4287 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),Z6178,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,(R Z7236 u116 116),Z1969,Z1969⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z328 71),Z4990,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z6642,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7503,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3375⟩,⟨⟨(R u12 Z557 12),(R (R Z5396 u26 26) u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1499 u125 125),Z6887,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2541 121),Z3620⟩,⟨⟨(R u71 Z749 71),Z5709,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z7020 u116 116),Z1706,Z1706⟩,(R u126 Z2816 126),Z3830⟩⟩,⟨⟨⟨Z141,(R Z4316 u91 91),Z141,Z141⟩,⟨Z1051,Z6305,Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z7296,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5313 u26 26) u90 90) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),Z6719,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7592 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3446⟩,⟨⟨Z641,(R Z5420 u91 91),Z641,Z641⟩,⟨Z1574,Z6905,Z1574,Z1574⟩,(R Z2612 u116 116),Z3675⟩,⟨⟨Z799,Z5846,Z799,Z799⟩,⟨(R u100 Z1752 100),(R Z7058 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2860,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z6010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7119,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2914⟩,⟨⟨Z288,Z4467,Z288,Z288⟩,⟨Z1108,Z6430,Z1108,Z1108⟩,⟨Z2059,(R Z7357 u28 28),Z2059,Z2059⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5339 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),Z6761,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2430,(R Z7733 u28 28),Z2430,Z2430⟩,Z3519⟩,⟨⟨Z689,(R Z5500 u91 91),Z689,Z689⟩,⟨(R (R Z1631 u28 28) u64 64),Z6935,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2668,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4264 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),Z6110,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,Z7199,Z1925,Z1925⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z4944 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z6542 u28 28),Z1129,Z1129⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7425,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3333⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5374 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6815,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R u7 Z720 7),Z5612,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u128 128),Z6976,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R (R u117 Z2767 117) u125 125),Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4294 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R Z6194 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u110 110),(R Z7252 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z332 71),Z5041,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z6661,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),Z7511,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3382⟩,⟨⟨Z599,(R (R Z5401 u26 26) u90 90),Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z6891 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 (R u117 Z2551 117) 121),Z3641⟩,⟨⟨Z768,Z5765,Z768,Z768⟩,⟨Z1730,Z7037,Z1730,Z1730⟩,Z2832,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4342 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),Z6318,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),Z7308,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5319 u26 26) u90 90) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),Z6733,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2336,Z7615,Z2336,Z2336⟩,Z3454⟩,⟨⟨Z649,(R Z5432 u91 91),Z649,Z649⟩,⟨Z1583,Z6912,Z1583,Z1583⟩,Z2623,Z3691⟩,⟨⟨(R Z806 u76 76),Z5862,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,(R Z7072 u28 28),Z1763,Z1763⟩,(R u117 Z2865 117),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z6030,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u53 53),(R Z7132 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R Z2928 u128 128)⟩,⟨⟨Z292,Z4648,Z292,Z292⟩,⟨Z1114,(R Z6454 u28 28),Z1114,Z1114⟩,⟨(R u100 Z2067 100),Z7377,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3317⟩,⟨⟨Z436,(R (R Z5345 u26 26) u90 90),Z436,Z436⟩,⟨Z1358,(R Z6777 u116 116),Z1358,Z1358⟩,⟨Z2441,(R Z7738 u28 28),Z2441,Z2441⟩,Z3531⟩,⟨⟨(R Z700 u110 110),Z5510,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1635,Z6947,Z1635,Z1635⟩,(R (R Z2690 u20 20) u36 36),Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4274 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z6130 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7204,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4949 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z6558 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z7442 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z5379 u26 26) u90 90),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1484,(R Z6839 u28 28),Z1484,Z1484⟩,⟨(R u108 Z2487 108),(R Z7846 u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3611⟩,⟨⟨(R u71 Z733 71),Z5629,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z6983,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u117 Z2800 117) 126),Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4305 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6213,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z7263 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5198 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z6682 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z7529 u28 28) u116 116),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3388⟩,⟨⟨Z625,(R (R Z5406 u26 26) u90 90),Z625,Z625⟩,⟨Z1553,Z6895,Z1553,Z1553⟩,(R Z2582 u54 54),Z3649⟩,⟨⟨(R u12 Z775 12),Z5818,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1736 u36 36),(R Z7043 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2848 u53 53),Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4367 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,Z6337,Z1070,Z1070⟩,⟨(R u71 Z2021 71),Z7326,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5324 u26 26) u90 90) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R Z6738 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7634,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3472⟩,⟨⟨Z654,(R Z5454 u91 91),Z654,Z654⟩,⟨Z1595,Z6919,Z1595,Z1595⟩,Z2655,Z3708⟩,⟨⟨(R Z810 u76 76),Z5961,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1794 100),(R Z7080 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2876,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4059 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),Z5978,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1848 100),Z7095,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2897⟩,⟨⟨Z267,Z4419,Z267,Z267⟩,⟨Z1088,Z6370,Z1088,Z1088⟩,⟨Z2044,Z7338,Z2044,Z2044⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z5330 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),Z6751,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2407 43),(R (R Z7650 u28 28) u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3495⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5482 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1604 u91 91),Z6926,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R Z2660 u116 116),Z3716⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4255 u26 26) u90 90) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z6057,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1903 117),Z7188,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2941 57)⟩,⟨⟨Z297,Z4727,Z297,Z297⟩,⟨Z1121,Z6506,Z1121,Z1121⟩,⟨Z2072,Z7396,Z2072,Z2072⟩,Z3323⟩,⟨⟨Z473,(R (R Z5351 u26 26) u90 90),Z473,Z473⟩,⟨(R Z1366 u28 28),Z6785,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2451,(R (R Z7752 u28 28) u116 116),Z2451,Z2451⟩,Z3547⟩,⟨⟨Z705,Z5550,Z705,Z705⟩,⟨Z1644,Z6964,Z1644,Z1644⟩,(R u117 Z2749 117),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4284 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),Z6170,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,(R Z7225 u116 116),Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z325 71),(R Z4964 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z6622 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7489,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3359⟩,⟨⟨(R u12 Z547 12),(R (R Z5392 u26 26) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1496 u125 125),Z6884,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2509 57),Z3617⟩,⟨⟨(R u71 Z745 71),Z5638,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R Z6999 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2812 126),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4311 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z6286 u116 116),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z7285 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z341 7),Z5301,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),Z6715,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2295,(R Z7589 u28 28),Z2295,Z2295⟩,Z3441⟩,⟨⟨Z632,(R (R Z5415 u26 26) u90 90),Z632,Z632⟩,⟨Z1566,Z6901,Z1566,Z1566⟩,(R Z2608 u116 116),Z3666⟩,⟨⟨Z788,Z5837,Z788,Z788⟩,⟨(R u100 Z1749 100),Z7054,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u117 Z2855 117),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4079,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5998,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1857 100),Z7109,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z271,Z4439,Z271,Z271⟩,⟨Z1103,(R Z6409 u28 28),Z1103,Z1103⟩,⟨(R Z2056 u36 36),Z7347,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3255⟩,⟨⟨(R u65 Z421 65),(R (R Z5335 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,Z6755,Z1232,Z1232⟩,⟨(R u43 Z2418 43),(R Z7658 u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3505⟩,⟨⟨Z683,(R Z5489 u91 91),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6931,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2664 u116 116),Z3724⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4260 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z6082,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1914 117),Z7193,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z4939 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1126,(R Z6526 u116 116),Z1126,Z1126⟩,⟨Z2076,(R Z7409 u116 116),Z2076,Z2076⟩,Z3327⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5367 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1461,Z6795,Z1461,Z1461⟩,⟨Z2463,(R (R Z7761 u28 28) u116 116),Z2463,Z2463⟩,Z3574⟩,⟨⟨(R u7 Z714 7),Z5586,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u128 128),Z6971,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u117 Z2761 117),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4288 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),Z6186,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1971 u110 110),(R Z7238 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z329 71),Z5034,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z6646 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2177 108),Z7505,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3376⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z5397 u26 26) u90 90),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1530 126),Z6888,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2542 121),Z3632⟩,⟨⟨(R u71 Z751 71),Z5715,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z7021,Z1712,Z1712⟩,(R u126 Z2818 126),Z3832⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4318 u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u117 Z1053 117),Z6306,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),(R Z7297 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5314 u26 26) u90 90) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z6720,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7594 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3447⟩,⟨⟨Z644,(R Z5421 u91 91),Z644,Z644⟩,⟨Z1578,Z6906,Z1578,Z1578⟩,Z2613,Z3677⟩,⟨⟨Z800,Z5850,Z800,Z800⟩,⟨(R u100 Z1754 100),Z7068,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u117 Z2862 117),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4191 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z6018,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z7126 u116 116),Z1871,Z1871⟩,Z2920⟩,⟨⟨Z289,Z4562,Z289,Z289⟩,⟨Z1109,(R Z6442 u116 116),Z1109,Z1109⟩,⟨(R u100 Z2061 100),(R Z7359 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5341 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z6762 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2431,(R Z7734 u28 28),Z2431,Z2431⟩,Z3524⟩,⟨⟨Z690,(R Z5501 u91 91),Z690,Z690⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6936 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2671,Z3739⟩⟩,⟨⟨⟨Z35,(R (R Z4269 u26 26) u90 90),Z35,Z35⟩,⟨Z917,Z6114,Z917,Z917⟩,⟨Z1928,(R Z7200 u116 116),Z1928,Z1928⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4945 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z6546 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z7431,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨Z493,(R (R Z5375 u26 26) u90 90),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z6818,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7824,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3591⟩,⟨⟨(R u7 Z722 7),Z5616,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z6979,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u117 Z2769 117) u125 125),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4295 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),Z6202,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1976 u110 110),(R Z7254 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u71 Z333 71),Z5056,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z6662,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u43 Z2212 43) u44 44),Z7513,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,Z3384⟩,⟨⟨Z609,(R (R Z5402 u26 26) u90 90),Z609,Z609⟩,⟨(R u126 Z1542 126),Z6892,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2560,Z3642⟩,⟨⟨(R u12 Z770 12),Z5766,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1732,Z7038,Z1732,Z1732⟩,Z2833,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4350 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),Z6322,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2016 71),Z7309,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5320 u26 26) u90 90) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1215 84),Z6734,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7624,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3456⟩,⟨⟨Z651,(R Z5433 u91 91),Z651,Z651⟩,⟨Z1588,(R Z6915 u116 116),Z1588,Z1588⟩,Z2632,Z3692⟩,⟨⟨(R Z807 u76 76),Z5872,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,Z7073,Z1765,Z1765⟩,(R u117 Z2866 117),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4223,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z6034,Z864,Z864⟩,⟨(R Z1897 u53 53),(R Z7134 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z293,Z4651,Z293,Z293⟩,⟨Z1115,(R Z6486 u116 116),Z1115,Z1115⟩,⟨(R u100 Z2068 100),(R Z7386 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3318⟩,⟨⟨Z440,(R (R Z5346 u26 26) u90 90),Z440,Z440⟩,⟨(R Z1362 u28 28),Z6779,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2443,(R (R Z7739 u28 28) u116 116),Z2443,Z2443⟩,Z3533⟩,⟨⟨(R Z701 u110 110),Z5511,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1637,Z6950,Z1637,Z1637⟩,(R (R Z2691 u20 20) u36 36),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4275 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z6134,Z943,Z943⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7213 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4950 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z7444 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5380 u26 26) u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1485,(R Z6841 u28 28),Z1485,Z1485⟩,⟨Z2489,(R Z7852 u116 116),Z2489,Z2489⟩,Z3613⟩,⟨⟨(R u71 Z736 71),Z5630,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z6990 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u117 Z2803 117) 126),Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6214,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1986 7),Z7264,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z5201 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6686,Z1182,Z1182⟩,⟨(R u108 Z2280 108),Z7567,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3390⟩,⟨⟨Z626,(R (R Z5407 u26 26) u90 90),Z626,Z626⟩,⟨Z1554,Z6896,Z1554,Z1554⟩,(R Z2585 u54 54),Z3651⟩,⟨⟨(R u12 Z776 12),Z5820,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1738 u36 36),Z7044,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2850,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4371,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z6342 u116 116),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z7332,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5325 u26 26) u90 90) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1221 84),Z6745,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2347 u125 125),Z7636,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3475⟩,⟨⟨Z657,(R Z5462 u91 91),Z657,Z657⟩,⟨(R Z1600 u91 91),Z6920,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2656,Z3710⟩,⟨⟨Z811,Z5962,Z811,Z811⟩,⟨(R u100 Z1797 100),Z7083,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2878,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4060 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z7097 u28 28),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z268,Z4425,Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),Z6382,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2052 u36 36),Z7340,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5332 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),Z6752,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2408 43),Z7653,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3498⟩,⟨⟨Z679,(R Z5483 u91 91),Z679,Z679⟩,⟨(R Z1605 u91 91),Z6927,(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R Z2661 u116 116),Z3718⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4256 u26 26) u90 90) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z894 84),Z6058,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1905 117),Z7189,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2945 57)⟩,⟨⟨Z298,(R (R Z4921 u26 26) u90 90),Z298,Z298⟩,⟨Z1123,Z6510,Z1123,Z1123⟩,⟨(R u100 Z2073 100),Z7399,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3324⟩,⟨⟨Z484,(R (R Z5363 u26 26) u90 90),Z484,Z484⟩,⟨(R u84 Z1438 84),Z6790,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2452 u107 107),(R Z7753 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3550⟩,⟨⟨(R u7 Z707 7),Z5564,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,Z6965,Z1646,Z1646⟩,(R u117 Z2755 117),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4285 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),Z6173,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1963,Z7227,Z1963,Z1963⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z326 71),Z4986,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z6634,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7491 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3372⟩,⟨⟨(R u12 Z548 12),(R (R Z5394 u26 26) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1497 u125 125),Z6885,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 Z2535 121),Z3618⟩,⟨⟨(R u71 Z746 71),Z5646,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z7003,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2813 126),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4312 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),Z6294,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),Z7293,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z342 7),Z5305,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),Z6716,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,(R Z7590 u28 28),Z2310,Z2310⟩,Z3443⟩,⟨⟨Z635,(R (R Z5416 u26 26) u90 90),Z635,Z635⟩,⟨Z1571,Z6903,Z1571,Z1571⟩,(R Z2610 u116 116),Z3670⟩,⟨⟨Z794,Z5841,Z794,Z794⟩,⟨(R u100 Z1750 100),Z7056,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2856,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4099,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z6002,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z7116 u116 116),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2907⟩,⟨⟨Z286,Z4443,Z286,Z286⟩,⟨Z1105,(R Z6410 u28 28),Z1105,Z1105⟩,⟨(R u100 Z2057 100),Z7348,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3256⟩,⟨⟨(R u65 Z422 65),(R (R Z5337 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z6756,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,(R (R Z7695 u28 28) u116 116),Z2425,Z2425⟩,Z3506⟩,⟨⟨Z684,(R Z5494 u91 91),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6932,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2665,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4262 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z6094 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1919,Z7194,Z1919,Z1919⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z310 7),(R (R Z4941 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1127,Z6530,Z1127,Z1127⟩,⟨Z2080,(R Z7413 u28 28),Z2080,Z2080⟩,Z3328⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5371 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6804 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7762 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R u7 Z716 7),Z5606,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u128 128),Z6973,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u117 Z2764 117),Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4290 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z6190,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1972 u110 110),(R Z7246 u116 116),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3018⟩,⟨⟨(R u71 Z330 71),Z5037,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z6650,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u110 110),Z7506,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3378⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R (R Z5398 u26 26) u90 90),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u126 Z1535 126),Z6889,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 (R u117 Z2544 117) 121),Z3633⟩,⟨⟨Z754,Z5741,Z754,Z754⟩,⟨Z1720,(R Z7025 u116 116),Z1720,Z1720⟩,Z2825,Z3833⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4319 u91 91),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1054,(R Z6310 u28 28),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z7298,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5316 u26 26) u90 90) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z6729 u116 116),Z1210,Z1210⟩,⟨Z2332,(R (R Z7595 u28 28) u116 116),Z2332,Z2332⟩,Z3449⟩,⟨⟨Z646,(R Z5426 u91 91),Z646,Z646⟩,⟨Z1581,(R Z6907 u28 28),Z1581,Z1581⟩,Z2619,Z3689⟩,⟨⟨Z804,Z5852,Z804,Z804⟩,⟨Z1755,Z7070,Z1755,Z1755⟩,(R u117 Z2863 117),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4196 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z6022 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z7130 u28 28),Z1893,Z1893⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z290,Z4570,Z290,Z290⟩,⟨Z1112,Z6446,Z1112,Z1112⟩,⟨(R u100 Z2062 100),(R (R Z7360 u28 28) u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5342 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z6764,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2435,(R Z7735 u28 28),Z2435,Z2435⟩,Z3528⟩,⟨⟨Z692,(R Z5502 u91 91),Z692,Z692⟩,⟨Z1633,Z6937,Z1633,Z1633⟩,Z2677,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4271 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z6118,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z7201,Z1931,Z1931⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4946 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z6549 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7432 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3337⟩,⟨⟨(R u12 Z499 12),(R (R Z5376 u26 26) u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1473 u61 61),(R Z6827 u116 116),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7830 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3594⟩,⟨⟨(R u7 Z723 7),Z5625,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z6980 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u117 Z2770 117) u125 125),Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4302 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z6206,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,(R (R Z7255 u28 28) u116 116),Z1977,Z1977⟩,(R u57 Z3022 57)⟩,⟨⟨Z334,(R (R (R Z5193 u26 26) u90 90) u91 91),Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z6666 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u43 Z2213 43) u44 44),(R Z7520 u116 116),(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,Z3385⟩,⟨⟨Z620,(R (R Z5403 u26 26) u90 90),Z620,Z620⟩,⟨(R u126 Z1546 126),Z6893,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2576,Z3644⟩,⟨⟨(R u12 Z771 12),Z5777,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1734 u36 36),Z7041,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2842,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4359 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),Z6329,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),Z7320,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5321 u26 26) u90 90) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1217,Z6736,Z1217,Z1217⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7630 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3458⟩,⟨⟨Z652,(R Z5438 u91 91),Z652,Z652⟩,⟨Z1589,Z6917,Z1589,Z1589⟩,Z2651,Z3696⟩,⟨⟨Z808,Z5954,Z808,Z808⟩,⟨(R Z1788 u36 36),Z7074,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2868,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4227,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z6041,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1899,(R (R Z7135 u28 28) u116 116),Z1899,Z1899⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z294,Z4663,Z294,Z294⟩,⟨Z1116,(R Z6494 u28 28),Z1116,Z1116⟩,⟨(R u100 Z2069 100),Z7389,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3319⟩,⟨⟨(R u12 Z444 12),(R (R Z5347 u26 26) u90 90),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R Z1363 u28 28),Z6781,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2448 u107 107),(R Z7743 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3534⟩,⟨⟨(R Z702 u110 110),Z5516,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1638,(R Z6957 u116 116),Z1638,Z1638⟩,(R (R Z2692 u20 20) u36 36),Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4276 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),Z6142,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7217 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4951 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z6566 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),(R Z7447 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3353⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5381 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1487,(R Z6843 u28 28),Z1487,Z1487⟩,(R u108 Z2498 108),Z3614⟩,⟨⟨(R u71 Z739 71),Z5633,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z6992 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u117 Z2806 117) 126),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6226 u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1987 7),Z7265,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5206 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1184,(R Z6702 u116 116),Z1184,Z1184⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7568 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3433⟩,⟨⟨Z628,(R (R Z5409 u26 26) u90 90),Z628,Z628⟩,⟨Z1557,Z6898,Z1557,Z1557⟩,Z2596,Z3661⟩,⟨⟨(R u12 Z777 12),Z5821,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1739 100),Z7050,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u117 Z2852 117),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z6354,Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z7334,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5326 u26 26) u90 90) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R Z6746 u116 116),Z1222,Z1222⟩,⟨Z2401,Z7637,Z2401,Z2401⟩,Z3488⟩,⟨⟨Z663,(R Z5463 u91 91),Z663,Z663⟩,⟨(R Z1601 u91 91),Z6921,(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2657,Z3712⟩,⟨⟨(R u1 Z814 1),Z5966,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z7084,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2884,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25064 ok25064)
