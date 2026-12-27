import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s39017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 107762474844186) (lf 57349)) (node (lf 4362346527) (lf 8412670146501176623132) (lf 4362346527) (lf 4362346527)) (node (lf 55530505150469) (lf 918844282260521032) (lf 55530505150469) (lf 55530505150469)) (node (lf 1099008066820260036) (lf 2007120) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187977) (lf 1080962875944468532) (lf 104464611147812) (lf 1187977)) (node (lf 11812520100) (lf 1080958476085805100) (lf 11812520100) (lf 11812520100)) (node (lf 110514274869385) (lf 1026937270387376212) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927727) (lf 6125012661583527231496) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 954873081494143048) (lf 8781541988576371720240) (lf 11879587985)) (node (lf 62126769446957) (lf 1116991671688314932) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965261) (lf 1103503963624030216) (lf 7583965261) (lf 7583965261)) (node (lf 7986667575) (lf 81373255860236) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757323341960) (lf 1117012562409111563) (lf 1071978769856446558) (lf 118757323341960)) (node (lf 1107989974220161174) (lf 1026932871938015290) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 1130496975696117792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 8781623033578455236620) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335429) (lf 1026906486276390940) (lf 8191327230915257237530) (lf 1335429)) (node (lf 11208532131) (lf 8855473069064303984668) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 8486484168583169130568) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1103490773510832196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 981884783653765174) (lf 11140726822) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 7822239241346715402292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 1080989262411497558) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129789796400) (lf 7453232278088559411208) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 7748434236364146507923) (lf 1117002668079775816) (lf 118760409858116) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 8043681236124437119030) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 134699570298892) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 7969687071156861091852) (lf 2105595) (lf 2105595))) (node (node (lf 120407194820755) (lf 1117019160754192486) (lf 972886377069412422) (lf 120407194820755)) (node (lf 106115691372703) (lf 1035953265466703930) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 1130511269615927332) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 7453277320681902964756) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 94567328825388) (lf 891817190561988640) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 900814488306401324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 8412670172889455689804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 1130525565817438282) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723245044590002182) (lf 5771837451) (lf 8781650069469870669862) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 9150449850652492824628) (lf 97318390292621) (lf 97318390292621)) (node (lf 43985633050636) (lf 1117012562409242714) (lf 43985633050636) (lf 43985633050636)) (node (lf 679987) (lf 122054918258696) (lf 679987) (lf 679987))) (node (node (lf 12147990677) (lf 116554004594699) (lf 852048) (lf 12147990677)) (node (lf 12148170915) (lf 954863183674900534) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 1130493676490096662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7919747166) (lf 855777397084340236) (lf 7919747166) (lf 7919747166))) (node (node (lf 88521223397517) (lf 8043591149838238384156) (lf 122052770775120) (lf 88521223397517)) (node (lf 141300197744801) (lf 8412634137495366893632) (lf 141300197744801) (lf 141300197744801)) (node (lf 122610177917086) (lf 1130514568285077542) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178801) (lf 111060741341206) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 900818890580885556) (lf 7453250307880231714852) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 9150485875051465343020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 8855473095452583051340) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177933) (lf 1130534363252768862) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 954868683447631936) (lf 104465013801002) (lf 1187857)) (node (lf 3154468903) (lf 8486457135990288580660) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1103472077786349576) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 882780300735184904) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 125353386082390) (lf 972886383914582086) (lf 12282159251)) (node (lf 1098977826827436180) (lf 8855473083357955145782) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 1130494776270176282) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 909831587729326092) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 864776896133988380) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 8412697187890150195264) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 138000118644778) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 90170288537626) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 774704907143184412) (lf 118757591285786) (lf 548869)) (node (lf 10805829789) (lf 1026906483659030556) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342723) (lf 8412670170690432434248) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820014244) (lf 16846143582) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 221195) (lf 1116991672963498036) (lf 972867685371740196) (lf 221195)) (node (lf 11812503688) (lf 8486529189186280128556) (lf 11812503688) (lf 11812503688)) (node (lf 110514207752328) (lf 8855473099850629562452) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957436235982) (lf 7231817306008113594376) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812111379) (lf 981894679258415176) (lf 8781650074967428808752) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1116992771199549494) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (node (lf 136356019617974) (lf 8781316788803793485836) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 32437539397651) (lf 125351439925259) (lf 8191246189211708604484) (lf 32437539397651)) (node (lf 3959832618) (lf 1026937269984591930) (lf 3959832618) (lf 3959832618)) (node (lf 50033282596890) (lf 138001461280800) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 1080949681804935196) (lf 747685504442744864) (lf 1597575)) (node (lf 11476983971) (lf 9150666010240467468316) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 8486529204579442917448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805189808295) (lf 1130514570432561222) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 1080963975456096310) (lf 130853024677926) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 8486322028001467220020) (lf 94569476931722) (lf 94569476931722)) (node (lf 927853687049044106) (lf 1117019159478976598) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303419363505) (lf 93467615510536) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 29139004465157) (lf 981896878281670732) (lf 13288210502) (lf 29139004465157)) (node (lf 16174817457) (lf 8855337975369133785142) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547396) (lf 1130525561656688652) (lf 48384216547396) (lf 48384216547396)) (node (lf 2105589) (lf 855771899526119436) (lf 2105589) (lf 2105589))) (node (node (lf 981870491076804746) (lf 136348770959466) (lf 972886378143219782) (lf 981870491076804746)) (node (lf 105565935485086) (lf 126450951569466) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832738461) (lf 134701180911652) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 122055723565076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 1035922481624170540) (lf 1071961175657136160) (lf 2483200005)) (node (lf 125905692565667) (lf 864785692227010604) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 981896874993303628) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642313) (lf 134705073340496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433745) (lf 125353654517818) (lf 7969786166841337839658) (lf 1433745)) (node (lf 130304007577741) (lf 8043681235024925491252) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 9150621013826612281444) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 891817188951375880) (lf 2007267) (lf 2007267))) (node (node (lf 14295670933) (lf 1026937272333533268) (lf 130856380121176) (lf 14295670933)) (node (lf 819754100241744018) (lf 1026920777310191670) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232775720983) (lf 16442900502) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018097) (lf 855780695619272716) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223348365) (lf 7379517370382741323804) (lf 8781650096957661364312) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 8043735284817523802176) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6376071201) (lf 1103512761730449446) (lf 6376071201) (lf 6376071201)) (node (lf 3350935) (lf 10067181590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 98965106901044) (lf 8781415881189735350308) (lf 581639)) (node (lf 12282290339) (lf 8486421102795223040044) (lf 12282290339) (lf 12282290339)) (node (lf 57729259986953) (lf 981901273039814740) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 7305541231908302716936) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 1026926274868150283) (lf 1071961176328224810) (lf 5435957261)) (node (lf 11879702695) (lf 1026919677798563892) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1130496974085505032) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 8191246156226359771144) (lf 2007253) (lf 2007253))) (node (node (lf 10134659209) (lf 126453166162006) (lf 111063425744970) (lf 10134659209)) (node (lf 64874877435942) (lf 954868679756480570) (lf 64874877435942) (lf 64874877435942)) (node (lf 66526426882121) (lf 138001461231642) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 1071961174314958860) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 9150449837458353291292) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 9150566950839874437184) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1130512369932877872) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 7305658335394219212826) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548875) (lf 85771235573788) (lf 999903581216423962) (lf 548875)) (node (lf 12953329821) (lf 1116978477548617756) (lf 12953329821) (lf 12953329821)) (node (lf 125907840311491) (lf 9150539933640156676168) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 16846274670) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 900819990092513334) (lf 8781415882289246978086) (lf 1269899)) (node (lf 58826892337187) (lf 1035922479409578028) (lf 58826892337187) (lf 58826892337187)) (node (lf 1663051) (lf 9150666041026793046100) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 87970057289736) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 1556560) (lf 10403094675)) (node (lf 11879702701) (lf 864791189785149494) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 1130496974353940492) (lf 6107619411) (lf 6107619411)) (node (lf 8121139304) (lf 7969669056758351577100) (lf 8121139304) (lf 8121139304))) (node (node (lf 50031738707987) (lf 1117018060974129252) (lf 972885277557784644) (lf 50031738707987)) (node (lf 12953559221) (lf 125351037157434) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 1103503965234642976) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 87970862596116) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 810742500255236140) (lf 107762877497376) (lf 1335443)) (node (lf 15235113123) (lf 9150395803058917769260) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 1035937872572366920) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 1130525565549002822) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980775231620) (lf 109960223064122) (lf 104464745562150) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 954862082686664756) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 8486529214475047567450) (lf 1679437) (lf 1679437)) (node (lf 1153054011731837104) (lf 8191120055436793167880) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182981059645083369476) (lf 1035940073810214988) (lf 130855172161606) (lf 10182981059645083369476)) (node (lf 1466419) (lf 8412634131997808754742) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1130493676355878932) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 855774098549407756) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236557) (lf 7379472334386467536924) (lf 999910174259544138) (lf 18143888236557)) (node (lf 532528) (lf 136347495776314) (lf 532528) (lf 532528)) (node (lf 778327) (lf 1130534359360454692) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 84672461881366) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 1080958477897957420) (lf 909815091028377632) (lf 10000343173)) (node (lf 12148056197) (lf 9150449846254446313516) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177416278150) (lf 1117004865827684428) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076801099) (lf 134706147213392) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695883) (lf 9329000506) (lf 111062083518506) (lf 1695883)) (node (lf 8707655931444491223180) (lf 9150485879449511854132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1080990361923174502) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 999903580008464392) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 1035944471856726100) (lf 891820491110137924) (lf 117110136283269)) (node (lf 3557179412) (lf 8412697182392592056374) (lf 3557179412) (lf 3557179412)) (node (lf 47834326425623) (lf 1130512368188047382) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 107761535320076) (lf 3162371) (lf 3162371))) (node (node (lf 8117288054694580748428) (lf 8043600157037493141532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 8855392024062220468288) (lf 1597507) (lf 1597507)) (node (lf 6308954144) (lf 1103489672254357546) (lf 6308954144) (lf 6308954144)) (node (lf 3342661) (lf 972859988790345750) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 1026919677798285323) (lf 111061680865316) (lf 1630343)) (node (lf 15503646887) (lf 8043735273822407524396) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 1080980466318360660) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211051) (lf 5682272789415183171592) (lf 7584211051) (lf 7584211051))) (node (node (lf 3288604689) (lf 105562445267008) (lf 8191264189316566958122) (lf 3288604689)) (node (lf 12819226795) (lf 1116991671688151092) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 138001461084168) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 909801898499457032) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563860617) (lf 136347495612427) (lf 118760007204944) (lf 14563860617)) (node (lf 105015642841239) (lf 954873077803057210) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 137999044706330) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 8781541968785162420236) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 8486403079600620503068) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8855473088855513284672) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264549) (lf 1130522265537675312) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342673) (lf 855777398023864346) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820095219302428) (lf 8781541976481743814682) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 109958277021768) (lf 125908377215173) (lf 125908377215173)) (node (lf 65428391780391) (lf 16845881424) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 42334217805837) (lf 954863182198259723) (lf 12752044070) (lf 42334217805837)) (node (lf 58827831861283) (lf 1116987273641803820) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291179273090748661770) (lf 1080983764853276758) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856913457) (lf 91268592222216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 109960491778120) (lf 15973466222) (lf 12013723795)) (node (lf 16174686383) (lf 9150449851752004452406) (lf 16174686383) (lf 16174686383)) (node (lf 14698586323) (lf 1103489670241091596) (lf 14698586323) (lf 14698586323)) (node (lf 140754200477940) (lf 84671790792716) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85232590957989897410068490) (lf 1080990361923141643) (lf 999906876395864132) (lf 85232590957989897410068490)) (node (lf 12685058205) (lf 1035947767908483130) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1130500274499485732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 8781370836397368541204) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 900814492802809900) (lf 122056528871456) (lf 1089541)) (node (lf 55528894275619) (lf 819749695953223724) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 1117002666804592712) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 1130534361642156102) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385035) (lf 116557292929082) (lf 8781541983078813581350) (lf 385035)) (node (lf 26391299309580) (lf 8043645206227906461748) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388872717) (lf 1035947768177016922) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 108860778528776) (lf 974931) (lf 974931))) (node (node (lf 99516339626131) (lf 1080976070084001868) (lf 13556842570) (lf 99516339626131)) (node (lf 3557187603) (lf 954863182332723254) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 1103500665894404116) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941693) (lf 7305658327697637818380) (lf 1941693) (lf 1941693))) (node (node (lf 17594132414476) (lf 9150359765465805717532) (lf 1071967769371410506) (lf 17594132414476)) (node (lf 106115691421873) (lf 900825484362317888) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376087639) (lf 16845684774) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 8191075027137100775446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 98959939239947) (lf 91270471270436) (lf 11074117765)) (node (lf 125905692565637) (lf 8043681230626878980140) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1026932872340865100) (lf 48933166964805) (lf 48933166964805)) (node (lf 60480320978986) (lf 138003205652568) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1433759) (lf 136347495383051) (lf 11409358890) (lf 1433759)) (node (lf 1433647) (lf 9150503893848021368884) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1103458883646619656) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 7453367386077380771848) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044682629126) (lf 1117009265149542484) (lf 107764891058244) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 1026920777712959542) (lf 99517816152213) (lf 99517816152213)) (node (lf 4353854988144777773078) (lf 1130525562327777302) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3227907) (lf 122055186694156) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615890572) (lf 8855256896282189807644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 1035933474257289280) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1130514568553513002) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 855771900465643546) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 98963160465419) (lf 130852890460196) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 981879282807259180) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 981901274113589332) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833839) (lf 7453160220494521352200) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 1116998270033264704) (lf 118759067680816) (lf 10805715085)) (node (lf 16040583343) (lf 8855464075059188760628) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1103492968507588616) (lf 16040845519) (lf 16040845519)) (node (lf 974935) (lf 8191327221019652587528) (lf 974935) (lf 974935))) (node (node (lf 14563942537) (lf 1035947770391609434) (lf 999917877283504216) (lf 14563942537)) (node (lf 135802505322647) (lf 1035937872303685690) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 137999044902938) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 8781559983183671934988) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 918820093004709916) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7822338331533634011208) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531914428452) (lf 16443277380) (lf 55531914428452) (lf 55531914428452)) (node (lf 3342697) (lf 765696604417376282) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 108861986488346) (lf 90117)) (node (lf 4362346525) (lf 8855392004271011168284) (lf 4362346525) (lf 4362346525)) (node (lf 97926090784102505085681668) (lf 8855355999663247949896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 2056272) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1646729) (lf 1116991671687872519) (lf 972881984123240484) (lf 1646729)) (node (lf 96768164659336) (lf 1116987273641639980) (lf 96768164659336) (lf 96768164659336)) (node (lf 119310502125705) (lf 8855464092651374805076) (lf 119310502125705) (lf 119310502125705)) (node (lf 110620845065368920025317422) (lf 6272586614173472079880) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 792721505079361672) (lf 109960223178824) (lf 972874282441506864) (lf 792721505079361672)) (node (lf 62125695672337) (lf 9150666023434607001652) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583965257) (lf 1130525561388253192) (lf 7583965257) (lf 7583965257)) (node (lf 16712130791) (lf 855765302456254476) (lf 16712130791) (lf 16712130791))) (node (node (lf 118757994446984) (lf 1117012563684425818) (lf 130854635290728) (lf 118757994446984)) (node (lf 1107986125593821334) (lf 1080976068271767610) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51683154083914) (lf 1130500274231050272) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293455) (lf 6272586620770541846548) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 1035913683047514123) (lf 972862188887408666) (lf 1597573)) (node (lf 11476967587) (lf 9150620974244193681436) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 981894677043822664) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 134703328395332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 1026920779927552054) (lf 118758396592166) (lf 112711552868493)) (node (lf 783720904639398026) (lf 819754093999734836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410282221763) (lf 1117018059967332438) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129789599792) (lf 7969741112153366380552) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1220629) (lf 954875280248963148) (lf 122058944790596) (lf 1220629)) (node (lf 132504104607917) (lf 8412616117599299239990) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 137998105182220) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 8781343810401557757964) (lf 2056429) (lf 2056429))) (node (node (lf 711654513434574986) (lf 131948912394247) (lf 999907975236288582) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 125351439925306) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853149) (lf 1103490771363348516) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 8781442893991406600212) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 981879286095626284) (lf 909831589071503392) (lf 1409392645)) (node (lf 11611185315) (lf 1026915279751823404) (lf 11611185315) (lf 11611185315)) (node (lf 113812943986883) (lf 954875278302806092) (lf 113812943986883) (lf 113812943986883)) (node (lf 66528037642341) (lf 138002266128458) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187979) (lf 9328836666) (lf 96768432144426) (lf 1187979)) (node (lf 95119232770189) (lf 7527172400960118521908) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9150666044325327929434) (lf 112713566560397) (lf 112713566560397)) (node (lf 64877763379250) (lf 9127657480) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14295474325) (lf 116557561380948) (lf 15972810832) (lf 14295474325)) (node (lf 12148170899) (lf 8855392018564662329398) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 1130494776001740822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 966766) (lf 7305676342096147333132) (lf 966766) (lf 966766))) (node (node (lf 103914654638235) (lf 8412526031313100505116) (lf 1071978764487606352) (lf 103914654638235)) (node (lf 141300197630113) (lf 8855355995265201438784) (lf 141300197630113) (lf 141300197630113)) (node (lf 14966964382) (lf 137999850012710) (lf 14966964382) (lf 14966964382)) (node (lf 3211569) (lf 10066984982) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 900818890849321012) (lf 765702101975515172) (lf 73735)) (node (lf 10847144907794593103878) (lf 7822338316140471222316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9150621000632472748108) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177901) (lf 134706147213416) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 105562176667712) (lf 972881984525893674) (lf 1140957193)) (node (lf 7449468971) (lf 8855392017465150701620) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 1130493675550572552) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 7453376393276635529224) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12282224791) (lf 125353654517846) (lf 999907981678854214) (lf 12282224791)) (node (lf 9002857884217955877012) (lf 9150620988537844842550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 1130496975293464602) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 104463000535052) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 8043645193033766928412) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8486484164185122619456) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 16443113520) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 7969732114849716273178) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286727) (lf 810733704162213916) (lf 122056126218266) (lf 286727)) (node (lf 106113677910173) (lf 1035913683047989276) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853827) (lf 8486457146985404858440) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 2007144) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 100059450884107) (lf 8191327236412815376420) (lf 352267)) (node (lf 1400875) (lf 1026915280154820652) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 9150621005030519259220) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957436235950) (lf 7305604282303086018568) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5570207763) (lf 1026930675263766600) (lf 13154893892) (lf 5570207763)) (node (lf 91882494649641645491191824) (lf 7379562420672666271798) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 1130488178260787212) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 82472767504396) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442067) (lf 125353654567012) (lf 891820485338775620) (lf 50029725442067)) (node (lf 3959832602) (lf 1080980466318344250) (lf 3959832602) (lf 3959832602)) (node (lf 122610379350171) (lf 1130512368859136032) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 693635711844433940) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 1116978478555529244) (lf 7453250305681208459296) (lf 1204363)) (node (lf 12013854883) (lf 6715425585324827770924) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 1026930673317609544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 134703462613062) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7526974222789667537028) (lf 1116992772475125814) (lf 882809991709884454) (lf 7526974222789667537028)) (node (lf 95668988559498) (lf 8855256909476329340980) (lf 95668988559498) (lf 95668988559498)) (node (lf 981897982156300426) (lf 131948912394326) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140753663541484) (lf 855777396815904776) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46732801187861) (lf 1026932874287022156) (lf 118760544075846) (lf 46732801187861)) (node (lf 16174686353) (lf 9150485880549023481910) (lf 16174686353) (lf 16174686353)) (node (lf 48384216547348) (lf 134699570495500) (lf 48384216547348) (lf 48384216547348)) (node (lf 2105581) (lf 7453205258689818394636) (lf 2105581) (lf 2105581))) (node (node (lf 981871590588432522) (lf 1117024658043895920) (lf 999907975907491910) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 1080990361923141690) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 1103503965503078436) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 130851816718356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 94565113888779) (lf 882793493264105504) (lf 4630683653)) (node (lf 12148121765) (lf 8043645201829859950636) (lf 12148121765) (lf 12148121765)) (node (lf 927851487757353094) (lf 1026932871938097228) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13282160193960349040712) (lf 138003608223824) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1695889) (lf 126450682773515) (lf 8781442906086034505770) (lf 1695889)) (node (lf 130303739076749) (lf 8412616116499787612212) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1080989262411546724) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 909831587460890632) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 1026937269984591883) (lf 14899019870) (lf 99516339626117)) (node (lf 1482805) (lf 1035927976699150390) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 16845553686) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249018049) (lf 7453277316283856453644) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638221) (lf 7527091322972686172188) (lf 1071975465952804952) (lf 103914654638221)) (node (lf 9445602264933595480224) (lf 8412670166292385923136) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6376005665) (lf 1130500274902138922) (lf 6376005665) (lf 6376005665)) (node (lf 3178821) (lf 130851950936086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 98961818288139) (lf 855780697229885476) (lf 1122439)) (node (lf 15503515811) (lf 8855355984270085161004) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852101) (lf 1026937269984608340) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080994217999302828) (lf 7453115184498247565320) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2214731785) (lf 1026926277485690944) (lf 7453367404769078444074) (lf 2214731785)) (node (lf 12819243183) (lf 1035926877187522612) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1130500272620437512) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 891787499989942280) (lf 2007221) (lf 2007221))) (node (node (lf 14563860629) (lf 9329000534) (lf 999910180702109770) (lf 14563860629)) (node (lf 64874877435926) (lf 105558888153146) (lf 64874877435926) (lf 64874877435926)) (node (lf 5973385289) (lf 1130511268944838682) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 7453367388276404027404) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 7527172387765978988572) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8486529200181396406336) (lf 14161600707) (lf 14161600707)) (node (lf 1035953273856082082) (lf 1130514568956166192) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 747682205907861530) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 864776899690758172) (lf 1071961175254482970) (lf 286739)) (node (lf 106113677893777) (lf 8412697168098940895260) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 981894675970048072) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427989127239) (lf 138001864179780) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1400971) (lf 900819990360948790) (lf 96768163708966) (lf 1400971)) (node (lf 58827831877675) (lf 8855473077860397006892) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829040083011) (lf 1026940568519524438) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407076245678) (lf 855771899257683976) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013707411) (lf 1035937872303685643) (lf 14497071192) (lf 12013707411)) (node (lf 106114751783085) (lf 8043645207327418089526) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 1130500272888872972) (lf 5839151123) (lf 5839151123)) (node (lf 8121139288) (lf 675616916899020812) (lf 8121139288) (lf 8121139288))) (node (node (lf 85231410240267290920763402) (lf 1117018061242564708) (lf 999906875724660804) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 126450683002938) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 1130525562998865952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 855771900062990356) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 819749699509993516) (lf 108862389141536) (lf 1597587)) (node (lf 8338730055520019054755) (lf 7379517379178834346028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 8855473093253559795784) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 134703462809670) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 139275) (lf 109955995090955) (lf 1071961176059789350) (lf 139275)) (node (lf 24741897609229) (lf 1116991671687921716) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 1026940568922259546) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753663541424) (lf 8781415865796572561416) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10537312403) (lf 112157300195339) (lf 13556645962) (lf 10537312403)) (node (lf 3691421747) (lf 8486421108292781178934) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1130500273425743892) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 7969732107153134878732) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 111057654382666) (lf 15944730714125)) (node (lf 532512) (lf 1117024657037197370) (lf 532512) (lf 532512)) (node (lf 6376054815) (lf 1130496976098770982) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 855768601662275606) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 1116987273641295879) (lf 8781559994178788212768) (lf 11074084997)) (node (lf 15369412773) (lf 7527172396562072010796) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 8855419052257054507084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801067) (lf 138004682096720) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302663) (lf 131948912001035) (lf 11409162282) (lf 1302663)) (node (lf 8707709976289488486540) (lf 7822338320538517733428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 1117019159479009382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023635) (lf 104462732296200) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 116557561544788) (lf 107764890861636) (lf 7822230220957683957892)) (node (lf 29140413874196) (lf 8486484158687564480566) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232641372183) (lf 1130514567211335702) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 111060070252556) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939732) (lf 8412535038512355262492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 9150539929242110165056) (lf 4765294659) (lf 4765294659)) (node (lf 5906235424) (lf 1130511270018580522) (lf 5906235424) (lf 5906235424)) (node (lf 3162439) (lf 8191327228716233981974) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 1026919680415924276) (lf 11006509092) (lf 1122313)) (node (lf 127005875298467) (lf 8412670155297269645356) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 1117009263874195540) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211047) (lf 6272568599774962565128) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436088337) (lf 1080969473014235200) (lf 909820590197129258) (lf 5436088337)) (node (lf 16040452267) (lf 8412697181293080428596) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1103489669972656136) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 972852292208951304) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747849) (lf 136348770959446) (lf 122058542137424) (lf 10805747849)) (node (lf 100617327796375) (lf 109956934729786) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 1103500666297057306) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 909804095912099852) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 8855337961075482624028) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 9150620994035402981440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 1130525564072607792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342675) (lf 7231889373497756303386) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 954848892238331932) (lf 972862187813601306) (lf 1106053)) (node (lf 2617548835) (lf 8855464061865049227292) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 1080973869248593992) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 138003609010270) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 954863185889493046) (lf 107763280150566) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 9150666019036560490540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918090) (lf 1117012562409111638) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856716849) (lf 855775197792616456) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 1080973870792310856) (lf 108864805060676) (lf 14161207443)) (node (lf 132504104607919) (lf 7527172402059630149686) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 1103490769752735756) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437720) (lf 855768600991186956) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 87421711769747) (lf 1080990363735162982) (lf 1071964470836527172) (lf 87421711769747)) (node (lf 12684992669) (lf 119853881704506) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 16845668388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 7969732111551181389844) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 954857684640038923) (lf 10738270240) (lf 872488965)) (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 9150666034429723279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 138002265931850) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647179) (lf 116553870163979) (lf 909818391173873702) (lf 647179)) (node (lf 24741830492172) (lf 8412580087702768582708) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099844) (lf 8855473103149164445786) (lf 43985633099844) (lf 43985633099844)) (node (lf 974899) (lf 111059801817096) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 1117004866834595916) (lf 130855440597066) (lf 117108525670547)) (node (lf 3959873587) (lf 8043735279319965663286) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 1130525562193559572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 7453232280287582666764) (lf 1810621) (lf 1810621))) (node (node (lf 15944663597068) (lf 6715425576528734748700) (lf 999917870841004112) (lf 15944663597068)) (node (lf 106115691421857) (lf 8412616123096857378880) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967062734) (lf 138001461329958) (lf 14967062734) (lf 14967062734)) (node (lf 3162411) (lf 90170020102166) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 98965375107124) (lf 855775199671664676) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8412616112101741101100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 8855464088253328293964) (lf 57729259987013) (lf 57729259987013)) (node (lf 60480320782378) (lf 134705073422430) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695903) (lf 136348770959418) (lf 882809991978319914) (lf 1695903)) (node (lf 3288719403) (lf 954862082821095476) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1130480481410842632) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 882780299124572168) (lf 2056371) (lf 2056371))) (node (node (lf 10256777044238822162438) (lf 119855827861590) (lf 1071964476205285444) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 8855464076158700388406) (lf 103915996881045) (lf 103915996881045)) (node (lf 4353854988144777674774) (lf 137998776467478) (lf 4353854988144777674774) (lf 4353854988144777674774)) (node (lf 3252619) (lf 9396092940) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 9150404801462079504412) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 105560230510656) (lf 5570617411) (lf 5570617411)) (node (lf 6778806307) (lf 138000118448170) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 7453205266386399789082) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188989884648439812) (lf 98965375500340) (lf 882809991575666724) (lf 1188989884648439812)) (node (lf 11879637129) (lf 1026915279752052780) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874249) (lf 8855419056655101018196) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960527) (lf 675614716265152520) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456909) (lf 918844284206678088) (lf 11812012080) (lf 11879456909)) (node (lf 1450033) (lf 1035926877456089140) (lf 1450033) (lf 1450033)) (node (lf 1071978770998051014) (lf 1130514566271811592) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974903) (lf 972852293282758664) (lf 974903) (lf 974903))) (node (node (lf 87970997764232) (lf 119853881704455) (lf 118760007336024) (lf 87970997764232)) (node (lf 135801968320663) (lf 1080973869248479290) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006204616) (lf 1130534358689366042) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162383) (lf 972854491232206860) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 8855355975473992138780) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 918844280918343752) (lf 55530505183301) (lf 55530505183301)) (node (lf 57181383196708) (lf 16443293766) (lf 57181383196708) (lf 57181383196708)) (node (lf 3162479) (lf 855780696558796826) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 111061009776666) (lf 155653)) (node (lf 4362346513) (lf 9150539909450900865052) (lf 4362346513) (lf 4362346513)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 16443441240) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1138699) (lf 1116991672695062580) (lf 104464611344420) (lf 1138699)) (node (lf 11141415048) (lf 8855419034664868462636) (lf 11141415048) (lf 11141415048)) (node (lf 119310502109321) (lf 9150611997831264501844) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192058063) (lf 84671522357256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 109960491614280) (lf 972874283515314224) (lf 1204243)) (node (lf 62126769446929) (lf 900819985864540214) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901283135817486237712) (lf 134699302060040) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 7453151215494289850380) (lf 16712130743) (lf 16712130743))) (node (node (lf 118757994430600) (lf 1035953265466703883) (lf 891820483728162884) (lf 118757994430600)) (node (lf 1107989974220062870) (lf 1117004865827602490) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51683154083866) (lf 16442982432) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326223) (lf 84672327663636) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 1035913685531148316) (lf 6272631663363885400096) (lf 1204359)) (node (lf 12013838499) (lf 1080949679992946716) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8855419050058031251528) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 1103500669115629636) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 1035927979182309430) (lf 122056931524646) (lf 112710479093893)) (node (lf 783720904639398026) (lf 8043600170231632674868) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416439491) (lf 126450951569494) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129386946608) (lf 8191102041038283653128) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 29139004465171) (lf 954875280517398604) (lf 13154189380) (lf 29139004465171)) (node (lf 132503030833297) (lf 8486403093894271664182) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 1103500665357533196) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056413) (lf 6272613637970259607564) (lf 2056413) (lf 2056413))) (node (node (lf 8043492070650799079562) (lf 131948912394251) (lf 108858631127110) (lf 8043492070650799079562)) (node (lf 105565935550638) (lf 1080989262411497530) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832804045) (lf 1130512369127571492) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 111060607123476) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 104464342712352) (lf 2483134469)) (node (lf 12148056227) (lf 1116987273641410604) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 8855392030659290234956) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454227529) (lf 1130534361910591562) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187975) (lf 119852807700491) (lf 855780697632538666) (lf 1187975)) (node (lf 130303739125901) (lf 7822320306140008218676) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 1035953265735155812) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 130851011411976) (lf 2023669) (lf 2023669))) (node (node (lf 12147925125) (lf 981901273039798283) (lf 122060286967896) (lf 12147925125)) (node (lf 12282388643) (lf 9150539923744552026166) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587207) (lf 1130496975025029142) (lf 48934106587207) (lf 48934106587207)) (node (lf 966750) (lf 7453250294686092181516) (lf 966750) (lf 966750))) (node (node (lf 86322065875085) (lf 8855247889082935050268) (lf 130849266532432) (lf 86322065875085)) (node (lf 869299194305052832) (lf 9150503900445091135552) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 122610177917086) (lf 1130525563401519142) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 118757322850326) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 918833289358835764) (lf 7969759141945038684196) (lf 188423)) (node (lf 10847144912193109417990) (lf 918828887755554860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745223) (lf 1117004865827848268) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676941) (lf 5534653800828964536328) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 105562445103168) (lf 999903582290165802) (lf 2214731789)) (node (lf 7449468967) (lf 9150539922645040398388) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 1130494775062216712) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 891787498379329544) (lf 2040053) (lf 2040053))) (node (node (lf 819742003734659206) (lf 126452897726550) (lf 108864402686022) (lf 819742003734659206)) (node (lf 1098981675319459988) (lf 1116992771199942710) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973401673) (lf 1130500273828397082) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 972881982512627724) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 8486367050803601473564) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 981890278997311552) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 16845766704) (lf 15369789603) (lf 15369789603)) (node (lf 3260747) (lf 91269800181786) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548871) (lf 819740903416971292) (lf 891817190159335450) (lf 548871)) (node (lf 12953329823) (lf 85769021210652) (lf 12953329823) (lf 12953329823)) (node (lf 125907571876035) (lf 954873079279550536) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273482311) (lf 2056296) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 614411) (lf 100064886734902) (lf 93469628776486) (lf 614411)) (node (lf 32438747504683) (lf 8855464070661142249516) (lf 32438747504683) (lf 32438747504683)) (node (lf 118760746303624) (lf 1080980466318524500) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080995317645164718) (lf 693629114774667272) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 1026930672914726923) (lf 13289111622) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 7527136373262611120182) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704933443) (lf 1130491476795719692) (lf 5704933443) (lf 5704933443)) (node (lf 66528440295513) (lf 855766401967898636) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738724379) (lf 1080989262411497483) (lf 909834882237677636) (lf 50031738724379)) (node (lf 3959767066) (lf 1117009263874179130) (lf 3959767066) (lf 3959767066)) (node (lf 122610245066955) (lf 1130514567882424352) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 8781343814799604269076) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 1116978477548142603) (lf 765699902952259616) (lf 1335435)) (node (lf 15235080355) (lf 7822230229749414133804) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 8855464086054305038408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 138001997496390) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7527046280383705464964) (lf 105557411708939) (lf 972881984257458214) (lf 7527046280383705464964)) (node (lf 1417261) (lf 9150404814656219037748) (lf 1417261) (lf 1417261)) (node (lf 981896882577490058) (lf 136347495776342) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1153054011731837104) (lf 7305676339897124077576) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182836931262867980292) (lf 1026932871938015243) (lf 122059079008326) (lf 10182836931262867980292)) (node (lf 132504104607889) (lf 7822338321638029361206) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734747664404) (lf 1103512759985618956) (lf 46734747664404) (lf 46734747664404)) (node (lf 2105565) (lf 720652911562194956) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 1117024658312331376) (lf 8781650087062056714310) (lf 1286173)) (node (lf 105015575691422) (lf 1117019159478976570) (lf 105015575691422) (lf 105015575691422)) (node (lf 6376087639) (lf 1130525563267301412) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 999903580813770772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 891800692518862880) (lf 4630814725)) (node (lf 11611185285) (lf 864785693569187884) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 1035940071327055948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 16442523728) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1302667) (lf 126453166161978) (lf 12752076842) (lf 1302667)) (node (lf 6936768500368374268044) (lf 8486403092794760036404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464516) (lf 1117018059967381604) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007219) (lf 104462732099592) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 1026937272601968724) (lf 130856782774366) (lf 117108525670533)) (node (lf 29140413874196) (lf 1080963973643943990) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106488855) (lf 138001461198870) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952513) (lf 7969786150348663422988) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682637) (lf 7822239228152575868956) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231053472) (lf 8486457142587358347328) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 5973352481) (lf 16845717546) (lf 5973352481) (lf 5973352481)) (node (lf 3195205) (lf 909831588400414742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 98965375336500) (lf 7969786163542802956324) (lf 1237127)) (node (lf 12282355879) (lf 9150503889449974857772) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874309) (lf 1035944469373567060) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 5534689829625983565832) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1035933474257109003) (lf 8781541985277836836906) (lf 3288473609)) (node (lf 16040468655) (lf 98963160743988) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 16442785800) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 8781541966586139164680) (lf 2023543) (lf 2023543))) (node (node (lf 10805764233) (lf 131950724382806) (lf 111063425941578) (lf 10805764233)) (node (lf 531454995955236886) (lf 1116998268757737530) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 8120901717) (lf 1130512368456482842) (lf 8120901717) (lf 8120901717)) (node (lf 3260681) (lf 882782498147827724) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 900805693153017884) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 1026926275271098432) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 138000521101360) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 8781397861293667696666) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 900805696441352220) (lf 882790194729222170) (lf 548883)) (node (lf 12953329809) (lf 8486484144393913319452) (lf 12953329809) (lf 12953329809)) (node (lf 117111747322053) (lf 1026930672914841672) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 138001998397510) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 918834388870463542) (lf 7305703377987562766374) (lf 1663115)) (node (lf 32438747488291) (lf 9150620983040286703660) (lf 32438747488291) (lf 32438747488291)) (node (lf 58829979623499) (lf 1035947767908483158) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 7231862342004387381256) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 1035937874786959432) (lf 14899724382) (lf 14161191059)) (node (lf 132503030849709) (lf 8412580088802280210486) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586627) (lf 16845471756) (lf 6107586627) (lf 6107586627)) (node (lf 8121024600) (lf 8781325796003048243212) (lf 8121024600) (lf 8121024600))) (node (node (lf 85232590831888008332066826) (lf 126450951569419) (lf 107759119499332) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 136347495612474) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675210) (lf 137999447556128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 7453205263087864905748) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 94567328596012) (lf 111061412429856) (lf 1597603)) (node (lf 1351717) (lf 7527091331768779194412) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 9150620998433449492552) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 138001997692998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 109960491499578) (lf 7453376409769309945894) (lf 253969)) (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 8855464095949909688410) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663525040) (lf 12751798280) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 12147925139) (lf 112159515033676) (lf 118760812511306) (lf 12147925139)) (node (lf 3959857203) (lf 8855355989767643299894) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237829) (lf 138001461182484) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 91268860657676) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 774704903586414620) (lf 972888577166475338) (lf 18143888187405)) (node (lf 4362469408) (lf 7527172407557188288576) (lf 4362469408) (lf 4362469408)) (node (lf 778319) (lf 1130500274633703462) (lf 778319) (lf 778319)) (node (lf 3260711) (lf 87970996813846) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 87967910199328) (lf 13221568645)) (node (lf 15369281669) (lf 7822320301741961707564) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 9150566957436944203852) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 1103503968992739416) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 131950724382778) (lf 118758665027626) (lf 1433735)) (node (lf 8707709974640019669132) (lf 8412634130898297126964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 9150666050922397696102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 1071961174046523400) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1080980468130512980) (lf 972885284402954308) (lf 1237015)) (node (lf 3557064724) (lf 9150566945342316298294) (lf 3557064724) (lf 3557064724)) (node (lf 65426780905495) (lf 137998776270870) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 9395896332) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 8486322014807327686684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 981890277923536960) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1103490771766001706) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 6272613645666841002010) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 1035926877187244043) (lf 118758262374436) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 8855392013067104190508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 8412697198885266473044) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856897071) (lf 82472499068936) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 999892582073499690) (lf 5436219409)) (node (lf 12819226791) (lf 8855419039062914973748) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1103490769484300296) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 999873890375827464) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942549) (lf 1026940571136852058) (lf 12751536208) (lf 14563942549)) (node (lf 105015642742935) (lf 981894675969933370) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 1103503964831989786) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 7969903243938975268876) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 9150485866255372320796) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1116998268758081600) (lf 1613893) (lf 1613893)) (node (lf 57181383442500) (lf 2007230) (lf 57181383442500) (lf 57181383442500)) (node (lf 3318163) (lf 7305676349792728727578) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 85771235803164) (lf 999883785980477466) (lf 1138821)) (node (lf 2885984291) (lf 9150611967044938924060) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 1117002666804428872) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 16845881448) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 100064618528822) (lf 108862791794726) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 7379517383576880857140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 1035953265466703958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454063665) (lf 7231871349203642138632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 1080973871060746312) (lf 111063828348996) (lf 12013756563)) (node (lf 12953460909) (lf 7822320307239519846454) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 140754200461528) (lf 7453178237092054122508) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 120407194837147) (lf 1117019160485757030) (lf 909835983359918150) (lf 120407194837147)) (node (lf 864795044384964764) (lf 1080983764853276730) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9224371956382669815962) (lf 138001461313572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 91269397528596) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 954857688331354156) (lf 130852622024736) (lf 1409359877)) (node (lf 55528894275589) (lf 8486322023603420708908) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 954875276960628812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 1103500669518282826) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 253959) (lf 116557561364538) (lf 8781559997477323096102) (lf 253959)) (node (lf 26391299260428) (lf 8486367063997741006900) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099788) (lf 9150621008329054142554) (lf 43985633099788) (lf 43985633099788)) (node (lf 811091) (lf 9127460872) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 1117004867103031372) (lf 14496235600) (lf 117110136283283)) (node (lf 3959840787) (lf 8412670160794827784246) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406036) (lf 1130488178931875862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445858999802391134396) (lf 8781397853597086302220) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 17594132365324) (lf 7379508363183486566428) (lf 118754235842640) (lf 17594132365324)) (node (lf 106115691323553) (lf 9150485886046581620800) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610177917086) (lf 1103490771497566246) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195179) (lf 91269531746326) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 864790088797028363) (lf 93469494558756) (lf 11074183301)) (node (lf 1368103) (lf 8486403088396713525292) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9150611993433217990732) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830449360938) (lf 138003608305758) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695919) (lf 900825487919087680) (lf 891817191233077290) (lf 1695919)) (node (lf 3288719399) (lf 8043735278220454035508) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1130485978969063432) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7969876220142187741192) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 119852807929867) (lf 909835989131280454) (lf 84023517546408279781031942)) (node (lf 1098981675319574692) (lf 9150611981338590085174) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 1130491477735243802) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 882809989965053964) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 1026906483658801180) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 1080969471202082880) (lf 5570650179) (lf 5570650179)) (node (lf 7181492323) (lf 1130525563669954602) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 8191075029336124031002) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188989885118226438) (lf 1080962874132037639) (lf 891817190830424100) (lf 1188989885118226438)) (node (lf 11879620745) (lf 1035922479141011500) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 9150566961834990714964) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960495) (lf 7969669054559328321544) (lf 7449960495) (lf 7449960495))) (node (node (lf 10805715081) (lf 918844284475113544) (lf 130853695766576) (lf 10805715081)) (node (lf 62126769446959) (lf 8855473082258443518004) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448841) (lf 134699301863432) (lf 5436448841) (lf 5436448841)) (node (lf 7986798679) (lf 999873891047030792) (lf 7986798679) (lf 7986798679))) (node (node (lf 972865490509791368) (lf 119856096428122) (lf 1071975471321563224) (lf 972865490509791368)) (node (lf 855784546461073558) (lf 1117002666804314170) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 1130493677161185312) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 8191327223218675843084) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104918) (lf 9150503880653881835548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 8412634141893413404744) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 16845946950) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244399) (lf 8781442897289941483546) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 10335420442) (lf 286725)) (node (lf 10625612834976808796176) (lf 981870486714236956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681115941660810297348) (lf 954873077937373256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 16443490398) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 106507) (lf 1116991671687872523) (lf 1071961175925571620) (lf 106507)) (node (lf 11812520072) (lf 9150566939844758159404) (lf 11812520072) (lf 11812520072)) (node (lf 118760746303684) (lf 1035944469642133588) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507192058031) (lf 855768600722751496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 981894675969933323) (lf 8781623053369664536624) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 954863182198292534) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1103512759717183496) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 666609716033650700) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1035953267949748324) (lf 7969885260326791331908) (lf 1269787)) (node (lf 32439015923739) (lf 116554004594746) (lf 32439015923739) (lf 32439015923739)) (node (lf 51683154018330) (lf 16845635616) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178773) (lf 855768601528057876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 85771235967004) (lf 91270202834976) (lf 1335431)) (node (lf 15235063971) (lf 1116978477548781596) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 9150566955237920948296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 134703328591940) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 100064887128118) (lf 11140923430) (lf 112711552966797)) (node (lf 95669055742090) (lf 8412535051706494795828) (lf 95669055742090) (lf 95669055742090)) (node (lf 8043708269824413548682) (lf 1080990361923141718) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192107185) (lf 8781397851398063046664) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801122323) (lf 112159514869836) (lf 111063962566726) (lf 46732801122323)) (node (lf 12953460881) (lf 900819988146356278) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 1103503963892465676) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 87970325725196) (lf 2056381) (lf 2056381))) (node (node (lf 981871590655615114) (lf 131950724382826) (lf 1071965570347958342) (lf 981871590655615114)) (node (lf 105565935550622) (lf 1117018059967332410) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832803997) (lf 1130514568150859812) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 9932767252) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 1026915282369413164) (lf 104464342908960) (lf 4630618117)) (node (lf 15369281699) (lf 7822284272944942678060) (lf 15369281699) (lf 15369281699)) (node (lf 127007486189767) (lf 9150539935839179931724) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738633) (lf 134704670638160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302673) (lf 119856096297018) (lf 7453277332776530870314) (lf 1302673)) (node (lf 97318390243469) (lf 900818887292551220) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 8855473108646722584676) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056437) (lf 882809989696618504) (lf 2056437) (lf 2056437))) (node (node (lf 14295408773) (lf 981901276328181844) (lf 14496366680) (lf 14295408773)) (node (lf 12282388627) (lf 981884780365398070) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1130500273559961622) (lf 52232775721031) (lf 52232775721031)) (node (lf 901214) (lf 7969759128750899150860) (lf 901214) (lf 901214))) (node (node (lf 103914386186381) (lf 9150395794262824747036) (lf 999917871512141912) (lf 103914386186381)) (node (lf 1153027620231151792) (lf 954868679890862144) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6376071249) (lf 137999850209318) (lf 6376071249) (lf 6376071249)) (node (lf 3309873) (lf 122055857782806) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 954862086377865268) (lf 8191120070829955956772) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8412634126500250615852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 9150666036628746534988) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 76974940848136) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 981890281211904064) (lf 104465013997610) (lf 3288473613)) (node (lf 11879702699) (lf 981883680853770292) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1103475376321282056) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 7969885227341442498568) (lf 2007269) (lf 2007269))) (node (node (lf 10805764245) (lf 126450683002891) (lf 1071965575716913222) (lf 10805764245)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 16845586458) (lf 8120901719) (lf 8120901719)) (node (lf 3178761) (lf 999903580276899852) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 8855301932278463594524) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8855419045659984740416) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 138001461411888) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 855775199000576026) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286731) (lf 85765799510027) (lf 909831588668850202) (lf 286731)) (node (lf 10805813393) (lf 1080949679992782876) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 8855392028460266979400) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 16443621486) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 864791193341919286) (lf 7305676356389798494246) (lf 1155211)) (node (lf 58827026571307) (lf 9150611975841031946284) (lf 58827026571307) (lf 58827026571307)) (node (lf 118760746287240) (lf 1117009263874359380) (lf 118760746287240) (lf 118760746287240)) (node (lf 131957436039342) (lf 693629116385280008) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10134659219) (lf 1026930675532202056) (lf 13557547082) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 7822284278442500816950) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933395) (lf 1130494775330652172) (lf 5704933395) (lf 5704933395)) (node (lf 66528373178456) (lf 7305586270103599759372) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 50031738740763) (lf 1080989264223535204) (lf 909834883848290372) (lf 50031738740763)) (node (lf 32438948806682) (lf 119852807929914) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610245066907) (lf 137999447359520) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 6272613642368306118676) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 1116978478823964700) (lf 12751994912) (lf 1597579)) (node (lf 12013887651) (lf 8412526040109193527340) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 9150611991234194735176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 1103503967784779846) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980976582794) (lf 105562444922938) (lf 999903582021730342) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 900818886352912436) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982089117834) (lf 1117024657037197398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507124990128) (lf 7453250292487068925960) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10182981046450943836164) (lf 1026932874555457612) (lf 13288407110) (lf 10182981046450943836164)) (node (lf 8855301943827497320592) (lf 918834385313693750) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216432660) (lf 1130491477332590612) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105533) (lf 8781370831999322030092) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236565) (lf 6715389547731715719196) (lf 1071965570348154950) (lf 18143888236565)) (node (lf 1581121) (lf 131948912394298) (lf 1581121) (lf 1581121)) (node (lf 778331) (lf 134701181108260) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 972858890352525332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 1080958476085461003) (lf 8191246169420499304480) (lf 9463472261)) (node (lf 15369347237) (lf 8855301941074556616748) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 1080976068271849548) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196226605860028488) (lf 16845176912) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1433739) (lf 7114014731) (lf 108863060230186) (lf 1433739)) (node (lf 8707709976289488486564) (lf 8855337974269622157364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990904631520952460) (lf 9150666049822886068324) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056439) (lf 972881982244192264) (lf 2056439) (lf 2056439))) (node (node (lf 117110136348821) (lf 1035944469373550603) (lf 15972810856) (lf 117110136348821)) (node (lf 3557179428) (lf 1116992771199778870) (lf 3557179428) (lf 3557179428)) (node (lf 52232641470487) (lf 1130511268676403222) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303889133760) (lf 12751831052) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 6936696433977169445004) (lf 819740899860201500) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620096835744) (lf 954868681233039424) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 6308954192) (lf 138001461362730) (lf 6308954192) (lf 6308954192)) (node (lf 3227973) (lf 104463671623702) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 981883684142137396) (lf 12752027684) (lf 1368199)) (node (lf 15503581351) (lf 954857684774584364) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 116555346788436) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 7305577260705321746440) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 1035933476740448320) (lf 909820588586516522) (lf 5435957257)) (node (lf 11745452199) (lf 1080962874132316212) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 16845438984) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 909801896888844296) (lf 991351) (lf 991351))) (node (node (lf 14563942551) (lf 136348502523990) (lf 1071967774740168778) (lf 14563942551)) (node (lf 105015642841255) (lf 918844280247222330) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 1130514567479771162) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 7453376395475658784780) (lf 3326217) (lf 3326217))) (node (node (lf 14966595743) (lf 8412616103305648078876) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8855464081656258527296) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 1103500667773452336) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244369) (lf 93468823470106) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 900805696709787676) (lf 882790196339834906) (lf 548899)) (node (lf 864779649745649808) (lf 8855419025868775440412) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840344261) (lf 1035937872303800392) (lf 125907840344261) (lf 125907840344261)) (node (lf 65428391780423) (lf 138002266832970) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155085) (lf 954863182198259719) (lf 8781442903887011250214) (lf 1155085)) (node (lf 58827831894059) (lf 1080958476085968940) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 119853881704534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913489) (lf 6272640657369000624136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 109960223342664) (lf 1556584) (lf 10403111059)) (node (lf 12953460911) (lf 8486367065097252634678) (lf 12953460911) (lf 12953460911)) (node (lf 102157552558725185994768402) (lf 138001461116940) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315284696) (lf 6272586616372495335436) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85232590957989897477251082) (lf 126453166194790) (lf 972885278631592004) (lf 85232590957989897477251082)) (node (lf 12685058221) (lf 1026940568519524410) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 720657309608706068) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 864785695783780396) (lf 10738073632) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 7822239236948668891180) (lf 29140078338083) (lf 29140078338083)) (node (lf 47834058006599) (lf 1080973869248757832) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 1103512763877933126) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 112159514787898) (lf 891803991053746214) (lf 647185)) (node (lf 26391299309604) (lf 864790090273521716) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 107761266884616) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 1080976068271767563) (lf 122059347443786) (lf 14295408787)) (node (lf 3557187619) (lf 9150503894947532996662) (lf 3557187619) (lf 3557187619)) (node (lf 119311307415701) (lf 1130514567077117972) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 855775198061051916) (lf 1941725) (lf 1941725))) (node (node (lf 17594132414484) (lf 8855211860285916020764) (lf 8781650089261079969866) (lf 17594132414484)) (node (lf 4362469408) (lf 7822320312737077985344) (lf 4362469408) (lf 4362469408)) (node (lf 778271) (lf 16443031590) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 855771900197208086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 819754097556504628) (lf 1071944679627030560) (lf 10000375941)) (node (lf 125906229502117) (lf 900814489246040108) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 8486529206778466173004) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320979018) (lf 134704670769240) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695879) (lf 136348502523962) (lf 122057199960106) (lf 1695879)) (node (lf 8707709976289488437388) (lf 8855355988668131672116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 1117024657037197418) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056419) (lf 7305793433487435923464) (lf 2056419) (lf 2056419))) (node (node (lf 10256632915856606773254) (lf 1117009264881107028) (lf 999906882167226436) (lf 10256632915856606773254)) (node (lf 103915996995733) (lf 8486529194683838267446) (lf 103915996995733) (lf 103915996995733)) (node (lf 4353854988144777773126) (lf 1130522263792844822) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3219847) (lf 118756651761676) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 819740901202378780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570601027) (lf 1026926274868330560) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 1130512369530224682) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 87971265249306) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 1035926879670681652) (lf 11006705700) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 9150539918246993887276) (lf 11879637157) (lf 11879637157)) (node (lf 57730333810761) (lf 8486484175180238897236) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960551) (lf 7231799291609604079624) (lf 7449960551) (lf 7449960551))) (node (node (lf 9731940489) (lf 1116998268757737483) (lf 11811815472) (lf 9731940489)) (node (lf 16040452263) (lf 9150566944242804670516) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1130512367248523272) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 74773770665992) (lf 974951) (lf 974951))) (node (node (lf 14563844233) (lf 1035947767908483083) (lf 130854635290704) (lf 14563844233)) (node (lf 135802505322663) (lf 1026930672914726970) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 1130525562596212762) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 909804097522712588) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 8486421093999130017820) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 9150666030031676768320) (lf 55530505150531) (lf 55530505150531)) (node (lf 57181383442468) (lf 2056382) (lf 57181383442468) (lf 57181383442468)) (node (lf 3211625) (lf 7453250302382673575962) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 84669375315994) (lf 1204357)) (node (lf 2886000675) (lf 1035913683316555804) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 8412697192288196706376) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 138004682752110) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 100064886964278) (lf 111061815083046) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 7527091336166825705524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113813212455107) (lf 125351439925334) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129789796432) (lf 7305658325498614562824) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 13153992772) (lf 14161240211)) (node (lf 11879686289) (lf 900819986804178998) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1130514566540247052) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 693631313797922828) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 1117019159478976523) (lf 8781560015069509140550) (lf 120407060603027)) (node (lf 106115691372719) (lf 1117012562409111610) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853205) (lf 1103489671851704356) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 6494019607249497178132) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 94563771711499) (lf 882809991307231264) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 9150404810258172526636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768226848774) (lf 8043735291414593568844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 1103503968053215306) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385055) (lf 9060401210) (lf 1071947978161913894) (lf 385055)) (node (lf 97318390292645) (lf 8855301945472603127860) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336164282380) (lf 1080983764853407834) (lf 42336164282380) (lf 42336164282380)) (node (lf 811059) (lf 118756383326216) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 116557292945492) (lf 14898937936) (lf 10537312389)) (node (lf 12282405043) (lf 8486457137089800208438) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1130491477466808342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986864223) (lf 93467883945996) (lf 7986864223) (lf 7986864223))) (node (node (lf 88521223397525) (lf 810733700605444124) (lf 1071975465952673872) (lf 88521223397525)) (node (lf 141300197744817) (lf 918839882871832640) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967062686) (lf 1130512369261789222) (lf 14967062686) (lf 14967062686)) (node (lf 3309867) (lf 107762206408726) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 864790093830291508) (lf 855777398694952996) (lf 13221666949)) (node (lf 30239724199971) (lf 8855337969871575646252) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852103) (lf 1035940071595622476) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177957) (lf 1103512765488545886) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581133446) (lf 918839886428602432) (lf 909831589742592042) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 8412670159695316156468) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 1130488177992351752) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 8191237149027105013768) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 119856096297046) (lf 108864402489414) (lf 10671546515)) (node (lf 1098981675319574676) (lf 1035927976967716918) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973401685) (lf 1130493676758532122) (lf 5973401685) (lf 5973401685)) (node (lf 3285391) (lf 891817189219811340) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 1116998268757917760) (lf 6644392003) (lf 6644392003)) (node (lf 6913024035) (lf 134701583761450) (lf 6913024035) (lf 6913024035)) (node (lf 3162443) (lf 6272631660065350516762) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122437) (lf 1080962874132037643) (lf 909831589339938852) (lf 1122437)) (node (lf 96768164659336) (lf 94565114232876) (lf 96768164659336) (lf 96768164659336)) (node (lf 119310502125765) (lf 8486529211176512684116) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927759) (lf 8191029983444245594120) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456905) (lf 954873081225707592) (lf 999903582692818992) (lf 11879456905)) (node (lf 35737416605713) (lf 1080962874132480052) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 137997836746760) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 118757994446996) (lf 1080983766665396314) (lf 122058542219358) (lf 118757994446996)) (node (lf 1107989974220161190) (lf 112155958018106) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 1130494776672829472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 972854492306014220) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 954848888681562140) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 8486421118188385828936) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 16845979722) (lf 130307497435301) (lf 130307497435301)) (node (lf 3285391) (lf 12751945754) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p39017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c1e783a4a5c3186c21e52df80620aaa96ec06704c249e410c8dcb05e20aaa6c1d2b11b054b1e32a83d90afe127293bc09124ed4afe38f85c48db3384417a86d925524afc96381db075a09c46f28d1505621c8c39086b1258a2a4c33b8a96a58f384495f86d9255249ec17a92c703da0ea41d683751bca34541d7871f0016136427084ed25b7170472552c785ea1c9c39083cf074a0ea41ba81fb1bca0b8c0458d150562039c7048d4b09da0194060877b0ea61f04963400b81160ac4073800aa5a7485c71852bf8db24aa493d8dcc9a630414086928d1ac50c2e18580c08ff7026c18387c38ee6201c3e146d99a620bd404792bf1c221c9c39086d903b607ec0fb81f303da0f3c1d2836704f2352c6f28d5f0ff51e063c080c0a597200c3c852c98aa6352a6d0c7911b37200c3bf47fb99de019416f80ed1ace4b2c08687818f0248240ab46d985ea3684698808f257e01bc70887270e420ea41d680df075e0f3c1ba92b10db20ab43fd430b8f060c2c3e3c7630f8d1fee26c87230e421c7c96980b5017e366c96483070f821d4c3fd92d909ea13c435892db03c635546a9869b0caa2ebc0c78cbea5b735c46b78d6d0d361954341860f1af14b6696b8d7703ce34f296bc1e303ca3562969d2d31bc94b56004843ca5a7357c26c800b04f233fa005c2df0e3e0c1c93a87c10016019403487531a8a35443dd9217053a19546a94d5f8112022c6b14cff81ea03b467f46d98442016404787270e461b6c36c86d70d8e02b46be835f0242096c90384110c0134c617a808f257e01bc70887270e4234c41d483ad075e0dd46d083cf01be4ac46af8dcd1a9637946b382e303c6022426c806524ea03d470152c99aca078c6a34d9b9ac6078c6a24d5f9bca357c6cd4d7d811e07249374d5f855e37326a0c8050f1934c6393872305ea023c95f82cf1c22031c0ed81fb03ee07cc0f68dcd01160b8c9648d991a82357c6be8dad01e213b4947808f035a06bc05480571a614b269648de4a51f019494752d180ea4b3e0609271a4e21d9a964ce1105ea023c95f8dcd03da07dc0fd81db055e4b2407880f51b1d4b362a9815ca5930b8c04592c90f821d4c3bd92cb9a96382403284ed01814b2617192c786124b1634d8e02a5871a646f0479d8ffe1e72960c3a524cb0eb40f683ce9b431c9c39080c701f24992671cda119c611746d252bf84520aaa95ec60b08814aee1b383af255d4ae6175831d07514ade16e8067018249d43bf83af0eb60e943d9836704c14ad61d7836707494a1e94387aea567078c0ab52b183824a5a957c30724260982956c8050f5d4aae4038798a5531c9c39182d305ae024c17892a784460aaa952c71f0b754a8e27885c4a54320143e9529f900e1df23afc1950f321e743ab875f0efa1f94060800d092d4a760f682eb077a0ea294dc7270e4a023c04881d5104e0a4c40852998752037c1d784d9040e030493887a0a52f1c7c94ac091034d4a4e1d682eb079d49a636d86cf00da01bc1c19268a5231d4c3b38074a51f0434060877d0efe1d5c3ad87990f2206542d68158a51b07cc92f528b8f261ffc3da52898f1a4a1e4028766a50b201c3c4527b812649ea901c09524054a0e3b187b6a503176432b527f81e6081a93ec7b701821d8c3c152778e3e49da93dc2f1054d02f605f80bd24f3087c1305277822e06aa93ac30724e703043e09271900a1dea937c057015149b638f84e909ca49ae71c92171c8949a606980d50759499e06380c9075949961e783a8a4c71bdc3a1526184a6485292fc71f24bb02440d543a78dde1c421d2c3a701b20e9292dc6fb0e85496617c869324af036c1d452558e461c84929c3290d69494637484150b4a14ea116c22b045a1b8a915c3950b5248aa927c5030b9d0d3609182350699028605084d6a49b1bbc3a252438dd6490a925c2fb076149262b38712a48f142429552458dfa10e42ab5243867e0d7a920c1fb24720ea291fc705245948f637287490e311c6e372871aa477089401b523981ba170a91bc20f0286074a91ac15502f929ee2b38a7aa467080c1d952318df61d12917c083091948b63a5832c8e2f0474371432d8dca1c5a18dc32d0636037a915c21301420752914c3950e79489e17782a4a44b1694332841f0999488e37386010e6e14ea910c6fb06d1487e2b0921d8a1214a290dc01f006610a290cc4f523f947c61f491f0a42f025427783e9095d4856375839106b9315e62b92150c6e190c631521598ce18e46304c5798ba316c31e8c56a4271ebc908c8050f81483e27a81f90b794836038844a80030024002800109ba117c2a6843b02b2482e3ec92098ffe1e4a903c0d101ae00da112c225044e1b8a902c07109de112a901c4f1095d480635586b505da47fe27c80dea3fb07bc2de471d8e961c728fdc7030e3547e606280d3042d47de372871ca3eb036410b51f382020cba8f8c09509de129a8f7ccfb0afe340a2dfc6eb04a618222ddc5bf01b616ea8f6c5a907361cf28f5c5a90e7947a624a8582a3cf0bcc15342a384520a8a8f2c4950cb5478e37086d304e20e0a8f0c5670ada31c28efc6f50e25477628d851d006d476e38986bb069d47662ba8acea3af0cec1c450afa302458c30d90aea3ab08a41778274a3a716b48e8c5110b05473e2b38571177147362b38571163d2ef65ef85651779) (ReplayFast.packedGroup 6 0x38497187c705e21b3c36d8383074a0ebc0f68e1109ce37946e6800b1a2a4ac46b38e110db2038497187c705e2373432a8d1d09ce02346f282df0e461c843588e0301ea1a6c30c4d1d8db236e2674c03d00e91ff638f81e70b8237123e3c6db0d9e07b41c183ac81c31b643fe80e084c3370430d8e2881c3038436c82610f8e33a46e04d0f900e1dca685d273061133a636c8e110e3e485c6df860f1b8d1f1e70880e104c21c7c30887c7242e390a3e3ce110c36184471a4619843e019c38f8cbf175e33a40c7875301821f043bf830d0eb60ebc3d983a50c2f0d9c93c426183ee49dc07086d91c2209846b086111af10986708826103ee038436c86190c2d1d5e07a8dc28c2f19543ab8dc50f0636fc30b87448c33384407086190f8e1d12674c77b0f7603040c782a0934738b43c18e4a8f8f038470882610caa1d5e39187210e3e15fc33986ad197d09860fb92771abe03847088de505be1b6438f8db31ac6019c30d8dd7242e1e0c4d18dd91bba139c0f2857f01821dec3be877f0ea61d5c3ad87c10fc21ecc3e3826106ce0e941d7867306191f1e38f861b1bae485c6ec84e7002e19dc24e42c380b202a2070c1f724ee38446f282df0db21c7c16192170f061f1c3fe8db31bba358c6ec84ed011a268c03381f70f0637740f280e1018249d43bf83af0eb60e943d9836704c9268e07880ed1b0205b467440e183ee1e0c6ee857f03ca02340339277055a268c06080e101da039c6748d1126024c1a4d1c2ad011a019c3be877f0eae1d6c3cc87e10f66099413183670026005c93383ad032a125c06781ad096202640578d108ffb024c17882a70556090c14047c783ee0b0c3c192771c22379416f86d90f8e1ff432a8cdb1ac2268c6e24cdb8116019c10f92e7053a1ec440387bc9347384436c8de5058607dc3e387fd0caa1c7c36b86cf0afe18b465c47fd811607dc3c1871f242e49dc6b78dc11c82079410f84ed256e03c40768d8d02da33ea3e3c08b0f061c7c90b927705be1f1c34d869906061ff46b78dc11c82079403392e709da49f24bdcd9b0f651ff638f86551c961ff40338cdb12f51ff62738e4b01161ff43ad87b325ce371a3fec77f018207946b847c78f0649dc16f87c709ce195434187fd0eb61ecc4d18dc519ff019c97349a38e461c84356871f134632fc9738cdb8afe35823e3c08b0f061c7c90b927705be35bc6e08e4100ce4b9c27681e50f661d6c3bf80c101ea38ea3c1c4f5257d0b0e0fb92771c22379436c87230e421b5c367863505861e0c66d86ad0f8d336e16f871f0d364c1418182931972022c9768dc31c5a35c497384eb25ea1eca3e3d2e519a11e0e16186d925da1b3c36b863503ee49dc7088de505be1c8c39087831ac24b9c3d787530f821ac46b880f50d361f1a3c1c7270e460b0c1458cdb059e08d4127878301164be436c92ed0d9e1b5c31a8e111bca1c843588d0b1a1e4b1404781f724ee0b7c38f930319a232ec5d59301014e19ec67f84ab01ba4baa687c08b0e3e38ec97b8dc101ea1a6c10f92b71976063c5d54d0b8e3e19546188ba919723344662818d0d3217ec50f83fb014e317a66dc6d90d9e1b5c31a8e110e461c84685478385861b6497686cf0dae18d40fb92771c22379416f87230e424aa43c18d1d19b60ac4685c6b125f9336e0458d0f1a16343497380f103ba49f23c1cde519b61e0a68ec4e109d638b266dc0ed01ce05b466d4783a5520b0c36c86cf0dae18d40fb92771bca384439187210d621e0c97e82b11a3a342c691869b08c64c0c9808cda85871b649768e111bca0b7c96182c31b66375c67484eb01da4bc46888ddb25fd4c360ee81b1018202743bd88050ee14bc696186d9058633a49788dd6a617016c05652f1a5e2376e2318dda8587024c17882a705864aa2961c1f70e4e1c8496182f1075205b41e752c38db21b3c36b863503ee49dc7088de50e461c846b1930125861ab4981530981ce0ad41845307811e013c05453058ce22ea2981c71f19762eac0c68a20a6031c9c392816d25f705a40e952f98db24bb47088de505be115497c92a924f64bec6888db31bae039c27592ff010633a297fc03b25aa01e41318767002e1d4c3e9843ca5f707dc93b92f908aa1b6470892fb1bc94bf6548867115254bee3c180f501ce348a97cc4550db207dc93b8de51c22020c9788cff0f054bde27384eb1c514bd63ad818f25e54b563d787b70ea61d8c3b387db25a94bc636c82c325da1b3c36b863503ee49dc70892f11bc94bce3bf80c0a5e31c8c39086b125e10b0e04782f1054e0b0c13f52f199fe0b7c38f8d5f1ac6375c6ed8ce909d61a6c65d8bab031e03043bd877f0ea61d6c3b387d725ab4b5403c52ef90061f5a975c1f724ee0ea41d683af06ce0c343e087530ef61ebc060826525d54a8e3db87f50fb51e0e04592ed0d9e1b5c31a82df0e461c8435892a30f064b9c3d787b30ea61d6c3e0877f0f8e1a6c7168d711c9613ac0f280c08f8f33445d5829306111e0e04582df1b8635846e284e10d3607946688bab01820a4c3c187c706114bb603380691b7d4a8e04582df0e3e4a8c270869b19a232ec5d5829306121f043a9877b0f5e030497392eb831e3582951c71f1b8638b497384eb0f6e1d8c3ed843d07b24a8c71d52e984320aaa973c21f04c54b961498baaa5c71c9c39086db0d9e)) (q (ReplayFast.packedGroup 6 0x18c38f92d11aba03ac57f9321055600d410c84af24fa02346b753219abe358c10f927ca5a34d0c06d80d90f761a4c30592cf03d6076c031871f01124b4499e932924fa13942749320a67b03640668219043e4cf2968c0892686036c06c87bb0d26182c0ed80cd00c61c7c36b86cf01d618c42199217268a0864003821f0556355c27292d0a68b49f426f8e3b89ca38ea9a1c0db01b21eec34792cf03ee03349a282dd05c2373c9a18de6a68b4b3c0fb8dbaa6870c8415347bba59e07dc3dd92e19c3e0b946dd47bba59e07dc70f92cf03ee4cfc3dd8e1aa5a74b4c72047bba6864b3c0fb92e1268a36ec9a381f70f754d1e27681db00c602240fb927d0c36182c06d80d901a6033470a8dcf055600d42295345a59e07dc9938d68a5c34b3c0fb93271ad24d0c06680db0e3e4b3c0fb81eb09da076c031808901821df440387e1268a12bc1e892170efe200c3eb93471afe363c6c5846325c14d1e96781f726594d1604484ed0e3e385c2bf8655173612741c393418e7e4d029a1d2cf03d64caa93ed27d04c54b3e9678d4aa6830f741ef86c2a67f4b3c0fc81fb1a994b3e6fb80d902aa4b3c3e38d86a67b0aac6c0533b83de07ec6c4533988aa01e2967d2cf2671370e6e285cb1b854b3e0fd8e090b96380a03ed2cf00f94ce699381ff26711eee06c80cd0432087c3dd533982aa4a940fe533781d64cd6031807ca667182c349533180c64b42997c2db1bcd4c9e99381e903e63624996c5cb1c314a460319290a65703ac994c0ef1b1d4c9e0fa8e08a64b036c06c84e309ce38c473093238c4e1a4a6d3c6930c4e38b26d2c7210e461ad2671c0db019a018c039871f1b4e485c2578da507a20f8c2a98ce308754af606d80d901a6033438f8e17242e12bc70a803507a2154c95e8274a5d34ba46ee526d89da49b24bdc97b04c94c866c692171b154a46948877a8f1b139426f84e90f194c7e17586c6a53f0064060929f0ea91efe3fa87bea54f07dc1bf4d999b32372c04992a6a63b0bb4347531b85da1a4a15fc223057d1f3e40187ce8fbb1f243ee5319811e0b0415353178efa030298ac2ed0d550bbe04982ee857f024c15f82a88eb71d6c1034ba98dae1b3c5d4531380c6038c04d807726231d5c3ba530f821a055a2c2c5110b5a1612981c1f326030bac1d452ffa4ee1b6c367817b1c860e023d2c06301d6077c103815725961e9297ec7f10f921de2161c08f01f60b1c16152f9a53a3592177c22905de0aaa97bc0c124e349c403b52eb9ad249dc6a652e39a96484693b8d66952f0cd41a841a7834e37da548c4af1c2d1eee1558dce860f1eec9088306834f4bac0d386db0d9e37dc57d8d6724ee1e240f983a907060c741948271152e1a2c9718a90a5eb09c41bf4ba98c5a18c427b868e834f1b6c36781a725ea37dc57d8d6724ee1e240f983a907060ca41388baf17521a2c97152f5a5d637da978c6950d154bae6b3926f1bc9347637c8cf18b621d123c6cd1d1c2d0cf6048833c8f132bec363c1f307590cf615482a70062036492f428d84320aa20d3c38b071a0cf419d8335051a1e2436382ad1ad233c49788d1724ee353407b9307038236240ef92eb1a6a01940ab878d0f2620143ff87870f6a069c93c80491b7609e46ce52f185660ac46ce827d1bcd1e263638d6925e236240f492b11a2e038c3c452f181d61e2293bc1f124ed1e269768063055a01d43b38769100a201c3d7878924f236ec0d38d1705660ac46ce82771bcd069e048871f25d634d409681ad034e06a4063801f01514bae048871f25d54bb6048871f007600f468b8d3525d704440e281a88d8f1b1c6b34aff89d2139426f8d1d1add1b1e57d81f324de1b1c1d44afb85f20bac00546c783e649dc72187270d8e1b6c3678de506520c5c1d6835f070609c457f868b15f64b8e3398e10a4df07cc93b86db0d9e0bec00582f9075a0ea49378382a59b0cec1c54d7d81f235f2962c789100e1da2961c335071547be6b186551add337e8f78cdea5831ad4347525985f61c9c390800b05f24b0492c82fb00160be439386db0d9e1c841c181f707520f3c0b68286a56f18c434952a985b60b746d9528d85f60a1a939c4f90b81496617d800b05f21c9c3909259079e07b41d6926f84e249543454d3180ca37746eb8d3103ce4b3292cc3a504e24962933c0f7260d390e088928c9c6b031c066926e86171a2c349869509b20c2a714cd8d03be354a69ec335069d186630c8d3d03ba34fa6edc1db1b0207740ef8d6324ee35126e3c8050f75355e38f8dd9242e375a6a1c09305e20a9c15582ad04324ada674c0c10ffb25ec93c476390061eca3adc7a50eaf200c3b5475380ce33a2070c065018236840ae400b8db238446f280e100161d6c6e0871f242e36fc2758d4300ca1d5c16f86db0d9e0e0c97183a503da1f1c1d780dd05e21ff46d9808b01821dec6e187530d361f04186475b81c238446f282df0db21c7c03392e30f8e033c06e82f11b8e485c257803307a20f8c946875b1aa2353c6a284eb0c364b9c3db87630fb610f422e845919ba05e46ab475b9abe1c7c90b806705be37346fe8d67043e13ac30d81e304c61ecc3ad877f1c0603d40604dc7801637fa6cdc0db0759347638f92171c5918660ef81e31ab9002e0708d4b0db2038497187c701ba07b400581e70e3e1704704400b8db2) (q (ReplayFast.packedGroup 6 0x49ae38f9213812a12ba5d7d2130ce62eba909d3051755394e16f82e51b69393e03782e901bd36c636b86cf1b61390617b93229c6b018c14d4e2d80c61e4a70fc2f7258136c617692b69a774a9469d4da583124afa6c6c7210e460bcc9604d7b8e3e06249394d5f85ce4c626adc7010d85355e3388673260a063450f4d5180c649e2186c30d242649e26a6c4db00c60f646a64d4f80c63536231843c973349e43d792d50f83201430587c117321a2a69dc5af1c1134de156930a9a3f03b40718d1299d31fac2824ce3a4d20c6a5cdc00500ed2e6634a830c8f77392c04484db0f7637741708ce88f77392c26d808901260a9c6a1831d1be5112e04982f3055600d438f84f3095d0a6e305927c8317030401f927083130624077818b03da38620c5d32b03131eec99380db01b21c7c0c4818b1ada485c99192e88317062499387bb05de357c0ed80db01b2018c0c5844b03d607b40f7829b173603043be88070f321f8470a93230e3e385490b8dcf1c3e35340868199070e386c70b934124151e4e004807688974a943dd82ef08961e4c70882e31b99112e3c987bb03122e6c7088ce317321c7c90b93270f760bbc6af81db00c603043be88070fc21dec40287670316112c9058dfe8897036c069806307a2002499c844a99c706246fe4b998f761ef61778dcc8f1b1e14060418b8312062c0f681ef0f190a6e0c882e31c2a4c8c70f419185de373a0c5d2a503124c9c3dd82ef1abe076c03181911736338c0fe8d3b1c220b8c060877b0efe201440187a10f22062c14d8d591ca6364a14dc18b0f760bbc0c48191264e338c69d8e1105c62e6c6af81db0e3e15fc14d9217251e354a14dc189264e1eec1778d5f03b64a3c6a8418ba64e1eec1778d5f03122e6c0ed8063032234ec70882e301821df440387bd0e3e06b40c6818b173238c20c5c18d035a4c9c3dd82ef1abe36940c48b9b03b6018c0c88ce31a76384417180c10efe200c3c887d70efa201c3de871f0afe062c90b8d8d1aa606bc0d88d371a3e0b0c71a82ad0535062e0c581db1aa216e49964d3b8f76062406d80d9264637f2671c18903ee1e325cdc0db01b21c7c5cd926d1c624c9495e4b9ba64638c426f8e2c9733364c90b81af0362390469d8d290caa38d4156829e95231c7c935479383121eec06d80d9264638c46c585cb1c591e3638f8e151c36485c2bf8e168323355c2bf8ddc83134c9c3dd82ef1abe076c0318d5b1c9e06246bd8d6326760b8c06041898e3e06440c4878d1736356c21986d70d9e384433b862b17311e3695292c71c9e356c99387bb05de357c0ed80631c221e3406082e30f2604346a2478d8f1a06446a7478d83224b1c7278d5b03162a440fd879319c506469638d5b0f760bbc38f81ff03da4ca46e78e1f0f1a35342a98e170caa15fc64b418983124b1c7278d5b264e1eec1778d5f03b6018c0c892b501824b3c38f8db11c214ad696393270f760bbc6af81db0efa201c3cc8195021a352a0c8c189258e393c6ad93270f760bbc6af81db00c6064495a80c10f264b3e0fd8dd39b9e0b8c70f47938f760bbc0ed80db019a018c38f8e1105c635146ee85530afe4cb46ec8793095e1ffc1e883e30fb210ec22e8dd2a56b1c7c2dd8d4f8efe200c3c8877b100a1e84963932703b6018c0fe8d871a9e394e10392b5261d353e96380db019a1c7c6ac857f1aa612bc72983e31a9d4b1e7278d5b264e1eec1778d5f03b6018c0aa81f7259e373c70f82e301821df440387e10f1a4b1c70b478da64e1eec1778d5f1c9e076c0318d5b1c3e373c17180c101b6033438f84af1ca60f8c70941899ab64c9c3dd82ef1abe018c38f818d03124cf40ff81eb03da4ca46a68dcf1c3e154c1718c970caa1e3299eca9103f6356c5488e1103ee1eec177871f19c636c61718d451bba154c33e8c9699c72a440fb87bb1c9e4c9c1778d5f03b6018c060877f10061e446a5932d0aa63822548c1ad1c9e356c6d293270f760bbc6af81db00c6373c70f8d8905c606bc0d880c11a6a345c3be82c31c6a201c6ce82ad0eaa1ef4548429ba64e1eec1778d5f05360a7c10e8db11b5a1954671533b9ab64c9c06d80cd0e3e4ba42578e5307c635aa996c06302b100e6031803900f14c862a98d52a5d31eec177932723df069c8f78d7aa417195424e4e538ef620143b380630082117403b4e4f9ab613ac26e8e529ab7356c27484dd254a392a6add3271ace036c06c86930c16076c9058e1d1c9e07dc0fd84631ab64ba472e520b81b60364349860b03b6018c234932126524cb46c481eb1a9a0434905532d83da361a994d33b1c3607b46c953218e3e16ec704846901b60364349860b03b64cb40fb8d4b25d30434031920b8aa60564905843ea57b485c720473f8e7e0e1c361478d83b61e34060877f10061f5c38f8e17257a485c1b38e150aa60382548c7bb05de373c9938d5f01b60334031871f007e087400c829d07a219545484da58f76036c06c8da50d1e4b4636c8df6a59f386c0fc8d4c9b871dec0604affa65e373a3ddd2cf03d61eec6bf933f1b851eee9a180db01b21eec349860b259e07ac99f932700c62bfc6bb8d93011203ac96880db01b21a4c38f86d70d9e18c4725921709b63902968c1db01821dfc40187b301b2033493e92e725d12bfe9a180db01b21eec349860b259e07ac99381db019a) (ReplayFast.packedGroup 6 0x195465f41999a7600e40c582ef02ba1b6439087230d62379c6e9819188c60224031871f01821dec3be877f100a201c40187670f321f5c6e78191070e384434d8cbf0ca619dc6a7843f0df20f6c36141919a760224031819882bb062c06e818909f205746c3928f25ad057627984f903160bbc06e8463007234ec0c480630e3e06441d483ad075e0d9c1ba830f02ba0b6c39f8c97052e2e3a0aec4630072022403180c10efe200c3eb879102ba1cfc704830b26411cfe6f985531a8d0c3e2198ddd1bb235141ec8d310aa61e543ee843a832313cc06e80390112018c390872303224cbc3de41918322062e2318433007234ec36b86cf0e421c8c0c586b10c6a0984708849d0d360c3c6f3449d8e3e32fc33b8cba861f018c6da873f0c364b52130ce531c21062e06e84630072062403184f9031602fc0f28d871b8a37cc1d483ad075e0d9c1308b991bb9098606e80d105560a9c10c82ad255d062e27c80dd007202240c4806303160eb41b382611b8a37cc16e80c10ffa1f02130c03904c20a2c18792a905c236d2187c261031203740c583ad06ce0ea41d784f30072022403180c10efe200c3d98de5061635446e0430b8112018c060877f10061f5c3be88070fc234ec1ec8d4d093a182c18582931c59098606e818903160ea41d784f301a2118c01c808900c6098415582a70432088c15687c11a2a0b746e08d97007e01e43b3876b100a200c3e987c51a9a0c3c30592f09a2b037401c808900c637ac6cc83d9007e01e43b388050fa61d4421d80190aa6151c0848d471be205ac69947c181ba0344231818907520ebc13082a7055a018c060877f10061ecc93a873f831203741d6836701a24b746da426180c6372c6d982dd01821cfc3e0877a8317037406884630072022403182611b9e0aac1118dbb1bce367416e818a8f7b03044d1860b0d6a1a2a130c4f301960374068846300720224031932f01821dec4d188050c161fac34586950a0a12c470b8de7096a12cc6858d171a6e384a01cc18904c20ba401c84d91a2a36946d3926d0f79369668a84d909d21ef638f92da8073380c13082e903121c7c01c87bd256a4a746a5c5c51b0d1ef601c87bd1b4a38223decdcd0f7a09840c482e9075a0dd41b383a900720bbc69d871f1a963844716868f19c60c8c4be8293108537fe7208e149b9b00e40c4871f1b9a37f62e08e1a9b9b00e413082e900de34ec0c487250e3e1c8c2e58d890202037c04780951a2e134c70b84b5125100e613082e905de06246fb929d075a4ad41b383750072354c7088d4b8112018c6e682e301821dfc4018791261e352a6a9c4f71bf900e66fb826103120ba41d68375253a4ad4177871f007238446ff85bb1c11057621d801507b205746a94dff88c634ec04480631c3a0b8c060877f10061f5c964871f1bfd00e627c8e091bee09840c482e9253a4ad41778d3b0112018c38f8e1d0072030471682971c7716c464b4e2d8e3e4b0201cc4f31bee09840c482e9075a0dd494e92b500c61dfc40187910072354c0868d098aa6056201cc77f10061f5c3be88070fc21dec402876708c637dc130818905d20eb41ba83a90196034469d808900c60f646a6843b092e182c2a984b1096a1a2c01c8d09064602b270ec5cb1b0137fe64b8677087d361e0f28e1a8f7b1ef413049a38efe200c3eb8d4d1c2d09860c4826109b234544d18db10f0638724d1ce1124da13ac4d14d1589b2137495f8b9a84c3380c68a826103124afc6c34de186521a3a68ace031a2a09840c48d870f0637f26c3cd870b9638226c3d29d1b0d3456130929d1a2a07746c34d159a2a38446dc818904c20bac1d683670112018c172861b12f5345668a8e0292f725ec0604d1584c24a7427c8d9509ee34546fe4d9583ca07746c94d159b7213e468a8e089abf0b8493c4d1584c213cc06882eb03120ea40448d9505c2357c6ff83d91a2a35326afc60b0c2a1a2c19182a71bc1345669d80890faa201c3f08497096a37346af8d149b2b062417583ad06ce018c060877f10061f5c3d98d951a9e005c1334d95a53a18542e58d9484c3098470c4e1d89b21c7c6d892171c76392a255c7d507bf201c3f043dd81260b9c06f429b812a12aa130d2a51a760224031871f04c20f745cd8e1b1b7638540f28071242e385c1ef92e11c2203043bd877d100a201c3b387e11c8a0f4400b8e2d08aa0a6a1efc18905da1a3c34983df0c1638746e7847b05c21cfa5cdc71f09be136c969429b853611320cccb9b03314b062d88b8e8e7f018c060877b100a1d9c03c800724f90f7e04982a7064a037a1eec2611a760224031871f01a2037426c8e1b1c2a079490b84f71c2e4b8470880c10ef61df440288070ee21e643f08e45001200541ee83df03324b0439f8dcea583357c1538d17055a12d404f4e45a416125c6e784b51abe345a130c08900c610cc26e8463258236c49708e1b03ca03043bf88030fae16c4219843b087e0f441ec926b04c23912960c46309ba02240318e1b1b7607949608e1125c2186c060877f10061f5c2d8843ea583137469d808900c613cc70b83d92582353430a8e1ca5831f543eb880710061f843bf8497018212d41708d171abe373a3c9c0630f2536860608da102b14af63908723256f0be496047938f2610ea95ac18703ba18646c4928f86ea0eb2938c0fb1c9d)))) (q (q (ReplayFast.packedGroup 6 0x12bc06e84f107520eb43e383af06ce057203cc079001702f4187828d04c2002a01cc18b0072069c6ed86551c510986146818924ee1c7c17c83a9075a1f1c1d7836724e6057638f8091031206ac0829297035a49dc0c5815d0f4a079c6c9415d9a7e07846ac40bd861e062c05a80bf051a00e40c480631ac2359405e809324f60bc415582ad07520eb410c92ba817b00e46b7818b016a02fc14681890efa358c17c83a9075a0ebc1b3815d017a1a543db868f0d161fd427b860b0fb635c46a68d6c832f13e46d8418b851a065c0c58261051e0c2e22586d8851f0a340cb818b04c2062417a83ad06ea0d9c1d483af05de025438f929d0f2a4a5c0d587530ca606b408284f30ed60b8c7084261832e02540c4871f061e0a3c0d58033095e037426c84f304c21cfa147c19700f30c3c14680391ac2359416e80790015065e0c5828d0c2e062417a83a905de1c9c390830b0ef64a5c72181ad0efe1b641e792b124de02e41468039034e34cc6e58d13032e37b401e828f08c64c4a3bfc77b03120a341d68073253a4bfa3bdc28d03120ea401c81a70efa358c16d8297051e359494e877b0d1e338c19188348ef735c46ae84f90b9635da185c28d0c2e062417a83a900de018c393871f0e421e540489297035604143a983cf0426037c26c877b0182022c046830a8ef70a340c482f5075a0d9c031877f10061e440ab803925c51d4e38f8091031206ac0829297035a0a3472182f5075a0dd41b383a9075e0bbc0378063253a194c3b580cb09b2022c94c80c11a5e00f49484617851a1b6c36786170ea649dc3cc877387064c7a3a9c0ed01d60a3401c92f91ab9185e14681890db61b3c30b82d9075a1e5493b83828c2f0c3c146800b0c2e1364146830f2579185e146861715f61cfe38f8091031206ac0828031252e06b493b828d00c60ea41d687c705560ebc1b3876b011603043bd877f100a200c3d08791040e055c69f4617861e00e46b28d6f1ac2185c26d8d708c2f00e46b7808d051a062403180c11a861dfc3be8d6310060be43d9861707590c3e146803903121b6c36782eb075a48441c1428d80720624031871f061e35a46f392eb012249dc0d58799006200cc08287531c2e485c25784ad1c2a037426c84f309e212c414682ab1ba6384470d808b03ce1cfc060475380724bac6b4830f0f324bb40d3808d0ea636ec1778dcf15fe195470887732662079c70d87af89f206623b9c4d909c637fa3a9c08d00724bac6b4871f012206240d581111a6a4a5c0d6830f0f324bb43a98769100e1dcc3d781df1b1238649588d17096a02723d7c30f1bce00e46b4871f012206240d581111a6a1e643a98767100a1dec16e808d00c6030426c84e51bf91cfe031877b0efe201440187eb0f221cfc6aa8d091c951cfe231869b0a09112e279819880f31c7c90b80390312018c279844b24d600cc1f1925f1ad635946b68d611ac6010422e80ed00f21d9c40287af0e7e4b9a3ccc18901d603b46c18d1e8f2b00e46b3430f8072069c0c480630e3e0c3c6b492eb1c2202440d592ed00661e5404582e30caa385c90b84af1c2a1364278818b1c32386c23181e725ed1e5614682e71b9d194e39387250e3e194a3bec03923dd1dae6a287a51b010f6e2d88c94861f00e40c487270e4a1c7c176818b1ad2386404892970356009408883db00724bac6b492ed00c6136427984f909ee385c70d8e1507b20c3a39fc6151af1194e04892970356009408883db81be03ec08081d8861f118c2a9807708760c369508766851b00e40c4871f1ad2373c048828c861700e40c4871f1ade3764146d2df035500e601c818b81de380a0aec063061900e601c8e0280fb018c03a40398072137427084db173635ec54840398072057400580390e421c8c0ae86b100fa34ec0c5865307b6062438f8d4b02ba4b840c580390e421c8c358807d1a7602240318e111b760c2c34d830f0126182c685927d055a0a321edc18b00721c84391815d0d6201f469d83db0ca70bbc185c71f1c2238546e7869b242e0c2a1edc18b00721c84391815d0d6201f469d83db09ea361c38f8d3b00fa057401c87210e461ac40c583db242e4b8406e80d10112018c7088e170d3632fc6858655055a0a9c6e743db8dae1b3c71c8635061d057603e803902ba0f6c6a9819887b700e40cb92bd03120be41d683670112018c27c84f71b7e38c416e81e51a8603043fe8dd6832f37a427b92bc82bb01f401c819702ba06620cbc07d03121c7c0ae8d4b00fa062c0ae80391a760224031871f1c2a36ec90b8d8d05ba385c6e780c1043e1df471a88070d261a243cc87e1019e032434a8d0b055a0ac41578d171b3a016405680a9096206b424d8293032d057627b8e1480fb00e469d871f0dae1b3c3908723086601f4358815d0db2384431a830f093a36d430d81918ce232e20aec15d03121c7c6a5807d07b60bbc6e98d3b00721c8439186b10322379a1edc0390e421c8c03e86b1086634ec36b86cf0c6a38446f3830f8d36127203ec15d00721c8439192b7007205740cc81890e3e352c03e41998e421c8c70f407d88c600e4044806303324cbc03e41998316066416e8dba8333057404480630182373c22582f32666268a0c5c0391bcd057601c8d3b0e3e1c84391818b05de057436c86b11bce06646c38e111b9e13c434d830b9c2e) (q (ReplayFast.packedGroup 6 0x1cf268fc1d30b5202b268bc2eb065d34561f683eb0dc5344e1cc835c9a1b4a1c0d54d098fd210a2681c5a903a533ee368871899ef0cfc1ae4cef89be1eaa675c06d03ee037a674c03b08de12e403b8ce5a6220272671c2e325e5337e2d2873c99bb07ec5d44cdb87a610ea65cc10f02c9325e0308428977b1fa42164baf807606c403a4ba985f247fa5cdc4f508a12e663c58774971f0f8457fc4f524192a4625c809c8ebb0564904875c944b0cd41c44a158192031c1d449f787c248324d1c3e1085125ee01a842a900f1eac67448058a4e04ba401c2f90d2120061f081968fff089412d47fda50e1e0a3fdc75700ed0b461e9843c859b0b4439c82cc8ff30be41d447f581361fc63f887748fe71d5c99a47f18eae01f23f5c3e108591fa61f383e50dc50b2e02c82cb099602b23f0c07d25121dfa3efc333069d1f463a491f6870b039c02282b50fa10df61be86d507091f5e13287d3a54610f23afc08d0ebd0c1e16d83068fa3021c3fd47cd80ce49f23e4c06712f51f1e072930c8f8301a496a47bd811a482a3ddc08726251ede8e78bbc8c2f077c30b47b383be4cb23d7c2e119b5002e0058cde80f7018c03d407780c601da04fc087013d0a76045829c832b02240ca443d80d210f204dc087013512660468498887701a421d444180d2110221fc069087d099e033826684cb019c132415980ca05620adc06502b5055e0328156892f023424b449b811a126a04ec08701391eb628084ba8543022c150429f81160a7a3acc8030eb11e2e401878a8f5720146e14751900a1d423d3c8050fbd145e3e485168f4b1f2440047a18f921fe23ccc7c90fe11e5e3e487d08f2b1fd43d647918ffe1e9a3aac8070ea91e1640387cc8ecb201c3d545178fe6145a00cc76500311d863b080188ebb1d7400c47598eb200623aac75500311d463a8801880eb03ac03180748f07019c6af477f821a0194959477d8b4e48da0c9c1dd03251dee04992268ee71b948fd471d8dca1c72253c095094d02c604780b0815b023c05646038dce180a1b0c6eb06c10d8e37583628953025425444ad812a12b213ac06f04e90aae04982aa854b024c15242a781260a9a151c09305450aa604982a88a7b1ba429e45978e3e165a2ccc71f0b31166e38f859a8b2b1c7c2ca444d80e211320b2c06d02c902ae04780aa8153023c05440af811e02ba300c6e70c01182637386088c0b1b9c30246078dce181a2a1c6e90a8514fe374853e8a771ba429d45418dd215021afc6eb06bd0d96375836486bb1bac1ae47198dca1c620d2c0910349068e04881a2835302440d4459d8e3e1672227c071089d114603884508073124401c475387d2481239fc06f23a91b660058d028c6b002c67d449d801633da229c00b19d50f360058ce4878b002c66e4307860e0a720e8c6650e7901d63ad80748327022408481af0325073e0e8873b039d0c2e1cb828d8cd20b3a130c261036206bc78242619e5606cc7ca41a78cd213320cbc07108a5062e0f785c281831cb439d83c680f30f3439783c4807337dc36d86cf007249dc3b940399bee0bac01c83ad01b60e9438f86d70d9e030403c83290d1e32fc316828d1c2101e606081a71bee0bac01c80788183359c6fb803905d60eb406d83a50dae1b3c06083290d1e1d4a060cdf705d601e61d681fb00f100e66fb82eb0db61b3c1c181f7075200e418e927a80730c3c6fb82eb0d9e1b6c1c181f707524a7439387250dae062c0ea80c1034e00e43c181970c6a3844194871f06162ebc0c68d57144900e60d382eb03ee0ea4175871f0dae1b3c194827d007218b470882610afe0c2e24e828d8ce632e2130cdc51bba34a46d68e5d05c20acc3088cda831737dc36786db07064a740c58df703ee4ae2060cdf70d9e1b6c1c181f7253a1c9c392871f0dae1c8c0ea80c10f06065c31a8e1123de19546d98d811a22375c0d8861b142a125426989f6818337dc94e828d1bee4a7417586cf0db60e0c0fb83a9018203441308d810caa378470842618e4e1c940ea871f04c215fc40f88c703623444149831d108509860688ddd04c21b6469440c19bee4a746ca830f01fe1b3c36d838303ee49a4175808d01be136439f8d7f1b263604686806705c215fc32a8e1109ee0c2c6c78d8b018212d41ec8785092e1dae3e487e88e7f37dc17586cf0db60e0c0fb83a906ce1b5c39f832900721d4e3168e110ce2127239fc2eb253a36541d4857f1b8a34a403380e50f751b6634781b106464a6c40446538ee2186640287968c2f041c0ab426184c237722c0c033085d12be19a86c2889700d4217430f801633ba185c30b1b1e03a4686430b81e60394691428f8126479a146cd771aba172c6b842638b021b0a130c6551cc106ae0338262831703dc393872525f64c1a0c4c51123d1057618b80de817b0c6406f40798afe382201ccba90d15002e0c4828d0316002c17a83a9075a0ebc1b38375007201e494e861902ba13c432940798072002c185828c80730a3403c926f00160a3401c86d9031201e404882f500de4a5c1d487210e4e0eb41e7821301be13e41ba818b1a8e079c6f9403980f20a34005818905ea0eb41ba836707520ebc177929d0ca600e40ae84f91c2101e6146800b03120bd41d6837505de062c30c92d90efa4a743d7400b851a062438f800b012a01e493b81ab0066) (ReplayFast.packedGroup 6 0xcec936529787fe17d2943c3ff0a5117fe047809125c64a1c2ff839525d917fe96492db25c64a5494b928725f617fc41092d3101605248ef855d0ae2060404188168bff4adc40f88270bfe169440c881d258312548e945ff8dd24b044058391129e052439e86e106ca17fc2a052c18dea2a5c38981230aba15c46e68816a50f4a5c94392c0a5ff16a426952c1a5824a5a97dc0d1019e0334049874d075a1a3c4148e35104d4b06948881aa50f0cec0478091072a08440ea81cf0b46048c0a08351250d4a5e0478091101a0e5497c9297113608440ea81cf0b46048c96052f9872a023c04892ed8b4e08440ea52e3a5c64bb444d92b711424bde0c68585113d4bb697192ed23be4bc62b38942a5db0cec95b838b031a477c975c56712bd4ba604c82fb05714b8e2b691df25c54b9e3368742a5c715b438986f3113d4b861d683c6a5bf3e447c281b11e014b6e41986f525b61c4a96ec08310714b6e2b38840a5b3093c16652d78726023c04983231fa94b561998350a5a708ec69e52cf85660abc7a4506b9e620ac48354f8f812a023c2694f838bb217da77fc0931f063bfc0d881b31f1d3bfe7c1808f01263bfc0d78f24a593033c06683ad1bed4b1e2b68d8ca50f219c943886ea58b125432b52c18a56142c45052b7812a02442cf92b6a57f0a4c95ec49521bd4aee0918350a573176414984950cb94ade28c859a9f270e5c7c952b58ce246027eac66305a53c7e04c8f1e9f07023c04980911e2e3f540da8f82a56700ec6a6c4e31a994aa619d92a89f27092c16a4f87811e0244781cf871e063e4c0d98f289f0f3e1c7ec52b1811e02447eb8f19036a3e12957c27d079d4aa60c6838aa54b19c480952a38ada14aa94dc56d128d4a6610883c8a52f15b444d5295805603340b252918ada477a947c08f012205ac0b781cea513034406780cd012a0244396874d11aa170c3478599118e23442d786712299267e1c9899ea50f15b493ec50b0a553e1e7c381b51e353c0e0d781b11e0549e62d788c6a4ef016c056526f8cee498a936c293071108be11782310dc549a60868da0a46f086c11f522d828a0d92915c0fb058202b2913c101242307b406f520b83de037a902c4f708a147fe323864318653e8e31e86410c7230b2495c5d90bf123ee7d188fb07fa24aa7d1c3ff07f2242a7d0c30107613e7e7d08fa30caa3e7a6a1cd43087547ee01d8e59896a0272150c62704e9063e074869b008a3962006c4e70caa0b8c07484b5013a1dc46e387a70932126c00680171abe063c1504805809620128f7c09305e2037a8f3c5a303ad4756239852700ee4b140974f95823a4972795c7550ed136860328da09e0b018401b4e618e0e1b8a72ec4eb0c1e10f272cc4b5056a027c729c7c3061107c60f8811702c938562778e149c8b0cfc1cc835e9c8702642604e418d6e1d02164c2c91c7303ec0564e35852619c48744e318b52029c0ec4e1f8966173a70bc5090abe14aa6ddc5d70d85361e2eb85f6933f0c741e7497782820d7a4b3c24b06b9253e0a4835e92271d2c39e48ed8e0a48f2465c111034521d633887429047208c6c3899f0aba15dc2bc894f1226259c2d88509243e387c2e748238112021c46588230376048c04688750b0e253c6f2897690eb232c4118089010e06e40dd88ed024604ac70b88750daa36ea709c3f50a51232e04680891196384a716c53b1c531b743004e1f8aba361c4cf86f90aae115c2bc89129c3b022404685869c370fd429749998a3249424cac6ed0e85261628c853a91972614044808b0732232a4c2c5a30e3e361c4cf86e5132a26643a489850e79386627c86909c2f361c4cf81b9245a23b270ac3e90899384e2c389769c131d2439e4dff810e022c6fec23b057537ce35f85f89be3197c35a4431811a021c25f4427884e008c2184ded9cb21cf26f5c05b098637a61f184289bcf1b7c3034de58b3e146429e4ddd8a3215026edc0a709ad376612983609baf1d3419486ac9ba715b43894dcf84a60a226e6c4190a85372e3778d7e9b8b16ac3a04dc386660daa6e0c6dd0c06180403083e5085136fe19f83609b770e441af4db5883e181a4cac08d011626526d9c5630a5526564ca8db18ce2196a6c3cd871b2d36b620c92229b4f0cc41a84da58bca00da6cec7390e5e1aaa2c3c5af0b0d3666041848e9b2f1bbc3894d958e9a0ca41e74d9385e20ea26c7c74d0e79363629586b90e25362e0a685409b1317942f180369b0f159c4b34d838a3216526c0c6f30e2535fe2ae87129af7053c1b14d79828614f26bbc301057135c609581ba9adf19b432d48cb919621d46b6c335071d35ae04680871ac935a6046808b1ac5359e37687129acb140425e41b98112021c10181b8930b0234045865f130a26546b1c5d90cb9162628585888d8f0bc43634d6180ce1f6c977928325e6003c0d54d5f811a139c3d54d5d811e03e406f4d598b5248ac1ca80df011e07526abc7390e7613326aac5a10b35354e1f0847f2419354602d80aa9a9f343c3ea4d4d87b211a46a24d4b808203b423a80769a8f010422e8d45887a350e18680769a7f3de430d8f6e9a6f013c0554d3583e2045c0d14d338cd21352698c0cb01921a3a697c11d034534a638e8216844b1b8c11280370bc6096a311c1a3252a047c2ca461d8066044c08a81970c3a188c3714d238b4e))) (q (ReplayFast.packedGroup 6 0x35a443853fd811a022c6d88878a7f71b7c3184d458dc20e0a3e0ccb90309099e6a287c0843f087c13353f987fe24aa9fbcd870bee176462f53f58c8a18fc3248cc8a7e703ec163832ea7e3118c9d853ef8ce619c461853ed99160ffc6314c358c6e19143218c349f4730bc7d18c288feb00ec3fa458f823e163a5d4c06b01ee2ea269bc0f71a6d4fae28c8596a7d317a401b477b87aa12cc24b422984521dea3fac0e30fe94f9e11782aaa7cb013423685f308094f8e278938ca7c307dc1d5468b844209d2344c68901ba1a2a9efc05b01514f763788710a7b715b42b3893ea7b30ccc361536d8c364db29ebc5a903b14f460da93d0a7ab16942a053c1838202aa79dc7b1035536862c881a484bf077c0788da082af021c0468f3a81cb010c043810703be4f0407287750ee24b2c3ac87ab04be055a3cac795048144de8a691370caa435a9e9c1e70aa605629e8c2b501354f3e0f38156a79b0c041db53b1a76211bc23a91a48397072c39e53cb88ea38829e4c1df00e914d6014801b0b4214d421453c78b42134a9e2c06d00d605ea9e0c1b527814f0e045821f0ea94f06072809ca77f010c0d9812ea77b1e2c3cd46538096194a5ccc04301ca2e629d3c5a5083e49ae71485409dcb01c4035926b1dca3b5a935c8fb1dc2115c77b4ee59dca11b477548fb88c24e9a1e2c45511f5002e2d580d701a601b40358029004a1c7c1e2926b24be154c005895aa7770ad404f53b1a76246129dcc65f26994ede3399262a76b191c38a53b38406174a9d5d3ab230e11f48c553ab88e64eaa9d6c45d08d2119c8cb4ee784760d5267fc2e119fd1f8601d87e092933b9c76e845b1df5248e1c982d68c6b4ecc9d693b500d63b0a01cc0390c6923ee47d892307f625229dac06b08c23af29d6d3ad276701c49d9912908d245029d9c07108c611ec89753b188f6462a9d7c029003610b43328428a75b01c40358eb8a75711bc8d053a98d760d429d3c45b1db54e962f08602a3d71bac8f553a39056080c47a47c781121f1a319c6330da218ba03ec03d00f92e660da8b98a7431bbc3a0538d8b2217026edc6691bb54dd610d9374a7170f6424b526983c649a29c3c50b0a514e160a9817a973302745cc812e9e573cac03b4d45802e001c6a251aba356035c06a80d327060eac2e19114a3571d2c9c693870e321c0c9c491ab27424e14037938b21494e862bc8910a73f197c300539d808201dc202939b8f0a1da29ccc767254210ea6a7cd4f01394e5e38292b0a35701c40359397235611ec774539788c6118477e539580e201ac2464d4787a6351a9c9c78508054e463478632a70f4e1c9c6d38927194e3e37b86730e814e36036807100de45148968fc7214a153438d870312ca4e2e30a914aa713035c06985c2a70f15742e7538580e244b29c1c0d501a601bc036837d0e0a4ac41d44e31873638c29c0c2fb050547ae1cc91eaa6ff168c39e4de79bce0d729bec06f00da0cfc1c1537b80e201bc9bcc5e10c614dde28492448f271db43ec84630f254dd616e87cc8f831f040d5465381d207940d9857f1522194c9b1537387a6116421d53718ace28229b7c21b26db0b940d547fb8ff61fba9b5c4db0966125c20187cf0fc54da606580c90d254d9e261936587c6129a9b1c109036606522c7c58f24b91ebe1f886e28f4b16448f8426785c2099a151c2e905820a8a357c6af0e561aca341c11b02c90c0e30d808d0caa087c3e681ab0f5e1ee418187a50d054d8627983f109514d7e04c81bca6bb190c1d3535b8e0a0cb29acc3fd26af17642fa53558c8617dc35b8710a6a707b48f75341a6821af432b4e119c220be434553518dde1c3a292c6bd0a4a17e29a7c7390e6e07540e9805701594d362f08600a69718ec9a4c5d70be94d1e301860100c237a29a2c343027a0d8a9a1c03723ba04dc29e53418b5e160a99fc39b0cd2029c169533d881a107401b533b810606022c0c01f0b014ce602d80b0a6670bec350532fa11a427c32a90a8a65b08d42fb532b8e064ac2970c5ff0726033c066808f01260c74169872b25c14ca60918352a64f4c8c2ff5325811e024c333825705a94c8e0478093063a092c166532184960d9298fc74b0aee0cb2944c08f012208440e748578832122a2ffc5ff10ae236c944888d11aa1bd443a88d0a51317fc42b88db111a1bd494488b525ef15c438952898bfe0ca4067888d2512033498c92f710b54c66199834f262708d4988c08305114bde1c892e090af17fc3a5871901a2033c381889f0b76230c46685b111a21a4c33b914c8bff17fc97b885510ae4c2e96d89a8a60b1bfc2ee86c2a5f70ad479f52f7a6164c1440e9311260a4bdc06880cd0122257c2de92faa6234bdc982930e89ff13fc34f530f8b5e257a986c0950122168c2cc4baf83ba2eba985c3950e96033c06683ad25314c1e3818718a60b034406780cd25ee16f41d685b122294bee0c6900aa5ef1d2c976c89f0e314b8e28085cea5631d2c38c489f81a2033404a80910da6170c2ce4857812a024497188a1256e226c44f92b11c2e16ac09185990b3a1cec2d186e1101a0d7c0958856a563023c048855f0a1217440ff852b0246073c40681af25614b8e047809125ee20341ca92ed25ee20341ca808f0122226c44f92e303ae048c70b52e3913e16b444d850b0b5222548f488a6a5b7) (q (ReplayFast.packedGroup 6 0x247a48bc635122d51ee018803305560374909546181b2036ca30547985e251de0f983a8996319dc658547583fe0ecaa39c56718d551c63778dd2a8df0c8416b546da5222a9aa35c20901bd51a61f89212a8cf0fd442754658a123262a31c12b152d51661f89458a0d70b9c83554178462505aa30c2ab006a484aa2fc5630ade3062a2ec5611959516e20b934ca8b30f8c300545789e61a3aa2ac5d727b1514e2f0944aa8a3080c0de544f8bae18dc2fa544d8256142c2965237863a48daa24d4491919512e381862aa89319cc64354478ce219dc6195445841a0f22a21c6710cee3222a20c5af0b6231a257ec6710cee2bf2a1fc5670ae2301aa1ec5290aae115c2e7543b86421abaa1cc5af215d50de31286aea86b080c2e854338b724452a18c0f5100d38263728e08a85f1b1439e542d86461ad26d9c5091b651f063e08182a857009c06a82aa92271b9448954298de64922a13c6fd0d85509633893a0a84716c42e8542187fa487aa0fd3ef186d50762af8528a83704ac70b541982564b1aa0bc2230c0550562b18d80a827018426b54118ad6157c60c540fa3be274aa06c12b25a9502e68e8ca2a81304ac295540584b2181a576cd1d15d9500620b8488a7fb1af429453e387ea40929eeca29025632429e8c1e901bd4f0e11a8354a77f04ac1a853bb82560d52430c63510c14eb6127860893eb15ac2b689f4a75715ac2b68c2ea6d715ac2b68c38a68315b42af896ea64b0ff44955237849e0b5a913c2ab05e61aba40ac635102923fe31a88fea3ff19149ac50f38a06174a878c203036d43be28186a4a1d71594637506b85e61ab2833c12b04063e42831c31d07260f1a830c20317ed40ae2b5856d0abe3072812c12b0a5d3fe60f482169fef0c8435a4ff5863e0b5a7f9c52b1fbf1b041a84f7985e61a3a7bbc56b0ada2b42181c2db06053dbe0fc8164860f022c1834f6b8c724f72735c0f127a11e4e07787929bb70f549b54db1a59e41aa6d0c3fb2695187627b861c9753023c5d44d6f82124efa6b4c0452775352e03393c291f711a447d4d3fa75a4eaa686c671268133a601f9236952318e48ff49a581d22a424bbc2eb244d253e33086b4929703a467447bd89ce1ef23ddc03b0f751dee26d877a925b07d49f1487183ea3682427c5a91bb520ee1c8894e8d670e644bb46178c6e361a150c2f70541163e03286168017034c0358071093a1c7c06b800b0b8a1b62218c1f50b1d055e1cb93248173050472240b3898e0b1405c883b0159003e02c825a800736c4438892d0962003c001884f0cce4ff2001c003010e0234218808b1e8a198c05980dd054d02ce001843102ae021c001808b011a10c47a286630165055e043808d02ae3dbc0388087011602347a280891e3a1cac4a586b307ba07cc7b04157810e022c0468f450cc608a42198157011a021c4a58d3f131318cc411494b8cc6021c046808b051e3d12486c29b095214641f18540886310c4001808701163cfa425c083091120ee0108023054a0374254443190e236c44258229001e24b4258883b01ba0bcc25483e9086120ee114892d09620a9401a84a909e613bc218c08d011618cca0388228177186c133400390e236c400180bb086203e40079401011a022c05990f121de172c8154431801e500449684b1015e02240468087011610c48788ff7038240ac2e584bc886312c4056802104520a9417384b1015a013c02c8282817721c46d88003001e24b425887370176032c07b829b095200d401183e307de0fa42cb9401017202c40e28541109e21c449684b10162197c12d84308177003c49684b10e6e212c93b80af015a0084011804f00b202ec25480dd09de0a944278431925a0224045865f086220ec7ef906720c607042e590249077122441d890d07f2252a41dc23b1075212ea00800f810e022c007462f8112022c6b640bb8046015c6ee84ac8173032406582a5006a12a2001cdb110e2021c0458003001f2694425865f1bfa2622001c8711b62021c04594050006003c05c8235057635a205cc089011a022c7fb81f5010e3d1432f892d280212c40429061017203ec16490f321de49dc00d804f21d63abc23785f3121a122418c84f501bd02e6045808d0e5635bc359400f9b62500400780b381920a9a007c8711b6250041148003280a197c00780b9011a021c05981570c5e3d2c05d822304b60a947bb805300c20bcc7358f6b1ef2352c3088d0c8c5f0224043808d1e3a07d411481570d4e0b9c7bb8f79054a1844013823110460f7427a862e8177021c04680891e3a07d4042828300d61abc27c82f301bd02ce114892d096202b4010804f00b20a941738282800721c46d8892d280212c40598011000602ec044808d010e022c27884a9053600d401183e307d216441548f171fe63fd405680f71ff23a0c22b80770ece4a8421e94078bba1972a02c92d280212c4427c84f0cd60234043808b057612fc32e823507ea1754302540389ea354a6b4d401109e197c6b48844a803199c33193fd9ad226326ffc1430a81212e4d28663109520ee1ff883a9b6321c46b5892c926f1bcc387492d811a022c496865f0cca24ce4998db1126d24b66ff892d0cc226344c4808d011636c26ffcdff280219a49fe54019ad2212a9ffc1ff05f60f3a9fecd69126521e637c874090e34ff443f865f10f2) (ReplayFast.packedGroup 6 0x2d3ab20c6712b1158fe1fe8c04ac7b18dc3379620ac77177432c54738ada51cab1cc3f5097558de2ae91deac6b1a7468553e98bce4fa2b19c661082a1332b18c23b0bed57362f495ccac5f103c2a056278ce2589ab16d6110b0953e63a694f894df159c2b68a6eac1308ec1aa834f02461afcb048540ac5709141288036ac531c1c13885e7088a18c29c0c369076209749c047158ada476c9c385f30e29589e3219620ac4b1adc2fb56238b52071426756219f061a8415795faac3f09441b1561d81ea1a6cb0dc2df1a1558663368658ac2f0cac3574c0387fe0ff46015615814a4f5ab09c5ab0e8958460c381d2ac1f157ca4f560d8b5257fa720ce410cb1538e24a94e2ac1714042e9560987ea17e2b03c5af0b623262b02c1432901580e2ec86c2ac03172c88851098ce20c0488455ff8cc23822afec5030c8a1a7aafdc5d90cb157e620a958eabef18ec6c34a8b95160c045f64d5b866614446ad55f59a2a065aaf9d5b10b3557c62848bd4abdf18d448d55ed8dde478438955eb84a61812a8dc6f90b62546aaf4c50109fa303aaf3d5c72bcb016c0eb55e38e561c62af0d33d0c01577e338925aabbb16c4a8a55db8daa1c62aecc6f7182d575e20e8604897f0acc25f55d5892212f2ae9d5272ba313c425455cf87f2487aae6c26b0c61572e32f93a4ab93197c30455c783a6075c07c80acab8b008401a8428ab871c4c35c85289cc31b9c73055c1892a12ea730c5e11cc156fe8158d96ab7b09543044303a26a45242738302ab7715ac59555b986661bd41b4543f991e49bc6454f779eee2b442b58ae49eef3ddc2b88ac4a05740aca1f95b89f8b48343194303a28a45247e2912b214643e486a913503ce0c0aadccc730aca3042adbc5010a062b0a3bec5a702861df493b81d6ab6b159c56355b38bba19bc32c55b189e2170aad7c6310c5609bc34755ad83da074a8dbc5af0cee12548db55ab819649daad4c72b0c05569e24a87acab4b024404781d6ab470b9c15255a184aa1812acfc41f2b3b0f8c2544d0d892a3432acdc495294d56662b285d0ab2f16c42b285ce90f316c443c55958ae61c72ac9c5b12741564627e91b0ab1f169c0a185750a85547e0a1951eab1b1c1c13885e10c59562e24a94daa9fb1bcca7e52f58e0e4bd2ac4c5b910f1561e09193c2ab0b18c4316958389ee4832a2dc66528b50f6e2d783daab03199420f934caaff19c432b86b70e8555f62bc8772aaf70c04a605579846a1812abbc5b10b9d55d62808099097955ce11a95718bc21812ab7c2b506a955b620f86652a9155ae1f184aca9ff1bdc33994feaad355a43218649185555a66658647186d4d5611d9354aacf157438a5565883e558e3328600aac316bc3a2555f8aee1c720dbc1b70b9a12eaaaec4fd1c85556e2b385711831556634986aeaaaf0c6413f55558e6e1aaaa42c5af2909554e11d892aaaa309ec319554f96aa5394543554d8e0e17a4371554b80ae03ec0544dff8b4e37faaa4c5e50c01551e0e28540aa8b09ec357526b828649aaaa1c55d0e1d1ac639786b0a30b11dc23884652309550626b9267091154ce1a995330bf154fe09192d497e7536c5f9553d8bca091c30153a9a7521c4aa9dc5e50492180aa9cc7530c6554de2ae9422aa6b0fd44954a09a6e22822a99c3f502461502a98c5750a7954be0789374aa5b4b548ef81230aba14f2a95c59f0a320184a94c05d0a81549e32f9458a9af197ca6b55258e9a494aa91c65f28b212b2a77c2fb29dd54862858509193502862d480a081cb019c072551f84220762a8ec3ff07fa3002a8dd4b30e8137ce6f9834eaa3315ac1fe8528aa2f018421655158cee1bdc3a0551387f215ac9c355118476476aa87c1b3097d543607c80a8aa171b14364862aa9334c54a4c55098daa1b7c31554cba9962a62a83c57923ed54163608352aa070ca435755018af21c72a7fc5b10e8153f62b48712a9f719b43574da58c12180c2118da4a5ef1bbc97b54f986520f1a4a7c74d129d53de1fa8d98a62b4c5435a531ba6361ad2a1ec6f9287953d637d8cf0a87b14242d8943ca9e71c1c1c154f18bc252ee38394ba929f0ca44a754ef83fe0eda05ec32b017953b63828718a9d7016405854e98cda0bec35754e78cda496aa72c23b0fbd3b9e7738d970a4e24aaa71c3ff1ac612fc15993f88f5f0fbc3d754e1a74a537e31982770d5d537611a93a4a96b0e9c1aa83510be652d2a6dc5dd0cee195aa6cc4f31b39535e3a486aaa9ab4b9c35554d389e6037aa68c5070a59533e0918d8ca0d741ac15254cd81320aeaa65c3ff2993026425f54c780b202aaa56c333295953162b38c6ea987281437787130ace27faa60c203076d52fea5a8352a97b1bc438954bb84e218c2a5cc321292d52de0958fdea96b1b0429654b38cda1aaaa58c3f10bd552be27986aaa95b08d41a74f99a90e12a2784cf8d1f3206c478454ab8e9a1ad27efcfdf0a5928266c08a08a95304ac6c654a789fa12eaa52c4fd0ba5528e10194a18abe508aa4fc509250d52761019422a9370fa427784a8a93313cc3495497849e0b3aa4ac5091925524e17c86b0a92304ec01b548f8df216e43a2548d8b5e4932a45c7050e35522606d83aaa90f13cc35754858b62324aa41c6430c8a30e26c5c5a50842362aa40c5770a79244e1c98912a8ff15c48ef547d8c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x34406b80db2d260ea4b2b8413084a481c0b096649b3b1a4c6ce566586fa09dc30186df0da20e029a1c42508265b3418c832b06525b8c22796652d264d0cb2bc5e5048e09a411953438b4e109493b81d92dc6104c32f86e7268600dc8ee81792d660c3ca91873d0d525a32aa4c8ef0c822372133ca870b4e197c9358a870826552411a96af04fa091c12a814304ce1574b3f92950301099e5438413089e0cacaa48255015a09dc13e96cd2cae1464298952304cd595e32f83190dce2a1c194954904aa091c13e830f046a5abc20985fd0e121c5c39796dd074a5ac4b7491148e2f5b8c3be803723ba1c5aaa4ca870b4e197c30186dd028614f42ae83190cbe180c2f282750dba0cac3049277150e109420995490e5e5b74b588d972d7e595c3a255498b4e050c29e81d920db05e41424a87a0562a1a568d48701592a1e32f8ad127725a2435a86e71b825524ade86090c02178c54386d729561b4436f82a92cca5a6c0998037011e41b2b4dd6650e5e1cb4ae395a5044a05840cd8383070209b41d44a87846a2a1ab48d2ab0ed15a2632f8ad10c1209dc18c83290c021b4436f96890cbe2b44ade86090c02178c11a954927723704543d6eb150d59de0e7952783e205ea543d6af150e5accb589207006e4d1e06685c2950f5bbc3778a86a0cb1bbcb2b46258c4a1b8a568cad1268e4194a43906524ee59dc12396d9205641b6836865f1b8215ecb489527228a365cb4d56778cbe1ad439086e70c061b7c3688d0900aa0a22832c32b24ee5b3483253478cbe4e942f082712d8209544d150658cbe419412a85fd04fa09dc214934707c215ec8158266a56707ec1d44267a28e44ac86a8f571d7e44d485184e308d2185407182e104cd419632f81ad0dce180c36b86df0da2342402a967695a3197c6e092b32dda08d42fe934720565a448328ad0addb1b9c32f93a50c061b5c36f86d10bca342402a828304ea0bdc35752b3a436197c373832b24ee5bb411a82550bfa091c13e96eb08524d1c1a4830f07c21fa4384860b0af63d5c8a3913522563afc89e80e925655bbe3898a86addb0c6432f86e7274a180c36b86df0da21794684827500aa0a12b60c7070c6159de2bd902b1eae59dc86a82b320e92b466cb96c115a15bae7bb87df2b755ba66cb96bead5f218431a87df1121040e0408102ab775abcadd5345884a4d12b73c5190a3a4972b72cd9303da07cc0ea56e38b4e050cad256e18dbe1b44b4456df8cbe1aa4a7056dd8d5613e434956db83da073ab6cc2bf244d5b5e92e80d3006d0c5616a82d7062a0aaab6ac4fd2aed5b4e9368cacada307c40c056cf8ada23fa92cc2930719114e92c8452ad7b0abc1d854a797622e145cf849516fa529c5c24a87950e5af2b51c72f03b14bee32f8602a0bb430c97d905caa4f435487c82b11ead521e9b486ae9b6336c48628f41056a417a864c0952d4541b67a395272ba2419632f8dc12cce521cb644f47aa4e521c9094f339e6643247a682b320d93cce79982af056a3d1a799cf330562419256bc19f15ad5b3617382a6ad97170c2cc56c9aa4e12a2b63c0610c01269602389a4ad8b088c15442b785260adab61c1f324b95aee1498d6cac9b326cb268cacad470f8c01b4b718ada2dc2b37c10702b12a1e54385af2cde1d1435d86f724da334a543ca6d150e5aec53b569fad4628c2580caf72d3e2c02b60c34f1a7a0ccc58456bf8b5e16c464d56bd95ee34f45cf56af8ae25abab5dd51314c1595e37c9656ad7305040c056b789ea11326e1c6fb1b855ad625184cc85770a4c15d5559a40e00dc06a9558ad67168c290819f2d6257442cd56b18b46599c2cb84a9033e481ab57cb1d0ada2caab56c7072d261b8ab55c5b117295aa61f09698ad4f1464b334b718ae22dc2b52c38302361b8ab51cab305262c02b50c46108f63ae2b4fc5af226d5a7630186df06b904e609c803694ab15b452a569b8b622a0ab4cc341068600da9a2c39908264d12b49c3452d25599603780d52cc95a5e530856b14ed5a160fc8182acc75a1434980db240e0584b31568581aa0be4b428036ad2b16ec28c9690ad270d1c01b56918b76168c2cd819d0b8613e43575345829e4d12b47d1430b9640f2b46c0372d1e5a3427d568986fe5a241c1568f806e037c104819b03a55a362dd968b833e166ab44c1f707515a0e2dd96830b854d169a28363068200dab43cbb10cee2eb2b42c16106f95a0e0ce820903a5505e32f82f3282e0aaa45cc8b90abe22fab40c19b026608240e7567f8b4e477401b813b0a792b4656c8ae515ee544c568567d83b2075c104925cacf71d1c93185af197959e605392feacef3afc3fa8f56aceb05041b256738dc20dfaaddd5bb168959c6887857f1ffd59be5c68b9f170a544c5be41138226045437156438dde590ab36c7030c6151ae107946aacd707b41d4566983aa05d40eb4d338b5234cab33c5a30b29598627e9660accb01b4069966387520df256bc5210b2d2b3e56b84fd159d59861fc856b2321597e12782d4acbb0164056565b89ea1232a2fd45f181a15a4637565983e2074ab2bc6f71951595626680acaca71b4c6bc565187c2113ab27c63b19a9593624a8c50a8cb142ca32564b85d60eaab12d6250e1d5926b15835cabe3142caf8563f87fe58fab23ca9b04762c0ab22ccad293e3192b21c6f90df6) (q (ReplayFast.packedGroup 6 0x4b3445c400b801647e41e2855d00da01ac0c1417d8016359c8fc83c50fa6159c2ae806d00d621a40be890302464b544b287071139359e1e287d30da615746bc93da8fa70f1400586d31ace1f4c9d14d6780160f146b391f912de035c069807100da5ac42e18fb90a9a413a6b3c3c50da61f4e4b7855d1af2598a1e2c7d3078920ae6bc882a8fa7002c6b380d501a601c403785b112de1c1438183ab12ca18d4b6c857922c242b430a917a8a27041c28985588a6b13ac10d87d280174fc429a800b0ace157448189650e0e227419992bb2a6301b403581809af3169c6bc53f19b2e002a9d7c211028605ea924c18d0b0925862d381432a61240e31a890300e201ac2ae93db091618d448184191ed62582772c5751bc923ee28485568a6b1bb4005924910d1002e005888510d216c48d5400bab2a002c4b789571c2e01b40358123025605ec108882a878b1bb43a2400ba3564e243a5871d0af2256c36286d300e201acb6c83c50b2e002c9d78ee527624fc447d845d23290f16368807100d61cdc29a85a10c023b941e293b127e223ec8ca495b8b6216bc4ad56d78c6a5b62acac6352dae46acaca96d98b62240a914c5a724515b5e31a891f12de035c069807100da170cb58912d1f8e15342ba9144ad9310649cf56b18b6225ba005c00b01a6009439e839503455abe2d8889cad4f1064247569b8dbe1b441c156958aa60012b46c33b06d159b62f0807100de59b2b40c65f2ceb10649a65663a7b6157c4ab5237872648daa22c74b288939ae0218e6a9a67029c6995657873259d2b19c3911b2958162d39604aa771694b194db58cce4eb26b4c6651b692ea60fd8ba89a87039c6b44ad78b462b5a4c2c6672a751e062cf898489a301943c044cf89a21cdc26747d38c361f4c9b647b383be59ba3c9c46f008201da002c79308c648243d98015000a350a934c08924d1594e029923aaadf55bc1db4f4f87620ac47a755a1ad321acaaacc32104960a22a92c24f2749259e1cb8966a9b31804a9e933ca8df0e5c39e537b82ca0d0c1af531ba6361aaa935c347068a1c1c9bd85e12c524cf4ad0969286270b5c16a8313055540262d79230844b036406d868e8207197c081839904a65a72081c65f044a040c1cd80a7049e51ba26ac08f012a135269fc091012a166a4a4cd3f1291040e11285a90cbe040c20f926a8207040c133d47d2d9e365a081c225294e197ca9e81030c021b7436f85e304ce536401b9207019a170c98642678cbe040c30085e30dbe1b74a9e8225282e529c2d484d7011e00dc099902b04ce04cc32f85a909ae045c0e0857b02fd040e11294a70cbe54f420881030dba1b7c80494d9219200dc0488d54a9b316a40998ad7033e04842cd815f0942170a804d4172012033406783a922f315ec8159112a01340ac80450d582c20e0a804c65f044a040c2fe84111b4a04cc36f86dd282e4024133c12102c2099a804c65f044a040c2fe84111b4a1b4436f9417022e099c1c1838104da51da133c3a50b7615ec6cb8f468207197c3018103046a099c11a8d971eee34f45b84f47ad7e45e2181c3190d0e1aba081c225294e197ca9e8411006e0aa4181872f1e8e14840cf8d551bd6128498a81029e8f041425881ad1e8e15ec81585bb29b243548a29135201213940f2857f032a1e7c3b5849709360f6432a912b2b064522a6cc133022e070c0bf4f47a9b2484a181c225294e197ca9e8411006e04cc2d483030a42067c6aa8deb03ad0c0e11294a70cbe54f420880370266180c15494170b5215ec81585bb1e8e54940b08b010302113c13c827d2cc60c0aa92c3a52225548e36986d502413d1e0998deb1e8e075c13e81170301529e32f84232b79040e04a90c92d02037ca35832b0205505e32f9524844b197c112839b064252e4a0b86aea6871784580c70704e2561207bc0f701592b462f184130c012a1e0bc81d8922f182430185e30851099e4448d3d11b5089632f8225274a08d454393b90826178498782672a7a245c568967f00de01c4b6096ae95a31c5cb714917950e08949dc8413261e099c32f953d0a62245c34296c915a25a54b584ad1844a245c343866d27722a1c29b85310cbe099ca558413261e54f438b85e10b4e1b9cb7195c728ee37dcb6b811d132a1b8a48bc2670d5d0896133865f2a7a089438bc72f0d690896373865f150e169c13396e3122e1ad4390930f23ba1c5c30486010a821b7c368813b04491c5e54396e3122e4c3c20987172cfd245e31a89168e2f099c543841307ea1b9c32f85a72dc60aa435a8721261e2b442ae853703b205e414382892ab201bc11a85fd2d661c5ca9186ed160219b4389967a960316ec38994a71a7a2c02987c65f084a56f2133ca870cbe099c9dc93a50bc2104c13b930f0b4e594cac2530f84ce4ee454385370a624d0c32f93a504ee09f41238235065649dc21284130bc20ca4ac286d50e0e0e94b579677038605bc0909207006e062c95b91150b624c3aa9cd47706f94d0e32f8267274a09f41878277048e4ee454384250826178419485a70dce5b8c39e86a92dbe18b47e2953900e213d437687072cfe5a9c2ae8713074a5afc88a42678cbe0ca418c82672686595ab44c3a906fd595e304860104ee5b829a1c2672d9a0c6454396571b3a050c9a14917922e49bc4885657884a104c18c83290cbe) (ReplayFast.packedGroup 6 0xd9c1ba821f1d0215fc7524e6587b2138c066802f0056007424b87e325de1d8c21e845508ca0594216836706ea4adc10f8ea30aee260a3f2c60b1d720254047802f003a02447388e651cfe39e42bf84e903ca0f6473d84970fc61f94977879d088210f49b1854708aa116c7368e7d1cee14dc2164e7b812a39e40478e65096a39ea9a3c0d1268d3aa60498ea8ae8f033c061808f01260a24ba2c2d5065d418e04780930bfe0e4c18e90630e560b4aba1c2710c621b7c1bf574190a2269c14988d4ae7f034406685c4ade300bc00e893d085e125495b89829ddb16c44b94ee381223a2c0498ead012a3b8c06880cf019a5cfc38c872d0e921a3c2e185991dda5bc432a897cae7f0344067802d0e0a1a4c13a8e9f9dda184474f573d81263ab404a8ee31dda19544d49453132d36963328da4ae771cbc39c8ff6ae7300d40198348ae6f09c41908280ae6b092cb2b542b8cc638221eec2d505ae50ac1ee56e18066147c6aa96e10b295016333842528095cce16a80fb01555cc62f282491ad15cbe1cb824b059d0ce619c812506a15ca60f080749c9b3414b948e4cae4f5c9c572572d95de140c563572b8e521cc435a572988c638cab93c3ff15b147f62c891fcae4b393c316415b820e056ab91c6bf069d0c3603d830d12c95c8623984791c455c7e261842e9a9f03a44b284b51a9d5c7613a827e8f2703bc3c953aba7563212b8dd3ab18115c6602a87eaae2f1b9c37487eaa403036c394873124015c5637386e50dd23214648863719154e0619986fb0fbe08d49c0571384220612b88c2351a7931fe37386e92e2218f43218c7eae231b9c374970f990618e4644570d8e521cc435584f709195c2e18c826d050d348e07d81d89207012c481458d8dd20e6c69143ef87de16349095709822600da4bdc02112f5248e127866712455c0e12790b78cce180a84ac5a5083e14ea79cc5a10b29001e85b90b9212a001c79c4fb983c607740f28fb8aa4b0b8c17082db212d4e86374871f0b3e1cf207bc5af2741013e02780f69faf199ca924f19ae063f5c78c57078cca182208ac111022a165ab82c5a70a815c0e0da8f18ae03443430a9098ace71b4cb3940bb89d602eab7fc29316de12545ba51b9856612dc0f4519f81c601da179c2f3055546761388280a17b16942a150bba16a42ec8ce861b237142d68cf90b50c1e42f28cfc6150c22467a42dc8bd0256216a78ccf27035e3c627ebc1b31fad5bf64c9885504762222b7dc2f90d1d5be6017842aadef00ec04d4159821a0562b7ac10d03295bce1ca81d4ade33ba42bf8ee2addf13c49b241a58afa0692b76c3d909c610f2b75c6f50de62c7ab74c1a324eb007c93a56e183ea068ab6fc08b01123c5ab6ec5fd14d149d6019842aa15700d401983490fd11e5e04582db055e49d23bcc7970ef1416e82d861520fa17cc8a8505ba0b617cc8554d6198fe15b4664401789de0fa40cb40119ac210f400880170f995b661f195d0adaf197c6eb4f3b80ca019c1b64d4b9a963ceab58c14906c929961bf8383050e0e7c1938cea83d307a45368a651b2d491610883951b29299653281e90ace29b2535c4db0a0929a6030825a94c71cac9a64a358d0a18b20f4c1e923ee28d42bb8a62946b07a438c8a650a121c0c53491f70aba16c42bc924514a507a6395874914d65ac452986450c7e299c534934d14ca29ac529864514ce18fc53485e10b6207a49188a63146a104c58056b18e9229ac3968a6503d2298c2b987730e3629a436986370a76106453341e98b621be4535855f03d15a46b488a6d2d5e299cb58874914d618dc3228a692afa294ab58d69114da5abc533871923ee1c0c534863b0af2294ab57c2532b520d7439c872f19f6180aad4c6d50dbe56a438c5691a8522992b41d699006e04d41af5625a3ba4ebaacac26f07594fc612985e106ba4fae39c8602a7b7190cb1253af829215d429f53898cbe094ca9e85bf0c060d841f3805f026a00da722c14f1c894dce33b8740a6831b742cb859b07e25742928c71f0b463822253c4f1094d47e61458a24a3ab08341d08078a15b0e4467b4dc784ba0a023f3c3910f7f094c67b44e7a6564e5c24dc73f05010a7e03090c8853b1cbc39681432d0507a62e786970e81072e30d8611225d027e0f481a2801b07340e540078caa0b7c27384b5001a0ac4004800709320a743df87e6801b12d4158865505be03d4273800d013e1dc46e387a7053e063424d504f807a04240d780eb032a5a4403b4d6789ba15349b9496589c60f6421d495b821207740ca493b822e21c21e0c03d23a90eee1e083bb0e79240e1e984590a4e100a47ac59f27d522fe036806b275d22e612d8282905750a447a47e18832199c9a6417d82fa372c68e896f02fa1f4e8d585792dad05f6036806b02fa06020dbd39528f905f606b80d30b8605f40db85b12356598c8a243c581c61f820dbc17d0246002c49f81b7258e1c6cb5841b7a3564d046c6896e82fb05f44ad91ab036e49344b741b782fa256c06b80d30b8601c40368fc7228a1534896417d81ae034c2e183c502fa46ac28c859f0b2a12442cb8781285220ac8d5818707ea048c8a28565123e49440db893a82fb048c0be8868878b048c2d888690b6205f654b88be80171b4c0be800b2c0a05f48d5895b0da64e2400585a30b2e061c38296af078a))) (q (ReplayFast.packedGroup 6 0x2164268851108634340f44007812202542cc80d1019e1a34047808501263e3c73d90b51d2e54940038e6d1d4601a430a84e31fda3cf486090bf01ce0ac40f296349d47023c0428091217240647b891ad234e019c07382b103ca1394b1a400781263a5c04a90b5011e0244308860f000e3fa274bcea30c22183c8474e71843e3a6c7398e65012626a44d088551ce2236c1498e969ce3087c74d8e7310aa26a446d82931d52023c0498e709d57024c75582791b6139fe06780cd01260ea473f4ea39d4643b274dce650882034406780931d364e5c194831d1352268446d868d135a2154149866f1d6643b413d8ea38c2a424274dce650882087c0498e9b13522684751832110aa236c1498ead04f63a5a756c0d1019e024c756860f0d263aca757c29311b53a8e74d89a11352034406780c3011e00ac00e809301221a3419789ad02ae199cb81824f0c7e19bc44488db05aa1824490873b0736105c20c9341105e054c4ac8983025606347c64e9b819e030c047809329da23b4395872f2cbe0cba74bd08d0c2a433a732c44129e2087a220c21f01a2033c74b84411cca09f413d95cb1d3539962f08e652e0617fa74dc68f0c65399606780cd07463ad2220cea31cf2087c74b8e9b01a2033c3498e6508825cf2751c21f0cce3a5c74d80cf019a023c91b8321074639947514e9b811e024c7578667246e5c0c12786d105aa1cbc38c8e9a9d5f09f406780c30bfe0cbc32f86030da248f474dc0cf019a0e8c01682752e02268274bce971d353a9e36a95ae9d3f52b43014e9b9d36087a732c0cf01a21a4c01682751cca3a7a751c0cf01a21a4c4cd89970ce23b5274ec749260d110622089971ccb18547324e9b9d363a747518ea7012a024c0488eaf1d620cec37d96af1b625c4438c910f10f61c0c44f829310de21dc7f885dd04c536c604780931b613ac604988a705264332757ce9d1d463a9c73992ed012a0244b9f88432ce24452753c0d1019e033404a808f012600b4048872b0e5a1cbc3a482d30b861a3c2cc945304ea3a9c75288492872210a753c0932e82266c73f89a69d4b024c1808e3521fe16bc4be4ea39d3a034406780cd012a023c049809111a23a8c395872d0e5e1d2416985c30d1e235441a859924f24422751c0cf005a1c6438182751d435c044664e9d9d3a22bc74e88f1111e0cec739926d106d3a7604780930bfe199c1c982d29d3739cc740c855135222ac96d88da9ce7023c04992d89cdb425c30a9100843f087c7398e6c9cf3033c0668e9a9cdb39e44c98e6d13423a5c7404e9b8bfe0e8a74bc0cf019a0eb2740c0931156023c740827b04f20b346d888549d03539c3194e7d8daa4fea73cce790e92034406780cd011e00bc00e802d0122020c38c91f702f21c0c0bb8577039e0eb413a8693085a1abc13e8e7d20b63c0c4124e7d811e02440e78f87104139e606880cd0b8639e474080950da602442ce8703011e47dc73e872b1d071cb42694e81812a1b4c048859d019e00b43818275019a1b541d69063019e030c00e802d1cfa3a0439c8669065e3a0c1404e81811e0074049802d1f1e1cec740827d05a63a0e12d817706bd3a0606780c3011e024cba282809cfb1a2473e4e798122033495887190e5e034404a872d0b861664395871b1f1e023c041817902ee59a473c892f1272191447e4e799cf2209c4148d0d103d39e606780cd07563e1a739ce7311da1c1406880cf019a025404894ed0e561cb434785c30b3239e47c78e7d9cf639f44978637127139f604a8e7d134e46dc4bf4e7d8c6e262c68689749cf7266c4cb89791a1a24c2739c9931ce626b431b89a10e0e39e613885549ce7087c06880cf012626a47398e7911b639ec19f896710aa0a4c73e827113421a4c73fc67721d139f6047809106fa02e473e4e7b8122024c46d808f003a00b473d827904b609f41be866305a60e6c73ec82f02da05a47814e7b811e024c73d8321059939ee04988552dfa0a4c82f4e79875e39de06780cd075139ce4d480d1019e0074049802d11f20ca496b88db10aa0a4c73996fd04b646744d086930cee41a2739c8f9043e0e44b198173248539c613c905c9cdb18ec04189208fcb12dc49e421f9cda087c06880cf019a02540498e7113424e5c1d48ecb11da1a443f289969ce33ae430792629cdb087c7368eb89ccb033c0688693019e00b413a80951d42024c7328ea70c1e265a736c0cf005a09d406683ad0882265c30a8e9a8883033c06880930d261f942204e659d2e195475347e59d56195476a4441812a3b2a10fc0cf019a3ad410f87070759087e75a80cf019a087c22085548fc7033c347455581a2033c9c8421f843e3ad475c80cf019a0eb447689730aaa154c3a2444184e20eb210fc0d1019a170c75a80950126024410f8e831d5e39cc758857f0881087e3f2821f012a3aea10fceb50882034406780cd0056087c24a81650e0e0dd4319868f247a26a2220c0cd0056059406880cf012a024438383750c665b0434786dd0b3a48f44c1421f9d720f642718eb50c16033401584411cca125c3f192ef0ec610f422d816506ce0dd410f8e9c9ccb0f64271860b019a00ac04881651cda1ee43ee843d08b63a242bf8ede88833ae475a860b1cca3ad43058eb9019a00ac04884410fb64a0c738444187b2138c30584410b623b02738c1651cdb) (q (ReplayFast.packedGroup 6 0x39e640f88431cda3bfa130c095011e02441308e791fb606d478e4e97811e02442d396f29d03023c0488f971f1606c47834e7f9cf23bfc06880cf011e024432a8f0906aa08d4ae586929cf30254047809104c23e22739c73708320344017934d032e121a732c5a5083e1352709c12306a20cd41aa88cd29ba23226f0c0071102190c324863d10e6218ca2d88769343001c4bf864312e924be00389390c8624ba455c01d005a22aa475c00711d6190c47948c9800e232432188d49327251c4be93f91251248e31c8643133524863f393269173001c32386391229229600388250c722082306c00710a2190c42340078c1a001c95b8983114a24f44d4849523a625ca455c32104b5229600385a50c1a025404784cf244a134c20a89930cc2248432289ac906b198435540078c1a3bb4306800712b220d4284897291130344066809501225b2a41ac959086625cc2af87e58df2155a37fce1309a9183600380d1005e065c00380d1005e55f490645c584960cba220c5790e350e1e017920c853319a48f6421f86425cec30640078882001c10f83870531087e10f89a124de26a214cc33f0e0a53b4a458e7707021cbc0b59242800f087c22080cf019a00b413a932707463a842209327043e001c039829911f217144774299843e033c01682750882001c03980cd01220ebc1d182990b8a22ac19d8e6511561bfc06780cd08820ebc1d1821f005a09d40038073012a02441428287221e08d4129824b05f6264c42a85d704c6260c3618507057a17e46aa87e48b8b033c06683a3005a09d406880c3012a024c0488285050e092c732832f0e921c6444f85c50d2642ec74b90af0afe39b44214299819e033422083af0746087c0168275000e01cc1428889049621241498996843f1104003807301a2033c06680950122182c14c83870e06087c38c827107561cac396872f0e92170cba3868f0b32092c13b883511a223c44268ea5134d20d645288af1186235441a85b12211229606780cd075622241498843291e2102444c08f0126229214cc60b0882001c039808f0126236c44482992a12259c42a8e7913520a4c452cf410076038c04a809321be353486e4299800e01cc220888911b6182c1a580cf019a025404780930cda3a041569323072e092c0ab83a3059a0b544c983210cd226b44d486451172229414c95fa9173264c04a808f1ec23cc4b7885f31eb92296071803b233e1da43b2823f20fa353483f488991b60cfc1388967050e0a1442a82fb046a0adc4d44441800e01cc06880cf0882229444488f9124639cc13888b91bc218ca739c0070882248c42a888911f2236c039801d005a268473983290512096cb6b89a90cda39ee2ee8db09ce7001c22089a11246215446d89ad135239c62ee866f1b630a4c32c4923914a001c220888911f201cc047831d25ae248c14389ad132609c431b89a09113001c2208889011e024c7388e73064236c446d4e73914a001c039801d005a39cc383827126f2096c1424e73800e110473988548c9f00ec327919f0f421dba739c007088226844d485dd075e236c14996191cfd39c61d788a5000e110403980d1019e030c04989ad1ce221541978301117226844d4868d0cde3abc86548b9803a00b4383827126f222e2738c0070882236c444808f01260ec469e82fb046a0b32452c00708824b8447c88a5135a22ac06780cd11b60e8c739924b1112024473d8e711ff539ee0478093060236c442a4e73800e110497088f91156033c06683a3114a26b4444808f1ce639ec180869d0fea3d8a73dc08f012643143ef8f49259e1fd2739d24b11f122960038441114a236c455832126162152738c889031a260c95b940d12b12296003844125c2222445580cf019a023c04988db074622946d8d711059922964448855295a36c2306c08f01263f522aac08f01220e5410881d50e5a0f3c18e85fe888322941c3929500e61104381855488830e1c06780cd114a0eac2208073005a024413a8285046a1834732d00d0c2a3f9a306c60d10ed2296220838701a2033c066809501221c14a7688ed1cee5d0c396868f0b86166473288a5254a265a732c09112fe16bc80848a5812219cc8094441870e01cc06780cd07521104452870511da522cba188f30af223bc31f88dc914b033c06683a901a24a542aa889f0b8a2394a1988e68883033c0668387075201cc0688441114a4a542aa889f0b8a21b4a19886e914b033c066838707521c14476948b2e8622042bc88770c7e218a220c38700e600bc00e88a50e0a53b4a4585550e561cb42bc857702de4a3c0b58f8f0852110440b90671201229606780cd070e0ea40688095005a4a542aa8703113e09d434985c5050a08d430690b50fbe42bc2bf88a08c1b1f7c4524555819a030c047802b003a024438d87190aee1cb43979669042e4e12220c46927610e1e06780cd272e0eb4831421f8e0648f42aa40858cca3e3a003ce9b1cca110410f80d1019a02540488e71272e1c14a7688ed0e561cb438d85c30b323e3c73d8e73012202542cc8f8f010a034406780cd0752001c346860d1d56024404a85992e8218fc75186f70ce60e1a306c5d50c1a180c13c8ee29d4715e441c4387811e024473683871e460ac47fe4e6d918e0a4c4be4387819e03341d48095070e22bc46885af22110e1e1c3826322dd) (ReplayFast.packedGroup 6 0x254048815702923ac44a1832f07462044409881b103a2034b488809092a0634807481d9d5620da40dc3990b4e5692409c00711aa19244c34811800e269c324896a901b02540498293131e4af449c42b9819e0334061882105724adc0a488c71d62239c406889b134225fc0ab894312fa210c19783a3131d203641082b9256e0524003895f12522034421881112ea191c31c890912f215d4041933b1cda4a5405c8271103e4ba4143481185722084129885a901b3a9441042b9904221bc75282b88dff0504ad242b99042001c49088a110260bec15c88372982202215cc921000e2084450881305f60ae442380072982253440d8811104e477c15b880d046a36fc0918db310390ae600388210dfe228440982fb1252207c04c8e6d057122861cc814101723c24450929b23bd211e470941511c9204e49086ff019a030c0478093042e204c39688891252210c40f8e6d11ce02641018f2490272084003808f0126211c11a8813103e253440491df1e6620346e78dbe9027208437f886f1242001c4238235128e03340618217011e024c4c9820311c2204c2b68f331b9f05dc14449939be21ad435787370cda386c4be8e6d2bf625d24a3c007107a5a4441b856d04060a24a5292dc908f208437f886f128e213441e969127f237c4423494790421bfc4378921019a030c10b80071b9e264c6f886b50e6e251c70dc09501223cf42cc4dcf9d96207a15dc0990575264e10188df1d525332490c6ff104221bc0038391264e1d3467b82351242025404886ef249a1d0c2d5866d0d5a1cdc32f8599128f264c4ba4921865221be37f8821000e033c061886f134225fc0ab86490c7a24244bc825301064fc4144833f264e0cba437c007019e0334061886f02ae24841978943074622a4324896b130e373c4c789471071373e4a388dc931f0a4c04983012189261e4a388b492d724644a3c0831b9d22a646a88a9134e4b6c42849438186033c0ab832f011e024c05c892f127220a4ba0885101323cfa497c33f000e024c31e892f1286251c180896b0526430a4b5d3f11199251e0ab93f11091250e9f88996925f4fc44774921924221be00389231dda3bfc464892f1d6621bc1c8932726463ac467b860d024608d40418271050e0bec6d982b712d521be0038095012223ac2b6886f0b46250c2d5859d0a0e14a438983ff0de6258a4a1d4350b9e1404414486f812a02442cc859b0b56141c2e785290a020ffc4c746ff800e02540488943130e21bc0918e1b113635542d085070b3216ac4a38eed11d61bfc2e8873904061c4cad286f31039226e41089a10cca094c44d4e1b811e02447408e7f039e087c73c49879042261c73f9632930f2084993833f1d0249844d04947812a023c33293c69287001c740929a90df02540478e81128e386c26748219042250c4c3886e9317262c4334987803a00ac0a993472619243e79880069173001c45c890f0c82261a44dc007134225fc9d2863d12f121be43788210246226a4a1c8210246001c95b886f128625d43238639121225e4041835106660d5445082351e9309c41424943a56e2084091886f12864f0c42dc65f256e001cae5860912f2106442d4943a56e001c4d0897f0c9218f44848979083255c411a8353066a231a44dca97118d2086410889b000e07fc95b8f491e0e250ca11886c92874adc7b894a92846250a7b8d42310393d2695b81ff000e4c3479ec5ab1e0e1742791d42912d93c26047809123cd3c1e2b692f09dff001c3238649131d3ace003891d0c86243a740c5a1111139fe33080cd01860254047894f09a616a410b495f800e0254732953b12ea191c484489b904207fc44d85d10b62257a44dd2eb000d21de2ba96a690432084003942912bd216e32089089043023c04881cf000e208442d889b101621ec77f82610caa21da4c5c56310d9253695b881b0ac62072455c56312d5226e003808f0122073c44d8007256e209ca0c89529137023c04881cf1e463c6473f485b811e02440e792b7000e3acc04780911e32216a43bc6ef0e85216e003885b256e219c6d9886c90b7208495b800710b6253496a86470c72226c480895104e2020c14388ab0509216e6d994b512c5208695b808f0122073c00380d1019e216c7768e810c8621cc410887713153a060478091039e03440678881134e21dc414485ba56e023c04881cf01a2033c42d8881134e20a44aa88779dfe098409586551d01216e95b808f0122073c00380d1019e18f442d868d104a265c4a888771dfe098432a812b1e11216e0038649011e02440e78f0710b63c8a740c68f1e11216e95b88b528b6216c45b85011d013cc641e941510813c8e95b8eb39d66206a783c5e1011e02440e78f07104e202c19a970324da2022783c5e11dfe3c1c19a8eff256e5c0c7918293277e254a791d2b7277e20f2783c87b2e060a4c4184f03883255c274dc8512e823a6c49c4e658cca3992776c00712aa190c4a64923800e248c4c7863d130d248e49180069dc721ec00380950c8e4ae4431953b10c93b2e95b881b000e3acea0a881c90273ac44098ea91dfd3ac61c88eada4864c9a754c8af1d4a3aa414988f09d57204c47888e711be3a8c4574ea9ac6620da752c08f0126198c7c94ea385263a6a750c08f01263e4a74dc095011e024c04880991e8a3c5c24a818d11a1)))) (q (q (ReplayFast.packedGroup 6 0x87c0ab836d003a00bc9dc84292b964b24068802b005a4a541a4920d0a62202c7e2866d01ed202e13b94368a63178437393790dc609e42998531030120261b6821f005e4d0c131815706da034406787158d261abc17d83b12a92001a2e2d69d2b961cbc98d436d8106055c10f802f01a20db40038f071b2d0db620c85752772065c245426382ae505c10fc157000e0074016836d0c8e18e410f82630b8a20dc41c88490652020c143828904e24c9c12d45c5803a00b410f85c50696096c1b6823b04c6001c32386390e2a23bc46e8083050a09c43ef888e8e2b0074016821f0b8a0d2c12d836d0476001c323815706520a2404188b9233a1f7c44945c584c6001c1b6864702ae171445c88dd10c63ac49939633065209c40b982868b8b098c10f8157003a00b404185c504b6217c306c32905111716131800706da18e406780cd0b8a23bc4788809115e4b6c44745c58106001c1b6863902ae3ac499396330652253c091814103fe0a1c13888a526be24c2131c00706da087c15c82630b8a183441e8715106118362e28263000e0ae41b68095011e183443d886729c6219426783f513164874436460d9e0e54422e2c263000e087c30685c52852230a306d4291081171615c815706da4b4c77142638b8a020c00383af06da18e406780cd04c623343068809867e2022306c88d252a477c2ae94750305098e00383af043e0db40ab82b9019e033404a860d0746202c2ec881110661bd419d92cd04c6443a408c095011e4ae414995fb23ae19b444a86611d0620d2405c08f109a229c7a791d68c1b001c1d7836d0c72033c066833f0c1a265c404c2710e0e5a22306c0b9000e0ae42e28083043e0db431c85ff109222940c692588bff09c492582868b8b001c10f836d0c8e034401788b9107222d448c82932bf6475c336889304e23f122b7c14f1035087e10f815686db0ae4a47896282af001c0ab89231dfe3acc2ff864301060db4464856f0b8a097413888a30dea5a322e2c0cf01860a142e282868adf055c1b680070bfe190c75881491dda50544b1436d82ae3bfc75980070bfe190c041892310e60db4475856f04ba09c4adc88a28adf0074016856e86db055c00385ff0c8621cc77f8eb30106248c06780c3003a00b41d788090c1a096c19783010506097413888a306661bd48ef83b706a215740ff8123246a0db2404c08f0126202411a924b059920260ab8d3d119117fe79180068adf0a1c130c285063a096a0abc2b9000e033c0618095011e024c13081570ade12c42ff8955134e214428584951d365d044148f451016220440482b5218e0cbc94481232545202e05c88a8901317fc69e88d48bff0ae400381570ade202424a863d04c2204440b85ff10260bec4058293056e479432e82350d2e1754b1c86049017202c4244813800e18f43248813052620e4424881f810620761388286902f001c13081570ade202440880cf01860cbc4098293121d204e15c8495012a024c8f28699218d204645e94151185202e06880cf0bfe1a3cac6480990160ae41308953000e20241fa88ab270d20262f095eb2ae221ec11a8d3d11a115be003856f134e24d4405864928b624622b7c809127215bc48e881111a915be13089550572001c320856f13364e1c2f083f52ac5204640480071272199415c826112aa142ca2d8417133616fc37885dd095e204a404c157000e192431e88091022205c45a945b1199205e00386490c7a207411a8293056e1a6432c86bf24d9204640880070c92055c404863d11fa24c40418817046a17fc45b8271251a0ada40bc0070c9223f4041863d1262055c14282710bfd2046003864902ae202431e80cf01860cbc40b83011022261c14982b723ae08d440e892f112920763329707274a105c48a4809800e18f432488091091205e46f88ef28b62372408c00704c220444929415124d204600382b910260edc0ff863d0c92098404780910cca204470981ce90230344067809500560074049815310221a344a8882502563e7a408c5e11022516cab1890107ea5132409cde110c9204640b945b103120260f4945b1071055e1308007011e024c0ab86671042093cb8182d5274a18242ea839b07ea105c4058809127218f4498480b800e269c31e899690130ae424a865709761a5c440895511aa518c41442619022202c1308809101a2372404c80b101a4be448c82b91cca23f424a88391012205a405c2611cca0ae40038649103e23cc74d92f91051202604a808f01323d4a130c8091cca0ae40038095011e098409181431022202c32488811272269c4288829092a02649d484771ee520464068820901709840a18123075e202473282b9019e030c04a808f01260cbc40588811272269c4288829092a02647a58f45055e0d52405c007057218f44058831107221241aa84192ae5202e732830110160d5454b8235116a3c0c466480b812a023c43d88651016125404c8f4a84c3023c04888131042204413081cf03fe20749e6891c903b207400342619026208400382611052192440b4821800e207c48e863d1fae245240fc0070c8219247eb899a84c30ae440980071cca2044130881d8c9253f44b64261923a0c0413048138aea39cc6e6426191fa24641db849503fe0982408c00710a2192441c880d810621da404ce65057215f406780cd0186) (q (ReplayFast.packedGroup 6 0x3e5c32386490c5a581c357948504ee572a7cbd5672d7d3e4e06d80dd01a25a4c1d64f8d826e051c01b4f8b83ba413a7c4c4a32dc120960ef88249ee703b499a4d6f806235ba7b8c4e32715212625988489d3715d474d49438d92250a4a9c74d12a5214626e88508d1b189c3464f4f8b4a58ba7a5c74b1ced3cfe0479270844f089cb6e4c7f98fe5c526c1c03b233d256e0d7895a92a3167c6c141c98392254279ec0872dbd3cce36786d70d1218c427b96fb1bed3cc603596529e4b0d1cb52431387260c4a18ac66306293c8e270961c9e0b1c0c3164d6f803e5aca609c5a12d69262633394b8904f0d14aa647cd8b62304a3e2c75309a51ee6413828681f303e46a847b1a6c64ef46b7476381f24f021bdc05d247505660f181588613083403c42b186f63452008c2b12ded002610d936d0f721e843ee861b09d600447ab800908aa10fc8a386971b021932008c98904364db43dc87dd0ec6186c17284eb01d21f3478291468013086c9b687b90fba186c16891210ec61f143d8876505ca08d412e8f25226a130c78485ed061203ec791801100120ab41204309a1f209fc07a869b0612013a792c3d91e45262630d866d04ba10cc4c44f0980b60f8c261842a8023186c9b787b90fba1d8c17284eb05a2448479183d9226a21ec7ab914701d23c2423080109e4714d423091469e1344f4782c0b50fde1a5c2308505087a10fc25884b50b660f4489a95d12289394e0f991ee87730ee41df873c8137039c729809a8faf0b943eb4d458da6351277fc65f0d0a111ca7049438da21b7c36b89429ddb34a43e04ee38cc616326c5c665083e2b449cf86dd0bca5c146c594909d970e541938213079d3ace11182f29003123c400848c9d630e6ca154eab8a322582754c5790fa13a9627a922e9d37051c20d853e9d2b09cc1194e83881614ea740c4f90d1d39fe09196109cf31d4c0d34d698bc235a2739c6730d3d39b612389309cbb0bdc1434e1b883e4ee2709c66707260c74a4b432387261d341914de19bc2335433b8cd69bc319c43398cd28faf13ac30d87d69b9f5a0c0a292429b93026415e4dbd882e4e7a46fc67311bd363e2d2853a9af75ce468a4d1f85ea09d2677cd1d14ad336e1ae86d5065932ce2eb92969963013c0bd4c358a021a92601c2150d512ff69268d9715f717241d9477989ba1412023c04708061de404e4acbae4617da562c3fd0a5d2b0e437862c95235b9c0e743cb86361d341e5498788da261a535cc03181e0fec62249a789f222aa354c327079d001626e80048d4f1aa4353873c93431b7c1a38345267a4e7a4cdc4172e0d265e03896a89327068c0d481f50b29263e01d8045008e3a524c5cd152419261e25c85f317f925f601880352b8a36942164979959625d656183ff158925b602f8bbc92d7258c0f482b50562417a4b1c4b9096e45a2203c5f300f64e6c203483d907a13749cc495f83aa015c0e949558186033410b49538726198c9d0495181f2253602b80aa928f576c1af49439a2a113a447c88f27ea250c3238641198d250e9fa8ccf0bda4fd4b274939806a0aa249ac565287924c66c48604925f140434f4929996232ca493c51b16012496a6c953d1b124cf4ade49238af2522a490c74d0cc650b248ec6050c121b7c39c8362884310849ea491987220d9248ac5e12bad243e19f814506c124261cd81d292030e5c1258cf691fb135c26983e3242523ce54d850114d923c604a806f05ee534a477c09509e2482a475c72b0e720f1a473c73b07910c8e19183c691bf18dc34f422180de088246ec4f511552356375946e91a32bec1d448cd882a42f2464c6670c0d231e1cc8d7a91871e2c09748bd86d6152491848b987ea124469948b79a3e073a45ad65902f522be32385fa915707ec2e148a98e5a229e39584cc914b19a4b3c48a3ad7e1d02437c6df0da20dfa3cfc2f924211e761ca8d8e8eef03c4437476b9f6206c478543cb872a0f2a26fc4df01d212d42bf81950f3e1e743b58777092e002404e48a18e5a5a8a44dc1f32db522560798cee91270e44921488f9f462a4461a8c3a911b016c864488181d65a5243dc4c324ed0886110884090ef159c2b68bc690e711543a94309855a0c223fdc04108de1fea41ec4631079113603880df005e1132437c2df25e50b4626e845705a10dce115837304e921b62348e5c90cf13e42e1486589e247f2431c11d023e189242fc57d2425216e90984a90b42165a312c6210c521b8a30fc61f0c49214622b8cda909b189c0cbc4f7032d07de0fb81649093136c1ea84988d1b0bdc27b868c908f1a7440448438d3650c2420c7e91e0920f6077807687df13c41f748398b22485a41bc1ef09ea170a41ac4b1293520ce0a188ca9063198c190972e90533c6496f48278d160a22412c0eb040d20865e989e902562b0240dc5a909991fee07787fb1011205e9f68cc89027072402b81529017016c37386e91015204602f815290170f8cb8f4809896629aa225c6e70dd2008422547158e2a184430a8e368e2b37243078dbc8b8b4bf4282453180b65c5a21dce4d08c211ec67a436d802a10ea15cc3fb1c85098e2e0888901bd087e37c95d882af11b48d040f7804200d42164007843e055c32f80d1000e094c2e2400786da03dc003821f0e163994adf40f782ae0db413180d1019e1c5440482b9000e) (ReplayFast.packedGroup 6 0xdc5be8f4f19622e14aae89de915f052448c80610722490c970883b06861b5436d86e1130e22bc458840b1ae6159c5b948b18dd200dc798806d116215d40c04d7382920e4448c924310764b844578061132e08d4014840b160a1bd49ed870f16f618e46ca94f916f20854a8486850f3d32c61c881492486169cae3821103b207c465848af87ea08d44574d3987f622ba692ce9b2d06102cb124987868220ea440c665274d218e20c8573065a1cac3968e2c8f13169c2a1475f8da21b4c2b98dac8ca7460c8b6865521cd18a613a82f705d21aba310d14b225e13a4897903b22823f244408ec280a3189caa2805081cf1cc439486aa80a31e2413c827b01ce1d4c02887310e6a1ccc2668979009d014690684f509b2189c13d875325a201ac03f826b01ce023c01b86210c521e2413c805110c6261c0d6865302f243ec8d3857b10361c64027872d1211194e01b81052ae21dcc329902b0ebe448489e846d1a4a1a5c34e91069a4b30b42f990748ebf465c8829023237a472c8e391b501ea0b7c2bf81e509661d7a4c3c7530f12261a4fcc72f03a5261e13c8d3724ce355c334897985de0b3a4b5cbb30c8a2df2073c0e72419137eab48ccd2906335a0c7c09127a1039e135827b00fe189c3c4827900d6034490392d1031e05e43b9865301ce218c8158e0481cf05e40b9816d09ea13bc26c957109be039a329d1dd21c9137e0bc87732055039e267912101ce3dec7a68f7f1e223e047ba8f210d3a03d4236806503c60b7c04684b3100d039e07390231fc6261c80d40e781ce137c7d789871f35039e0438fd1220646f48df9089212201940f180e7056a586a26fd135036626943ba87cf0972194c1ea91c727ca422a0c7c62704f613bc968826b00fe481c27a80db04e21e240c7816902e21a0c0f881190ee614fc312902b1a7238f472a8e251a4a391c3298d72831f1e2427784cf0c4e09ec968826b00fe036c068826f04e21884314827900d6063c0bb80511f1a1dcc8cf91a122de40ac1d582291bde38944b58d24831f09ac903810509de189c96884f501a218a4ab8817f21f6469c8d487290e5e228443182d70452063c26f8f848ed725e456f83f915a9137e2678f591e3227e43b58fa51fba137a7d2d001130e3f824fcd0d3223e41cc8dc913289bf137c88e898720e1137e25a84df226e27e27c2cf011f0a3e9c7d48f911f4a3ee40d884dea35305fc31487190af5469e374822b23ba189287dc72b0e6e1c6487a857a831f41dc8a790fb1eb6450489c82df031d4686374902b1cad3d667aa8f590b963c9a8cfc7290e6a0f3a8b7c7350e6209e413d82d68f134404138827900aa12041f08789220245a4b8b920d02d205c406d816502321a0c392c53d0e4a1892880c4812ca11e2624096510902440413d80552e2e0f8413c806b22d227dc06880dd0196036c13580371f1a47748b7862502421e246fb516fa3ba3e34115967f02fe14f41d680c1042d45a62168429221319949d25101890209c4b28415788b6055a87fd1972352115c8de4f1d810e023478e500ba0723d640d8900aa1f3022c043808d1e8943d68ee8540a1db1114a8450e59f1a14fa5e4c5111791437e38f86e31e17148428f80368ed73ed47d88fc11e163f1c3b581dd09bd3f760aa81df1f72079c7ee50cd83da085a865c04303663962863c101077a0cba264c4c91aa13f668f08caf0abe32427dbc0cb018e170a7d9cfb303c6077c7ec4fb39f6607747db50c580ee360c01e8f00a1870e5c99050c1845249ec1bf50bf89e612a2423c0f508da211a85ec1f31a5d42ee39d80c1079e08543cf50b98966195a66fc6e919bd014603580512e1142d609981cea15f0dd468f41cba29e072c8535097a76e2a52421c4e1108542468df86992205423e0f58164a0ff073c0ec85a32d850b6e04582db25e500268a49075227a44ac00490a2918f1b8428d851d2c56231a83ec6d50dbe18b2834c4d327be13327fbc72f0e723fdc1cd8a1114521be443a8a26a0cf10546cc50638aea2332830c66d10f126662ba8998a0bf1bdcab04d438642350a47ec73b0e7223f26a1c72f1be11f0e6a187c32611417600e96f891931784464504f864237c280cc2eb29253e1e7c3882e9ffb006c012806b1ff9403e4c295e09ffb054c0c04ffb8486093401b4ff1a43620427ddcfc91f7617cc7df4fed87f213f42b5852f0ba606d42604fe9979a19dc5e74abb8e761ce49a086069387270c1018aba9fb749d46124fd5a0c228a27e2c1af07653e8e36a86cd0db61b849f34cffa59a0e240ac928b19fd3e7e08c81f69f2f1b7c36a86db0dc208bc17782f30c5930964c9859a984704740d4422b8dbe1b542ba844f184608acac24c23984615d42bb8071241a03447c68753241a13d44a880d10dc201c461284212d263e4e6e58c55ad7e309eb218744984b1d4c90684f512a215742198dcb0fca593460e8c512d7e56423f2c5ad0a221f92611cf970aea48343a984f512a20374ac1857718aa309c6128c230d5e0c841529136984b25446129425184531562ba8753241a13d403885772b0603447c68f971b96254406e86e119823e8c7c9842118aa13f47cf91b09f27330406e8f93055645ac32a90e49f471b848e184fd18aa10847c991809f3f195415590f49f2f15d4906875309ea254422795830aee1b7c36a87cd2d7e))) (q (ReplayFast.packedGroup 6 0x2c66e431b80160c6a06fc00b01bd00de005803691c7002c8ee48d58cd2235246bc7b129de38c245fc8ed163d22bea148c18913b50a452b4891a8522fea442c12b248d204e31185988fa750a460a46358cd2244a2d9c6eb067e262a130cb7116f906de0c3828b1ad905f611d8aca827319a405382d481ab2ca43218b2a81a7505460b40c58ac63052038d199231e15fc80b406f982258fc617406d80165922035c3ff176d00a60058e6c804f103c6c740258016052c09c400b80161f4c005871d0189006e1e98402801701bc03582850016094c0be400b80162214062832913560c74037806b050a08d4038801b004e264412d8391004a1574014891f01aa16cc4ab85090a56048c30b835f1cfa2672014c06d00d600a40bd812302922b144ab4029910a031419489ab03fe43ca012c1b700170314038806b0052006c6e5800b004a235c9ca96cf085a2524448402580162214062806f00d6006c01382608017372c44280d3018a01c4037806d00d6009400d8329030654c41de821102a6002c40993790c6a57bc488863d222d034e037806b01a5095e12b86672d39224644280c500de01ac1948285123608d412993db12152216037806b050d21a67488ec10b963af2430c6772bf5215e2cf8ddc90771b842a0458d8cce1632415d6bd23ad20561cd82ce902701c4035857510ad1eee2ba8a911af11ec61cd80a70cd20b5a2d9c57912dd035e05a807681ab15d40a4953081a7094c14240c58b6603540629429127d031606b80d3018a01b403585752a62060c0a1821681ab16cc06b80d500da01ac4ab8575102a060a2d9c5b301aa1eec3d8888500da01ac4158141102520ae06a85b30f764e8c1d947bb8f7615b43d8882b26fa1bb46e9482b9b0221a23d8c5b30f6201ac0368123102751d40bd47bb913a374a3d8d2c70b66035406b87b10696148c22a806d00d600944b7818303023ff40ff8813035a598c75f8f572ade1eea3d8c55d1b1a385c4b740d781ae0354a3e806d00d618a66e5818284cf053c1cc97050dc20d7a06bc0d701aa099a06bc0d528fa18d406b88910c5258dca9840d78f620fd4037806d1a8a034c06280d68f6316cc06a87b1102b07fc1d985b28f6351f4036806b278a060c3d888ff0a6e050c818820310291ec62ae94ce8c53048c0a492d510c1035e6ff821681ab4e0c06a817d01a60314036806b0af25ae477640d581aa034c1d5863501ae01c4037890b2cda18a488b40d780e201bc06b863512361d2488b87190e0618a6b80891081af1a5406b8635122218dc88b40d781ae0354038806f0e064e422d9c8e30b6246ac41542b980be5792115c6e90a460e4441d891911ae290c128924321861b8436d86d50dbe0d0c11a855d0aea15dc15c962b1e6208ac036806f018a034c45f817b015234bc0ff8629115e247c4c8896f0ba617442fd845708de16cc2d68e8b1cde1ec473448af80de18a4387889d8de61bd444e4629850e18c4194888e8573235c2bb85750722490c4c382b90c522cbc4578cb10c86192468e8c14996332c468e8ca09963191c68e8c1a915f0ae41c889872486235c2bb85750c522cbc4578cb10c8a34746574cb191ae15dc2ba8b83965653d460e4b2f91ae0e4492183291b2a53e410681792b2a0a1a457c8af2186235c2bb891904a220ec3708f4f196215d469242b9a1862464128883b0dc23d3c65888d70aee15d411a8391248622bc5978b830572349662e8ca3151e30bc50e955d07ea15042cf9249196d0ae641d86e11e9e246412890c31962235c2bb857519e228445418c1d057231425c1c6b70bee2d743808ca2965f246412890c310761b847a78cb111ae15d41c8924317061bcc37a8b49163e2cbc51c89cf057313f415c4b83aa86235a5bfc215079d18a64478629065236540bc828696df37848c14a438722052475648d7872205249219531264e052448c883b0dc214fc030853d0b4a35e41a18de5115e1b5498f8391130e349401b841311ae0e4448c92430daa1cdc3968061132e494c36f83312186290c3158b6e94871b7c36a8a4304ee18c43444a4394861cb493280c096df223c8a385710ace556c5b78a57182e58f460d4b6f985649b452d4a438e5a037417690ba85e30bc47d149dd81ba0eb246bc7370722490c46b8d9529f2375c106893785f20eb246bd0c326721b5448c8235068606a4030899707ea1b7c1c8924311ae223c318827704f203040fb818091af235c2fd8c2f143a32dc54784fd031a3c7a46bc5fb18b922be41d86d5263e1b840a48919115e4ebcb8293d52186094c12880b111ae2e9c5be8b8513be29141fd84fd01323db246bc1491232094c861883b0dc222bc2a0859f0a7e15749ea9705275e0e4411a88d7126e2dbc4ee8b7716e6190c2d68b7b0ba207fc6ca49dd8c8e13f44ee8b911486474c72185ad1c3d2dbe5b78647170124de11a86e1275e05249ea853f0aba094c5bf86e10a7e157449b8b7291af2dd45cb864711ad2dfe46b89371721235e49b8d3916fd22c64588b6f0a022dea458c4fd0a062e0a457c1492186052448c80610722490c970883b0daa0d0c36d86e1130e22bc46b80370c6a22c246bc149123201841fa883b0dc2102c7a78413170232c45218b7709fa390c4ee48af8292246403083f50722490c970883b0daa4c7c1a186e1130e22bc52288d71a4a) (q (ReplayFast.packedGroup 6 0x1224144836f06ee16041104a35946a003a311cba3001e1d34194924523aa1bbc51a839f06361ad427c84f30e6e188c2cc8b7e946b0ca451a4ba3aa06003a5c1c6ef16ff2c2c37786471cdd2c2ea4287448417082c1ca85a3033a257c05696f28d5b1d3447586ac86371d34003831b01be1c5c5bf4a6590ae5ba447a4a358e9a1c5c1e34a2f984a04442cd49bf80b6076238bc7390e2d1ac60b7838283331ce4358415183325cac30f413d82a204f23ffc5c303ea166a2ffc99d027e05ea1bdc7370e5a1ab21b9c37b0a81014e0078373065220748ce805304e21c1c003834714ca47540408cb1073e28d406f43738ffe17fc1b99429158e191c57447ff937e58a41388707000e0d1c0418b0b0ffd26feb1485ff001e1c1c1388007068e2994041970b103a0a1417d8957145e49342d883b5040626fa2adc43302aa156a2ffc34b0bfe1ffc5c186471cd91ffe007870704e2020c40e82850642365c37788770ace55845ea85190ffd2e0e68e8bd68bff1c2c2ff8d970aba40ac4938d790ae250a4561d23313d917fe04185fe94cb09c4383800706fe5d0c1be907d09ee058c34380df017a020440e437384e21c1c1a3800706e528be3838007253a0ea40b1838302f604fc4b748d183f6037a1b9c6eb067e243c1bf83831962058c60f42b7822206a2007c2b70c72190c0079429194d0ac6003826d04d20dcc01b840b0562122a437c4f905da037a113c0170911003e15b86430c8e374c0078707000e09c4b148083068e2074142886f12ae357411391f3065e031c4688ac30dd215d40c28d990a660dea468c8d11bed089eb1480070e0e09c41a38083050a35744ab8a2f0dbe089c532844709112b0e15b8643158631c4a0c8aee95870adc321870b1fb236023ddd42915dd003e15b8643001e50a4507400f8e0e09c41a380072c52020c1428d5d103a21bc00793f3065e47cc0638ac302861eea007c70704e20d1c003962901060a144ab800e95870adc38586431fb2365a557c083000e0d1c1428841006e298668a848a827b04f401b4a4188163562437c70705d60bb45614347868e43523e9c083028615d4b8942b794820adc05c87d30c7a192415b8d970ace32740078c148fff1ba438f952b0ffd003e1388707072a0844041881d050a0c7451786dd0dae1b7c36485e910de0e0c3ff800f02c204fc83f4a2f8106207418b827117f11f4e31e8a5904e20adc3e996731b2e15742b685671af231aa3e9c649056e1f4c13880072c52020c40e8285142a0bac94e9303065e4fcc85a8d5c9413159c65042b79412298455782b7145e4bdc6164a2f856e2e940418b82856f19243e982710e0e001cb148dcf056e2e8c338959317210ade138808319fe20741428aed05f60c7411a82b7145d2dd60038083121e2dd26e7c33f11262b24087838299ff0cd4138870701062074142831d062e08d41a9812b17f21b7436b86c90ffe3a6c5128a73052632025fcc7070c5a2fe4b604c1f91a25b0468a8b0097f3111c3474b8384e2332c40e828505f60c7411a82b715192dd658e8161006d2c7613482450509243e128890e9617255c1424ac992ae42b2557d429153b48cc5eb4a61948218f452cd42919392906a148ca093df0e9c6ee87d2937b1cdc29d49b1abd22fe24a9c671125d22f61fa85638a02390a1b5d7110f61098661c92db14c103565c180c581aa2c2c54e80c504c20dac2b18dcf255208ac56494e5124229622b1d48d1b9e307a1b5cb7704562abca728a4112a62dd437a956084c303547348b0b153a03144f7822b137a2484a7289b0818b2a7458e8261018a0cec37a836b117a301a1b5c56306761bd41b583691ed633fa58ed1df15392c161c894f8953b03545858b23160a2c741158a9d12423972585ce691616365c8e786f518130ecc2e48744961727249198b0a818b03146044e699c7a39a437a91df0aba050c6f28e6f8e8a1f362d787cc9cd339a471e4e6da8522ee2734d02b23bd38f6a148b1e963b2c74a0a8b1e9b9f48c42d58dcf2599035606a8b829b9f061c47a40d59c7a377471e8dcf01a9231e463853c81ab477c06a8b22845f08bc1544acd959a539452e4e5da5a628ca72ac6e92451394ea148ac69c8f50a460b422b829208aa71ed6eb0e2138c610193b30d3a0eda18fc311063e037a716c0c923e935360778d4c9c3f076402d82c89c0b381470f84b509663d4270fd11d09723d4a702cf55226612dc88f4def9256137a6eec6431ba750a460d4dcf8ace30526d6c185030208240b24139873604e26d2c8e304d656126c7c2ed1cb9249e36e89269b1b07ccad6415d864e0572005c00b21e9063e005818e9b17002c86f4d8980163c2a6b9c00b21c90dee005837a918f002c4634d5d80163fea6acc00b1f193516005900e9a73002c7294d258016373a66ec00b1b1502f600580bc9263002c49849a180162682477c00b11dd25f6005897c9963002c9f443cb80160f2a446c00b111921060058840853f002c14f479f80161e7a608c00b2d592dc60058d8884c7002c1314b2f801648020aec00b02b92a4600593889487002cad049ab80165a0a492c00b12492676005946a9323002c864498b801659fa4c3c00b2d3125de005934492df002cb494957801658aa49fc00b1b49247e005933c9237002c9a94913801625da488c00b1ab9242e0058d5891ff) (ReplayFast.packedGroup 6 0x6408180c4803337740dd801916423df200cc55b115e156c3208649066637747be865f15a215a4378852323be0d44982855d0246042c2838f3b0fbe379429e853f046a0124256872d07ea4ce497d85e520d643e4448889d046e006425f94068033125424980192852145a324c00f0ab638f2320ca3d1ef915a62ad8ddd0376003c5928c3114ba27c419989ef0cbe15a45ff86410aba0d440918de5184235cc24a83f5299119062ad81bb001e477c5924569801e06ec2ad8a3d13dd156e32086490376003c25e8b610dea1c4c2b48ca686e7107c1b944bd9bba12f42d381bb000e156c32f8ad1109a3374566855d2a7a262a566c5a7109a2b44320800f000e54f401b813b1ade002c1fa91df16be2cccacd8b52897b377425e81bb159a2c8659086630642350c9d6824f1cba0b5a590c663083e4eb2566c6410c8e003ca3f8b56897b15c46ee855b0376477c25e4a3d8cbe2e8c6ee44bd8cbe2b44320800f000e27545af8a3d261e54f401b813717462ccc27e80991c8612f41fa849510ae2d4a2adc1bb0c8e19042ad49ef964a2b3461449c9a3be2d824bbc9f10c7a27ca3c4cead0c7a2de2212c00f164a18f459441bb83763f5c7be41bba5ee37747c089ef037610941298976884b4bdc0078ddd0376169c7c089ef0bc25bac72987130aba4734a9681430a361e242128da48377272497b8f811bba003c4f7958103761bd4389855d029237943e6924c92ef001c4bb95709467477c2b38c1a9393272437a871314664bdc11a8f7e94674bdc6ee8f8113de1784ab893a5084a104c39b95b51b4a54b24e4cddd25ee003c7c089ef2b0206ee5938a331652272458d80990a0235947218491092a0fd459088570a32167c2cd8123030e06ea7c0cf7d2b96094c97b8ddd1efa5604ae5823527720fd438581031efe003c5938a3313922c6c37794c9299a19543a14f7f8fbe394a7bed2f71eeb003c38580c495f72bec9184f6d8d0a1aba66fc66919bd369600386d31b493dae12996569eb350a45a64f5784a65ac27a9d6a11d7a11a48944f4d83ea170a798cb152466274a790c22507593c7e12991089e332b5c5bf4f1182565414a044f0b8a5214bc284812b1545316e1fc8c5a8d0f0e94b19820d075a1a1ca814ba5a5b62e9277fd1df16b53be6658862c9d7f05d41e44ead975619045bd4e9b8c8218f452f4e8b81960cba714c2ed050126266a189889ba70bb41434dcb8822558a6a2c05900ba07624dec5e126f20f84ac246f3800e26f46e5853a807308d44de400f8de6003c4068d450c9218f4379800f0072104c9a18c170c9238a201cc00f00721bcc6a2863d0c92374c60b8e29a7de21e26e9c6e7000e1c1c2f082712b1a249c58092230c024de47998d31044a209c01184490e6e037c00582ed02ee20721b9c5a70cca2204b83813b06e53516379800f101a35126e5c51b0a3a2dfa6bfc0830aea123a6a2c0391a8a190461b86772b26306a6a2c0391a8a329ca7e8c329a8b1bcc01c800f0bc2372c49386ef1602104c6bf922297f304d45b846f3a8e22fe431e86f3190e19c431e959318d91bce3248039001e1c1c2f082712b1a372c9bc866d044a2c04603875309ee0f841f586f31a89372eac6870704e24de427b96fb000e49ac1bf4d458c021cdc2e185950f9a1d02492c73912492fe601c95ec96ff09541238036937b181430486dd13792abe921873b001526863338d44909b007c2128dd306e72b4437380070c021b7436b86d106e518a609d9704807300e40078e290cbe001c492808302c204cc6e58180878b3df477c8fd3078a408201cce29001e197c003892502c2020ca0b80390c522fe45bf40399c52003c32f8007124a007ca9e884d13421b9c9a687072b96178477f82711b1638b49b2937908fe00e45574e6d8832563a734c4190aea35ca72ecd5101f6521a5bfcb7f0d5d0e861d0816306f92e1e2b38b8680731c8401c8df09c5b120413c93789b7b044c0c0484d8cbe001c4928dbd0bc61b444cd808328020d1c13b884d0d5d38a6007865f2a7a1c2c0818007282e3774568930f11c635644b7803702c204846e5817f030202047fc4ddd8e1656fa3fcc1f30ff12dfe716936916fe1a4a6b9cad1000e180436e85e51ae5374e00386090c0635e62128b70983f001c60f4cff883e38a484a4c1f806e2dc4208939e97f3197cb32832b21992e8e0038ad1083e220430085e51ab12e0e0658b7f81b6085a52cc3210cc61ad22adc55b1851290699c804f015e02c424496170046065a51ad339009e123a069c0d31815156ea7e8c9c8637005caa042b1a6e21c4a110c5670ada31b2029c5751bca29043c0400f8ab6014c32082b10442003c18d81431b2e15742b38de5182a16eca428083222a5c2cb35818486370c6c1588d9724664dc218dc55b00a61bc432082b104422eec2ba8bd70ace0c6a2adc2b100a651cca5e40538562014c52c431b8b62020ca1181ff0306156c91742b184420c6c31c80531b2e0e7c041830f0aba003cb8586390442014c2b3856d18da1ba49198a0b0286563c1588960873f159c5ec42b18302061420d86d30dc21474158966b06fd0c6e02986390c8e391a110cba3001e088451a839f07420c6c27c84f312a22e0c27b86238aea48ba1b7c3952a3d08865d1800f000e188c51a839f07420c6c27b8329129e020c92a972b050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52f44e445438ab6100201cc4190072150a2c3c567167113ee141800f09f6161c55544fb8506003c27d8641a3c2477a31cc00f16b618e45b04039a3be0ccc2ae8039069d14fe00786410c92273c29f89d68c9315b43144641968214fc59c46299e1604ac78883f51b6608d4ab88b4a8b0f4a4457144fb89f62d0a2add1df0aba156a2b4ca091dfd156ea9f88cc8a87159c5a6453f8ce2564a24dc49b0c72282228bc643001e1c4c37a8b151c62274a27dd41913b112fe141841b1b2d12f620c8db48937159c653410f830a043c0c1441ba3c2190ca3943f7883257221cfc57520cd0ce62ba853d0aea3a0c6ac431b891a123c222842e8507034c1908338842725e414141e997122cf464092db14e5034e00c81e901a6106c32f80070b4e5b2420c884d0dba18a45b840d383d20c6c0698d9704261bbc00c8eab07ee2c2c31c8afb073d0fde00785672ac22d1a109c0190636365c2ae9067042607a218dc1e9001e006418d965704a2034c25f8083000e00941e580ad07ee0824359834306821bbc00387450b561d0c33686af017a110c27d899109110fde04181412ced0f2e33084091036304c90b8488863707a406986ef248a365c0078743063618e433b861109362d6218dc42515f60fda0f4c019083607a432f8e6883d3006406984bf08360f2c12b83cb0a2e12f4069841b1b2e0f2c28b8afb17d60064069831b157a07a44f2451781a6003c28b86391e61145e5fe8b16897f4da4b0b431b8cc2169420a831b2a7512f692d86770c22126eadc8aec892715b457044258ada2cfa20dcd970796034c377874318120fde2b68fe88797034c00c800f01060ede1948289050e1a2c17b82f50d590af685e81f30563232c1af4125829e231a069c019024a365c2ae80d3001e020c0a182bc8427003c003821305610eb60a7839904ce0d7c20d840b130d0bfe0a18575057b258428e8dac85630e542d3958f02860844148d27703b1052e32f86e70f3900960a58251048a0092092c2910249052e1cc8d1306ca052c4c34025873200944c3835e8523491406942138192031c0658213075a0f2a0a8c409088a1222092c00f05221bbc1d894e90e85034e5fe812501a60064007829102a20a44195825685230a4437a88770e250a46a388b0e82a3001c0419311029215d412b8287048a09440c086af018e032c47181650232054212bc083029215d40c2818103d6085a094c1491dc904960698019072258cc58281ed06521d34003808318060a1c1378f6d01bd034e007801901a6516c9dc83f52b9608d422a860b0d2a17b432587f707be04a45768257024a1bd4b4087130ada109212bca9f137628ac37794c9299a125424987bd0e8504a600c80d32b9608d4b40800f02521f7c4e69415139d04a6092801901a6572c11a96810fbe08d400793bb05210496a0b80d381a604a409286f50e2650a457d8ab68253034c09286f506520bfa092c00f28522a8a069c12501a61bd4158812501a65394a1489b481a7049412b80d3001e272c4e989d7135e08eca88855d12560fd43c089d12582273a092c2bd04ae034c1db83330c161a5400c845503d2192c3fb91df06a21574091812502520d3c6f283f7043656e21fbc3330dea3cec00c808327022fb44748bc117c21d5424a85af0a2a160a0f4d4e503d25394199801923be0d442ae8123069e37942f9849b149a292c24a950f0b0d0ede00c832926320af61fb800f057a48cc58a42bd801e0af4a148a38857b003c069825707ee08ec8ed8355069e157438681230d7e17e41fa8543057a0bec973837a857b0af46e481b5076e2c32200d42916910fde19483398dde0bfa12bd47104ae28b4576800f15424b6c55842ffa9f61d0a12bd471001e095c4e68a0129ca26ca148d233161d095ea3880d30c161a5400c8455001e095c3258c4114e62cf43d080990666365c3b783510aba04a451a807b097d095ea3880d30032003c25e82910fbe126c12b42918672115451b8b2d161e2d0444c8897047602646fe82bd23b60bfc49582910aba10041fb8a351e5612fe0418e66897b51c4069801906524c4c3ef800f146e2cb45a094cd05262c1a0ddc3292621034e00c81bb01a5095e523823b179506ee33085a5082a54ec26b92670912266490b40d3929e034c0dd86f50e26095c212449b81064e02212cafb1569095e06981bb0032253c8ef8083270221da0ddc019001e28dc59e8b41154208ec2ec8d970aba53dc2fc40d381a60fd42b695c281a7034c00c81bb24ce58dc24740d3801e034c12b89bb13a6275c77389ae84af034c007825707ea5064576892b154d095e00c800f0376499c247855d2952360455140d3801e034c51d8a2b135e17cca5b40d3801e034c4dd823b13a5034e00780d30ada3c2a0ddc661099e135c2d092171095034e00785f328322a9a00cc70b0376006424d888f04ae06ec24d80190e16223c7b5849b01a618f474d849b0ab606ec61b842525b61e22069c1bb0ab6126c4bb870b111e00646198c3114ba034c5ff82530a0255d47218491092a0fd461085bf2bd6247439b86dd145d034e2ad849b03760064385888f04a65c1c20f80d284af0e5c12b449b8032126c00380c4893712f47ba42379062092c190849a818b094c97d86df152100662ad81bb00321094723863d1465006600c855b1ca500662ad800f0e16) (ReplayFast.packedGroup 6 0x35f435480a8881f14dc200c40f080127968a191330caa434a4eec5532261275e761914108c644ba4eac6df07e5273e9728a9293932e241498a72936b223c8a74867852629da310c621205615ec4da89c9183a19c42d89149228a089443349c9936a15ec8158503227926d661d8caf126a32424a3c4fd18cd188638e874b29da4cac34486210aba27244a38671229a450c28185b113d9251e50785b113691886995874b0722273c4a389c90d121d2c1c882bd1396114495886d5242a0d7c0ba817702d60f3c161862120163d4c9f7968e939f27243a5839125621b5490a835f02ea05dc0b58ebf079e0af44e582c308a218848058f530b62306a4e6cb2916f64b6c52f49cb81ba366a4e4c74b072226ec4a3cebf128d26ee0fd89dd115526d64f98a0f14424ddc50149b3a76e321a4d7d247191d266661c945d191d262e4c58c190abe30324c5d41121d5261e68e8c1892fb43bc322863f198925e60b992ae92ef347465546ad9ea61ab249fc3fd124b4ff42fa491d97f652744f549199a3a3272192d2c31f8a2a5a18ac32501560c52466c57b2145231e04183ca856334bc158406b87f601aa211c3430682181c2088423006d0a0eaf88282917b020caac440188020d7a0a6c14d02762dc245ac84f13222292192c66301920c947d182ce915f2d0c9db8b3e90c30a4c430489d967e417c59d489999964edc6624897990e310c6d08c0c912b0ba413a48918cbe16fa43bc41f2e0d10063708400909b03a486548438d9a3e5a008c0e300211bd601686f4800b03ac002483d8f7624fa115c39104550eb62b783ac8fef0bac86347bd8b423e22378c0cb0de11eee2f18dca8f3b022478e437186e23e7a3c4c51b1e9d1c960318f2a880f00fc203471385be210a386c46310791bd6010897c8de7078444a40bb85ca02ea346c68d2d2d1bc60688b2e8d5b4494897845722811a362b88a548d170504110422b9eae08aa343c3f92b9e4e1c649468392ce430c125831d06160bbc178827f02e601e2325c26f062209fa051c66901463fd231ec3fb18850b5e16b863d05a9190609c87b10c7b0c44155463984de0c4414046298c4a1222311c05f085d161e06d8a648ab70cbc144453f87221a1ca7c451d8dc2147428d895706c1145e375896d2c3e2ef227dc53f1685127e0b4827e8927094402f836488431b847a78400824b15bc092413d827a255c1b24401868204f4210898685072f245e3406d930e01b212bc49f2b5d08f600c83a6844310942d485168073050c2d389088033003c00c822109f6365a00cc23d003239b47348257007108f6007823d0c861004110c6f50e260a0c00c84930072563c1fa82212bf23aac11e86430ace327c62595a71925124e37a8713050600640a49063044208f43218007075a430c2499370883719c443c42838506477c110841a884b0e5410888b48443156c00c82212cea1cdc20c84248417031c105455b84423f5c8ef8a6f0ada2e1c96d94c48a2f08441ca967702f602b40f88c030e5a571a110c0190a2e00e411084190b4e1096b1b86f2844308f431e822084af15d40a487371b9908f6141800f1eb208f42ad82570dea0a0c00c842512c2141c3dd833323be282436185f1069d08f62ad82570506006400383ad0479156e00c82571cda1096141864084af006400780390dd6156c2c384250aea0524115808304ae4cec0c280c702021a0c0b28287245e0d0c39245878ab600e400c800f0106161c2ba81490456095c0c280c902021ee22c3c55b05064a44b87406d935600c4036455b800e006428a80388a871cac39782ce8a7f323453a92db1715145e00c80070a2b094c28a836106ba04d449245158dbe0d041a1891f2bd512fe1638e388937060c08781f6884b0a0caf6441784a2051448c405387ea52da01cc019082e203402984170072190c00c8d7f0c462ba420a949b0ace2b5497185ab0b5a25445794053882e0064406800f0032105c01c86430a8600e4321842526e2109400c80390c86014c249c5670aba366453d88bd1895014e212855d0032105c01c86430ace124c00380531b32327c6258c9307ea569a249c0390c862a72212c00f0032105c01c8643281e145c212831d064e02bc8ef8a3b1662026428085751ef5109632182830032003c8ef8b310a0215d4311808321221a341434417807218f40078417084a2aa437a84930e25109601c84170c860064007849b28b6109224dc4bf1b2e00e428a8018884b51b456f44178072190c31e80190e16109429f849b0dea1c4c2ae8d61082e366229fc4250032516c25f4425807218f400784bf0a7e1094110c6f504421c4a212cb3f13aa1094314453f897e00e400c849b23be14567eb85670ada157453789ff187a22f46cc44fb8ada161a24dc039097e18f429f423d8836477a01cc019047a13ec20c80390506126c00c40398072006411e84fb083215a42ad4039847a13ec00c84192ae208d4141800f0072476a24dc45523b2366211ec2830f7608f414186390936477a11ec019097e08f420a85148ad315746cc45159afe0062029c31d00a6090c988423d897e15a432591df0aba0ccc37a92d50fbe08f411c85f10d86159c091810b1bca0ccc37a860b050632ac6278c99092a14546b1928106d20b8c6a5464b8506003c7ac45698506003c2b446498cca33fa2adc00f0506)) (q (ReplayFast.packedGroup 6 0x446229fc5f70c8a29ac2fc448ba22e297488a441781ba3a2a035cbbb176a01ac2fc40c781b2031c19743c5865e5c721c8d5210a550ddeb218875184e07262d88cac813f0ffc632407981a6020c1c8807919ee490c19f9397026a027c38f823d078a0724003831306523654a7c828702ea0ddc53043139bc208ae8328742839301e405c8901082e0e4467b8245248604d404f83c7078a034c9cb823d04561c7c11a833f0fce020c1898de103910f1e3de85a1111200da0e4c1c914cd0f1619f80d304e258a41e38b7529e50c4e1948d95062653e204fc39100f2490c09a80d3272e0cfc05c8cf712020d9c1158083035216ec11e96bf0db2122c4a783291b2a53e45198a41050e05d40b38377013e0f12245c07901a64e5c11e84170722122c003806d2c52126e6f0967a891701e49cb823d2d7e16ec1e386891bc245321e3c0d3272e0cfc1c8924304561c1c13896291b9e0e0c548816b228d0c4e143817506ee451c04fca9114c101e603c853f013e1c74184c23d1bc20b36b21874283931a7c06088f3174e33247388ccc81833e0c2fd93f71b0e0ffc6434079882e0e44993806d01a6020c04f8a3500f21ef428a822b063501e629f80d3013e1c7411593270a2a020c51a8417072201b403c8235049607240608a5513e228b452f8f8281830064377870f1fb251cc06086bf0bed0726222823d091627c4a9a8a2c80f3027c20b8391264e01b401a80d301060af403c8d1f04fe0efc1de849a80f348541c88365082e4c9c036803506120c7434182cd0626072403c430981a6020c29f841707224c9c036809f242a0af4198871d0456145451a83090032299452a43098b761a241848fd901825afc6f09180818351cc3778a6f2c4e030471d83db2882142c6dd43098b761a249a88a8c857b111424640c1a84a4e3c2b68c86813f105c1c8932700da00d40698083153e362454e824b0d16027c4dd82bd1546167204fc53f01a615e49938515153a092c3458417072201b454f87bd0aba365c52a80351b1200cc1e38de1013e0bec35086a30a02315a04fc07901820c2404f8a7a878f034c125868b264e105c1c8806d006a362429f84450bce28241af86d521da0f1c73e95af1a62089447884f90e5a204a504c1751d7e01e4396831704ee28bc1f18a08953b4c9c20b839100da00d454f8d8901a614fc0418365242a595c54e80831d7e1cb45178aa387d22a861f18488953f034c2bc8f928d17105c06980830d152a764e596fb21da347c1424a5d94ba581a548cf0712b2157c4b9453f81a6020c29f83b693e731f49628c46878f1b7c36a84450c5639f44f98277078d2a36b5f8de12391298612280d30dd62b244208a6094f757cc2cb4a6798ce333c66a8cb31921227644e900918ed0f0e39683c32de529965168a5f8c6e190c5118b63197a4aa45d64a5d87b618dca4242cd8e560b3252aca9b19ae2ecc96d8b66949b30c49db8c3694972e045988c5925b6299a51cca8d14722d6a51ecc5b190528ee64083f918b127364e68c3694732e946654a2d943a32dc5d392a916b927c65168b6493332ca42808b1a8b67109c2d9470d80761c32449c57f1de1145e449851708fa11c423b8eda8c432664310845d08de457a4ccd1531d8e118c8a848938a2e224c239846b1ded224e7708479232915be019842c81a715bc4cc80d3147605042b780d30722224c1b2835f04fa0d0c108807903ee05fa2b7c0d314721d2c4f8440f8ade103c1334a39947228ee115857a880315bc0a78400824b27fc0928426947328d40694a37854e08ca51ac1412e25145e28b8a3508da11bc77d4a359de611d48de4a219876140460249ff8b4e16a421349f1842205044f846219d92115c76640d38456034a178c6211d310b3647583cf03920bc416649ef8ea61ab24c5d447283d25e64bc86110c2a44c24bcd09d0c1e42a24a4c0ef266924de2818c672cc23242310d09d0c1b118c85045b38d5a035228bd197232211ec76e435980be10b2069c6210722034c510874d072209f44bc83cf078e490c10689370d5d034e310860d0c42262c09a874d072201741ac926112ce53e4b198329180609140ff820d02ea0a1c2298d29205628cc4f78377228e16cc28b80d3129227fa519c39129f20ca414382f52c6608343a68c03026a2074993895701be112434294de93171d341c8835f0daa48f44f8820d0af6262a4f8c39113e20f22510c36502e636524c5d243146525de4e5845085c30b8417290e88c4325dc4cc86210722262c2bd8417146e42b490a8365264e05cc0368a352d3a1cac1e483cf05d609ec6ee8a21228e335c61c863f19a528d63108977131626642bd8a34946f18844bb899904a637746668cad191e508461c49af991e0fe4632499987221c7495881770daa0d7a4bed45f133125de3108391131625dc4be8365024608f44d7497d8c42262c4bb857b04a628d24bbc62107221d2c958932b272e5abc36a835d048a27bc17d898712fa25da4d7c9af195928d626f914694674dec0c0449b89360f22516ca2717624aa46604a2b8a5e323a208c6650822379a310c23d0c41288683e8e7d08921a3a504c5e70c66515c1f94a018e0e0dfa4ffd423183916ce19f86eb0b66345490349f385f23c824f8c35f06e205ea4f7c2871a3e0f1a4f6c63f0c8a2d5c54492db1741275e7a989d68d53) (q (ReplayFast.packedGroup 6 0x2a7c7ae8c63152a0264511452b925627c2287c23d010e0e941a5835d20f60cc42f88045056608743418853147e08fc37d87a90d86143c3a8437b93663232174c00713521a3c32941e9999e4edc6644151847a0cea09ecdef0bf5027ea90852c80d701e409e809f2d5e0ac403581510fa248f4330855d0d9e1b5437687031c120d7c1ae85a1024608d417481e90a5649f4a4a42e98d6e39ba0a8c079013e0ac4b5782e90ee60544409813d013e5abc0a88a3900f20d94158806b05d21dcc34483a506f609144e4850303d215ac8be85cf0b5e24a20a8c36500f2027c158806b2d5e0ba43b9837b046a09140a8436584a248b2174c13d013e01e4158806b05d25abc3438365102730a49378c2a86cb027cb578687147201e4158806b0aba0d9412282511392140ca4285ce8d0f04f404f8079056201ac17496af06ca08d4122825102a327240a84365813e01e409e82b100d60ba41b2835d0c7b05dc1a0831a85d35abc38193070e561cb47c782e9048a09444d589c90bce095c45487eb289634c483442578bce485c12b42e980f20d941ae814502ee1b7c14482852a960ba419780cb2b5e265c26b42b1810655f42bc87d10d161f045c1880080d7027cb57813d00f20e9421382b1046a53ac03587d10ee61a2429f8a3903d2292cb308501131645da29fc689084e14fc4c58a4d1ed2456c9408f83096e29ac31b8bfe8a7f14fcafb85d9143e225c7f68c5e80d7027cb57863d247a1bb4035868719e23052343c079013e5abc035863d247a1b541af81770e061b4c3a4855d027a109c1d288130d0d01ae04f863d247a1b541af81770e06157415882352d5e04f403c8895130e1764035891d27f249bc605489580f25abc91e87030daa0d7c09186d30e9208d421383a50d6e204e3108753240a555451746b7abee204c44e83fd0bf118f604f855d056208d4b57813d00f21adc31e8a39276e246231ec689084e0e9431e898b149a45dc8ad85d92172247403546b7813e5abc35b889518562c8c5bb92db14b5225603c83a5027a027cb5782b10aba1adc51c93070e5a1c0c1288245112a001c4d5803311ee1a1e0f486871495225628191748d6f027c983872d0e0601e409e96af056208d42ae8251048a109c1d2863d0d6e001c4d58033112a23de47b851f184923de2f3949b094a56ba44ac5bb0f9a45cc91889988d6f45648ba8f832a3a26c231ec53f0d7a176431e86450bde14a427d463d8bf624fc31e42b1813e0d7436a871b06ba0d041b2817705620c6e144889505090ac61b28177013e15741ae86d5247a01e437586e10db608bc09196af027a0e949838289050a1cb406382e9056229ec19780cb1a620a6c35b8a390636140c88846b78b761adc47b89870f9a4ad247bc6450ca645fc49f8c790b5a31ba35bc4fb14d614ba1bdc35d0daa1c6a18dc7cd24622c8a0a8c5f70d6e282204fc151048a094404f823d1392315204fc8f7027a0544129825106f608f419d8083046a0b34b21874506361c3c2eb86770bf2027c6474377847a0ddc52a437b82a2094c09e823d067623dc12882350aba315416689f10ce224ac7c1867714aa001c9f6837b00d927c6b228c8e86f71114017824504a2362403c82cd2c8619b43a2863321da16ac13b835f06f6048c2cb818714c21b042958d1d18e50cee5d38b5d199a0cec53248f782a209441298245046a04f406a823d11ee26bc4e4c3c70f7a00ac4d549af93e228b49928b45201231f247bc151048a0aa411e8079027a094c06a83a5084e299c8158411a2aa1044871482d884e140c8a990e1082326bc54f8aa313910af6213857122aa45c49da85031479054603c813d074a0d941ae8135028a0d04546841101060af414482850632568c13a823d105a0f1c0a8922f13e226ac90392130542297a416c35d0682020c1428289063209d436f92fb06ca051418d42bd86ca2a342088a9d00f204f41d2823d14aa0af441681b911ed2a76aa59310857b0d74198868306820aa4041845506ca05140918a9d154e0af454889aa954f3784344908721d23da41599096953b420c7b28ecf21c614bc295804501c608741eb850f0e491046546835d06821b7c1988365028a04d40918079027a0e9420892fb01aa08f41548683153a0f1c4f88a650ad62b1254ec42701622a8c83d8f5d22aa2a7486d4aa387f20ff462e4a9f87f60ff46234411951a0d741a0833106ca051409a813d00f20e9411e8aa314aa0aa41308a9f078e3c7c20889f11bc21a244d590e91d5e2152130cb2b04c22df2551c079074a035452a82a90d062a7c1e389f123fe28b254fc0b10a0642048b88f6321c22a76159868c951b0d741988365024604f42ae823d0d06491c537cb952da62a0a533c13d0af529965d3926d151d1a0e3418a7694c30e2c4ef90f116d9297e0038652865b140c510413d80f20e940a496b106be091437086d5068608f41968a33027a1e2451a94eb18462906b5f85bb20223eb47b381b31422523c50c432d8aee14f4396832c946b1e242cf8c25094a2432519c9551f0d15b611e86890ad9216e2cb859d0e6e52bc42d4a098e8a17dc2eb83da90271af42eb852b113917de2fb8a5d0e8a48c437c8812891716ec24548138dee2d2a3f3c2791cf91c3e2d88ca88db3115c8ac46a188c2116c8a9468b81b2031c3dc4683991e49b45c6456d9bc2) (ReplayFast.packedGroup 6 0x3b448ab86970ff5124e249835c818301e411e826704ae0e948ac916d23063784292871b0daa344c11a80c08a4b120c18d9175046a12cc9fb44938daa0c6c241871a854305040a783ed07c257ac035826700f2095c1f58035024a5cd411fc3a505520a844c5823f22ee168c2cd8999030e4b3445842a18542124c51c863f13da3312249c6450c76318453584fd22a50a868ac91830ca628eca8e94488283053c1f683e12bd601ac133812500f20e94222823d02820354815857b0541050622483ed004600bc98387030e5a18b413797350282595c4ce95c704f2549a150c93722e1053e03582a1061210040a782a10af20c22150c14f00d60494174414f80d63dac0358079074a37dc15083e50dd627fc213814f218619ac39e96050e9d0a86150806b0d66116637089d4847f0e944c5845922ee456c874823f056e547425996ff14a50a861f1884b05410fc68ad85f3210d0bce8c19165210a14d485842a1824a0fc4150944b2d5e01ac1f1826700f212441d282f308b30e944c5823f056e4a048ad83ff1801103e38f937e854301ac1f183f1024a0a84174830888031a4438d42f385e61a848a8846d22bd0bce8b286d922e90ba687686b28543099caf5857b05d10496035812504ae0a842d486ff004a0f8413382f30cc21332179c079047a0fac1f083a50d12111440d872b260e0bca150c06b024a095c03c83a5054200940168093003a00ac37f87370e5a168c750823d08b24c1c4d48983127a215495f88da854301ac092825709ee00d41508401081e1f4491e86d50e060d7c34981771ba5103e11e83eb0b663152200c125006a0a8403584f708021a247bc868f260e1dcc17682870e565cbc0a0804f02f22282200c06b024a0f8413383eb04ae01e41d2823d0d121114179c5b30629095e04a83e9004904963368079074a01ac09285a904ae37dc17986612bfe134c452881b011e0fd4200802508121eec06a86b32cae0cc411a840f0926496cadd4493a2c245c4230917a881f08f42ae81510d060fce29785250a510bce12b812500d60bccb578689260e1c0c3b9872b081e206c24983f3088210b21f9c06b024a095c17986890e064c1c395881b2d5e01e41d283e507ce1024ad7863109f2599cb2b8279222a18f43e64365a8821d1a179c079074a095c6fb806b024a16a43a791eb0d120bcc26586b302821b8436a86df068659f4b3384f92b5d0bce03586b302821b8436f95a507e6009212bc12500d6095c179960d0d9e48f2179c06b012a009401a82f3024a095c4188079047a0f8c13383a50d663dac463833101aa1a0c0a883fd22b21a848a8425780d6025401284a3006613cc347868905ee0d9436d870304ad1b6e03c874f1e6647aa1b2c5a9098e0504b3e412580d604941b286a7a47a1a4636a86b28b67168cb33859b09f23d3222cc025240e033c3494365824a5abc22c806b06ca1acc37086d50dbe0d041a196050882109c1f98a43240e1f8a185c03f1a99049622c8079074a01ac3598f6b0dc21b7c11e830b245e04942d980d4861701e4035973508b20c2c11e8f6b074a595c11a855d0d22020c2ba815109120fd429546918d661b7cb9a8341047a1b840a08f6b1bee1bac06a85b3084e41744ff877d0d4e07c42b8828702f60bdc13a8685133916ce13383f30d6e0094003915885d3049417444878bf607a2185c06b0d661b84b9a807908b20c2c04184871cfa09bc11e8e812cce3152185c0790e9e01acb2b97351ed61acc1d28df70dd60c2c4ff866b0e7915c60278a8686171a24133830a890f363c3488e8b0f71116603586b30daa116491e84f326c23a9c344445980d63dac04a802507c60ba40358095004a0f8c133857b01062a82185c7e70b650ba6243815701a90aaeb8d85712755055e0ab91850556465422f918a85ab05dc35642b798524edc6164157a1fe055c8c88461230d0aae2358459234908fe60593b7181d01b66488501188d01ae03589670dbe5c0c03589670daa08fc38d806b12ce1b6c1b2806b055619a4750806d2186259c1a0824b047e272415b80790daa48f422083a50ee6210c0ba817702d616ec18582d5050a07f479f844905d21f3488a42e9874a0ba431ed60707ba1914a4243dd9da645d4231916485d33b448b1846322e50aae035824b047e259c1a090c306ca18f466d872b05d20aac06480d901ba25341ee463d80d6092c8618967047e0d9431e824b260e1cac42182e88db70d04861824b02ee0c6a343c67119210c464478de10d12466a174d733059d08fe035824b2d62259c1a08079074a0d9417489c9047e22f4325423f86ca01ac17486691d4201b44b383410dbe1b6c370824b055a01e41d2834b0e9e235434384550106102411e831121da3784843915b1daa013411f468780d6259c174807906ca0d044e4824b2d620e94325c23d062913164478b6e862b15ec81585bb1e8d0c46334868905e60b3c16a8311098a1a3c22483f285d301ac12596b112ce0d0486182ad00f20e941b2834b047a0c54343845501060ba46f08689210e3b5401f823f80f61da43b2823f19d20874859873f21d10ba603c83a500d6430c12596b1047a259c1a08365062a1a1c04183430c96210c17490ed0cda0b32174c06d240e02541744687884e035434386b7953e2a8c6424687a2a624dc28181751faa40fa2f8c6470c76)))) (q (q (ReplayFast.packedGroup 6 0xaf41b04141874a108411e8a32824b01e4012800b02920adc061878907321c9c37581250e12050428e842106c21b8c12285ea82834a544aa817a824b009439c814901861e240058079074a0e64393872f0dd608f4519851d08420d844ab86ab0d0a187c14380bd0586057c47e81a10241030e0058149056e009439d839707321cbc39c80790186417428e853d0aee49d499c83a5047a0a82061c14900f204940a080c3019a4a5410b817b057b09f435a42b784a64bec36f8360845b1c24116400b801601e4012839707320ac4012839706ed08fe3d78036846f5a143e0414190760d82092c51d0a81002e03c8025072e1cec3978739024a08d41ad824504a6094411b8f8f00164c1c0a082b7047e0dec1f9855d23ed0ade1d286890c8108fe1bd83fd0e32262c4ca414191c65202005c025072e0494129823d046a03540058a550676191411f8f830281002e0128397024a094c122873b0e7208dc7c7825106b608d400583f5047a08fc651964319e108fe2fd823f09bd092e5d38293151d08fe4958150846f0094092825104a609141ad823500f20e941cb839929d60aa411b8689047e109c29f8a39056e13ec2818a4b07f2454a11fc079004a0e641cb812504a60d6c122825129d608dc39d872f047e4174215927511c628d41d2848a847f1a2411e854100161b4c38c823e846f0e5c1548079047a0e941cc873b0e5e4c1c06a824b1466238c0058267085649d44c98a3514810496012873b0e7204947c7823706c21b7c2118025046e0d8419881250e761ce47c78421057a1a2436a8079047a0e94397871909890af611e83970e5e1ce498393a501aa295419d86450d064d649b5893e846f01e41d28237029208f434482bd2d5e40ac2bd8de122f90af611b80250292048c0928399057a0fd41ac87bd06ca14b4285850928ca3254a278c92857b0494012839707321cec39c82bd24ce135a15ec079004a08dc1cb8125074a355c15e84911316261c94082b6846f01e4012872f260e05241d29178824b00943978125046e00943978125260e1a241cb96af00f20e940a4842705d227344c38cef056e262c1f8962085d301e4012872f024a4c1cb578149084e0e5c1d282bd02ee47da15ec62108a2113c06e80cb006a0f1211bd5db06c1049603c8025074a0e5c1cc873b0e4e1ce4375812506c21b8436a8343047a08bc11b93a501aa092c2a093390543099c61289931481099eab596d90b0e2432125c82d14a9049603c8025074a1ce411b93a5024908de11e86891bc245dc510850324b62d9a092c079074a03540a4902b0af6109c15e86b722a9030668a92072be9024e86d907b05663d72035c0dd291100960358079024a030401286ff0e5a08f411b9507000e025404983a50ca626a211fc093074a26a442a88db1c6a26b211bc06b00f20304012801d024a1bfc39b823d1d4216a42d1872d2dc602540168429046e5abc35393070e321b4c11f4237930624f44ac951304c10306060823704960c8441882ef050108de060823705423aa413342a1881a2242133c06b00f20e940928237018200d415482e9047a585c19d826707ea0f8c1f0840924ee0a84b43835f0bae17d42fc860f22ba43747af865505662a62150c3a52306459c20086130e85099e0358079024a030411b823d075a0cec1d2803505520ba4b0b845507a2008c133866107961abc40d827d04f60fa417983f120b60d7cb434267874a0cec05682672d0e0c241af85d705420ffc2fa90db0bf23d7411a850e85432cdc53692db18c9099e8ad926327d908de060826712ce20c4421823684cf01e403580c10d4e040c06a8125047a0e9413383f507c20a8419d84592d0e4d2c1af4459a30618ec200c35f1759099e01a82a900f208f41d2826711221a9c06a833b04af40ac2bd915504ae438a1afca9519a64b6c5b14309991e19dc645425787fa15b20a7d34926ae334a060c035024a01e403580c1029e0c243dd825707ea10242f3835f131616cc322863b19a22a4c5d592db16c1095e09280c100d600d418487bb029e01e431e845904ae0d7e2928a3884af01e409280c100d600d418487bb074a24e40a7863d08b208f46f0835f04ae0fac2218493046a10043298d871a3a32921afc7bb06be16ec251917f22ae17cc2f785f68947581c9db83da88b31eec1d2918308b2128c28f8d5506be599c0ce84430b85116652e85bb23010d7e251851f1aaa11641af463d80f20e943dd8035061218f4320ca390a4a446231ec267006a0c2449c8079074a18f44c583ed07fa456486d863b0c8a273c668463d80f2179e1d2911886bf588c1af45b38bf608d4b2b456d991e219c5c645258ce2226227dcb89190238d4539436586ca0fb6a2194488613092c320414f824a01ac174812501823c7c0358079047a0e940a780d50542095c1f08d3304ce40ac2bd8a55067619148bd42a1aa121aca0a7c5e70b52512c983825707c2229a0a0c3fd191d030601a8079074a053c0a082a10182092c249856c818300d40a783e107da57ac0a082a100f201ac092825708860fac1d282a9018228e4525850106121494247804f22a6258c7b143098ca62a2c35240c180f20e940a783ed07c257ac01a8141054201ac092825708860fac060830908031494200437b86f613ecaef88ae8a4b120c34585c32cce29748b591732302) (q (ReplayFast.packedGroup 6 0x5dc4b68b1d0189043e0cc80b9817209fc0058257004a0a840918145048a09441ad810f139204a40a0823e828b0a84091827f04a6002c480833f04ae00940878129047e04d40a28141078e09a40a786d10466099c166414187220502150c02504a6198403c800b1202490c6df872f048a094415b82b1078e4c5415042b18e761cbc33086ab26d202a483484f311f909fe0058901004a0af41294267a4f60ba2129c2570625092e4b989591522491a11fca051c2e28420a0cc73249231f2094cb8d1c2e2e52062c72b1152135411f402581720092060d65b100102e605c800a813f09e41be4025818a0094491800a804b031404f800b04ae04a409180250e76167c3df8cf7046a091419d836106ca0d7c6c383f5000e020c69284890e5a1cdc221931a804b04a404f800b067e1bac01280c1048a094c128814081831bac04f800b067e04a401280c519ee053c39c82690182243c0a040c18b7e180c20686dd0495009612b800b120204a404f86d30da228bc248824b07c657ac01280c106ca536c6478a2729963192125ca2f0952574406d88cb0b2d04a6062809f00160cfc12b86eb248636fc39d8235048a094c128812906860adc13388890706092c6c542678016490c6df8257046a094c04f80c502520d0c15b873b0da6099c1be8d350b2e07e453d42678dda1b4c0058dbf013e094412292430e7601e415880d901ba099c01984a92c261652133c6ed0da61cec0d196130b2d031600580c50e0a5abc04f833f0dd60664133824504a2050439694ec828322246c481411b15099e04f800b018a1c1419f819900f233dc0a7872f0e7609a4136935b121e05ac158838083330664005424b9a6a4d020ccc37f2485031612b809f00162404012824b018a08d4037902b0a560d5a062c0c5026a048c12b80250016027c125806f121e1c7c19f80790dd633dc39d819904d209b41588267070234d49a08d8b0dc653444ac426784da09a439d806f084e0c443698a2f1a7e00dc2528d9c8333002c67b873b04ae027c012824b00de109c18880c500f2053c3698a2f1a7e06641be8d3502d2058c2cb827f09e202f20ccc73b04ce0be4175819885d305a41be40c584ae002c480809f004a092c037890f016201e49218dbf0e721cbc39d8235048a0decb6282b7018a0ba42cd8c251a6a0a8480c837c85d3362473b9672818b005c17980c48497243c38f833f0dd6094c3df8dd9026a0ddc1ae8d08804b027c005833f0292376401240c598ba28745478ca31992092c617809908723d0a060cccd1992092ca03409f8016027c38284410016027c382871b018a0914005809f11da0e641e580790b7604d448796af084e240419f870521821a24375817702d60e0c1c0827708a639dc06080370d5a1ebc3e6913714990316005809f06fe33da04fc2570796027c11a8253072d027e12b83cb013e0314b5f83c506c9027e005825712020c5428a800b19ee1ce41e58399013e0ba4448409f801633dc39c82570796240418a83990246027c1fa8607121e2fe204fcde107a225f404f833087a337841c8833114550f2e0a483998016490c39794ed001636fc129823504ae0e641cbd6bf072e205c1e2d515074f3474656406f8d6e01ba1ccc00b1b7e095c480831504a609441228235155e0fd41cbc2f301890d0e1a181e886770cec0f4437f8e5e53b21bdc88f090e205c6c381e886ef1ce455d860701222dc21aec6d30daa1b441ae87390e76181c51795c513210d966548c8b2c1e318a1b0cca31c2e321219dc33b06bf17e435e85d70a5a322a1abcc5d143a2a3c12594cc86870bcc19dc8170c2e335c63393f91921092e1258ccc804b04a428c859f004a215a198cc8b0bba27ca18ac9a9105e236c42a893d1d46260a184c6970cad0bce2fc892b0bae334a177c4d700ae02a426680cb28d10ba602f8916859b555c51b42bd8292490c39785a51c8a19843559369293241a2087c55d00f240ac05c890f0106366458e880108122e0c0879206856f09dc38b42b19cee362413342a182c20d1ca9c9522829f0cfc1c192a7029d099ea3b92b30b2d09860078710829f0cfc1bf80791b7e4c040a742578016054600783a6829f127c1c14141a96228ba062cccd18ba3324ac58cb68127037413a402584ce3f6a005c093001600941cb807907320ac439c872f29660b32061d2050d55024e01280930e5e002c91e86ed0e725352049c079004a0e5c0618399047a002c06282b7074a0cec06a8093028208d412896c5135e1ef4216825682830e5c1b083310d06508453740c58186002c03c8025074a1cec0a080c51112192a0a0c14f004a0e5c061814101a9053e0128397073201e400580c306b605141ab8093074a4fc411e833b029e45a43de8314829f098416682570cda5b340cc4141847a0ceca1f840107fa4d2a049c025072e002c04982b700f2030c06a8427074a1cbc39c86b5047a0544b668256812700941cc80c300f2002c1cb872f0e720d6c0a280b1122e05040bb80d5084e0e9435a823d2d9a1adc20880930d1905060a0802507320e5c0a280b1018601e41d2842701aa08f40a886b70be2053a0a0c02506b60d5c09180c300f20e941cb93f1050a08f4130842704521adc763915921b611f4297856c8187002c06181258aee1f42061c0c3004a1ce40a4800b00f20e6439781250282) (ReplayFast.packedGroup 6 0xca401b827507d200fc244898b20f10356005827104d60d2431480d480f701cc0fc81f503f6076c0d6800b050a096c11182190af6089c22a860b044a01ec07793350ece1db49568791035649fc813407b9f8601ec0d590291fd6095c41241ab85c206aa03dc7b5255a1e443b3882500f60104825436184220e5404a84f102ba07d40fd83c90e5a074c1e1831d064e21ec0059445053a1cac1b0808304fa05dc30482aba0de444c155868d04763dda254c23d16cd0d861d781ad04220254278815d03b607ec0fa81f91d9a39d4743825706c1103e5b8956286c349fc74942578f464aac08681e9832a01d62be85ba809b05a4681816904ad00fe11a8211248a0e540d683af04e200fc026840f06c20f24395874b0c1201d40f48ec280eb01d40ed81e1222a445c2e184f50912223a1b0c40f075e06b4108803f009a09a41388235215e05ec0918133027e050c9cb84a927923f247dd8007001e0d82254c3af035a084401f827104d242bc0bd9397028604fc0998123046a3b0c003800f0be60d864988360881f0ebc0d68211007e09a4138840f215e05ec099813f042208d49cb903b000e003c2f989312815103e1088271046a49141ca83c90e561d2c81d860903d3003c2f981e8807f40c475b803f27923efc1ba910a878f103c51842439a3a087e121821f0e86090c60b8677183109661db871d02f23652121c3c70952305425682590cda24142958b1f291615741c88c0704862fec3a186b9250d14aea738258878f12a41e38c1b182a4d7460e43c7878e0964336925b117d12b652b800b158e12a460a823b095912a60058ac709521c1c13889bd2ae208d4256cd3d16e512a658f84a90bc2180c11e8c1d0e06578a254c00b295a2b1a12cc259078f08f460e425998323a7460d867104b208d41e395df163d0f1e381948b04e20a1431681712d3509669958bb90e06002c56389050fbe2c7ca76948b04e21cb439790790c5a0d1c1e38ac28343118c86241458cbe5164256865f28b23e64194852b028a24b432f9459012a3c640d0424984b2092401b41a18a56051432f9459012a06844658d350cbe51642548b830a7d15b608393ce8a7f09f40bd452b85f6197c24892fb2b9608f49b094d70d561d341d88bf317e9051632f81450a56180a0a2c65f28b21b74ae8814510b514ae295865f28b242fa296c55d243914ae32f9459012a1aac254872d09e2165c2908b7e834306845bf452580d2023427192f28a3f2fbc1018a1a8173018405c451d9d763b042bf8e848a3708f4b5f42238446002c12d41a78ce255fc3a3857f258502a62678d57034e074c05445158aee5814369871a8a1f115c3bc450b81ea342c40382ad0962013a1b6cd412542154c274836d27a5141e02080770f2603ac81444ff88f6118476444fb803e15ba275c4ed09d644b226fc72d0e31135e2d18a7a89ab00c400f825a85a7364c98082d2898b0f6c21c87cc829b10640a68600862316bc18844bf8cce17941248606878b1b74a0288e287531c7c2d08634849b0a2cad942438e0a1b94a7682710e421cb41a383c50752090c12688410fd639f202cc0a9003e016441e42a18c7e0a820e4cde120ca1d0443c870f039232bc5418e71172912be32f953d294e1eec01b44a3aada128a252c707094a4ee2255c5652da9129613889bc89471eec6ac8880893f17843dd8b0089271784ac682712d8213dc24983170d1d124e13885e10e0e1b9cac68f331e4a5b0427b919d16fe0f8430096fb11d5116628184588917010403a448792865944300447d9af2053222cc63f1ce5114e38287190e564d349d287210bc21b9413893791e4a110e1f08b7e8847096c5349528884316a40e844119322134a207ca77025626e2204d3571172195a203c3fd07e510063d784ac87e31cac39c83ce87a30ff456943778106002c383827106ee207411983a102ba111cae68a6909110f2e1ca8211067d0f1e38386df19621ac46a243c5875209346588e790c610ea6142807f1962561431883e11cf10e6639688e6865b0cb44a38c3a872f15dc3b943918aee522a1c1c27129e50dfe57e8aec86f70cbc8f98d2286ef1c1c13883472c523574119436f9f062bb21b2c05508590d6621683592c29089e113881a814b16a4052941286bf12acb76435d8b520e549eb96f302665b0a1add29307910d5e2d484cb2a8d03b607a80ed1d790d16a2b88a486871b3ca17433f827e585219dc5cb1c010cc618e823e862b2a5c73f92c2862725ec93a888c862316c450342f38ed201ea174c507095d0b362139124857b175cb18402986524672010c0210051058e2f48162804f146c013402d8ebe218a00ec01d0bfd00a60168028856f1b948d042b188ea101a150c67309fd09feb9c87ae84cf0e542074257809e073a129c13f137d094628484ae848b037492b423f872a08441e7414d8dba0534b82423381063d220ccc6771cf506062d3836e82c70d1474a414f82ee15c20a4c185211e06020a2c72d2681050606d84a8826b016425f412994ee157c541410f968a157c5a7407995060264628406d8a5e324403686a2804b191449f400b804a01e400540c5868e3be2005c00b067e1c1c13894f31402243c1a381631cee0ea465882f90c5902e602d82d6804b02e4b5780250dd6002c19f8705021e05244878441026a53b438d87210e5a))) (q (ReplayFast.packedGroup 6 0x1d4c84f438788de05dc74c43758a6e426c8508523070e42740bb87531d32427c23780410f2612cc1ea8374870f14dc84d90a10a4603f422b83d3028605dc4a68e991e6a01043c984b906eb4e4c3b442cba4d23ef2164c465214d0b161d78e9901de36dc6dc82c507764262162c05b01fa0b2c265905924ee0b2416290930f2e42321b8c913050d0dae00390a686c303a42e2809c86af11b4853434982de3ef2023c4b9008d0d162e590a0862b15f43bd42e183be42641b88fbc85af123c3a942b7a146173485041ab8b9a409a0b4c54d02d23ef2080c4e1035503f67db90a1214a172c81380fd02020a1a155c461214d0a7698b826983be09960b88fbc84af176420441d78dce10820dbc1b703ad08b66c4968b006d089e316863109ee3de2111c22305da0d12111c7b11d664cfa103c7bb16fe20f20ead45b093d07265ca8c7328c62bc20dec0a70736199c127898505ad060eab781bc82ff0e6c0ab403b9a7a08d41d88a2505f60a2c01d4157876607fc18a414d87620bec1b54121829a040a06ac5ad0ba207fcb1640cd9a3a32a205dd14d13ba3f2a036cb712e0501362c884a6807f1b7436f81208077198c40a401d8116338a004c329062e3a0401d83290422115400e807f007e09f41ca831d05f6554406a871d02ae0fd4004804f0302109c48b823d0e6e0764091902b1bc201b2004c0d5003a1c740058329062e0c9c18e803b08aa01fc01f9551019a013405d827d0012223c0bf883c8013007406a9141007600fc897845f04f600fc13e800881ab002c1948317064e0c7401d821108aa007403f803f2aa2033402680bb04fa0e5406a8183107a07241e4874b111e445a0e4c31700760ca4193821108aa01fc01f831d2aa20334005804d01aa060c1ca817727ae0efc06d925f0862272ca76857b06ae39520c1c317063a00ec03f803f2aa203340058329064e01340bfc19f0b7503561ca814f0b1616ea026c0bb04fa08441ca804d01aa05dc45b40d588aa08440bf81570266050c37a920707ce03549a78603084d035638e83950b5220f40ea888f09960aac1df902b056e37b2066c31700760c9c108845500fe00fc05d827d072a0c74005815d03f607d4a2283c9053a1cb41e181d3015a04cc0bb883d055502ee22a8211012200bc06680d11d2e4a24485842902ee055a01fc03b08aa09f413d807f062e0c9c108803f072a0c7427a80bb03f6269c06a401d807611540c184f5070e00720c1c9d7007502de075875b266d00ee05b803b042201ec74840b78076084405b807b1d7213d400e8091011e0334b7985a30b810356226815d20fa02442aa804d070502ee27a8211072a0f24395872d04c60a7406681f50786074c0568133107a1fac40d40b7816e00ec18b832907b23a0405f80bb00f63ad205fc433017e09ec13e897920ee429c29a914e817f3b143078ec2817707ec1948317016e3a041ec803b035a0c741d796ed0fb21f6c3c89283017602fc93f81df00f6088c73a40bf9d7a450c13d827d21424dbc83940bb86ce02ec93f8ebd228609ec3eb90a081770d9c05f81df04ca01ec73a83751d31007601f8211072a0c74193831709ea05740fd81f503f20f240c1801d0e561cb41e194032ca902de01d803f1d7601ee0418242807700fc10881ad063a0c9c18b83af00e6035401d807b266a1db43c880b7040e07740e49005221e024467588ff09ea44ec89380bb04460dd484f41c98422035403d93350ece4ab4950803b063a0ca411396ed12ca182c121950128520722113c07304460d9c2e184f5221a0dd493d909d0f06433a05bc211007e40d410880d500f64cd43b48d0f035a02dc8fd8227045a13e40ae808f1e4d08b6108903c844f06b410880d500f64cd43b48d0f016e47ec11390331e4e13d4047815c844f4cd43b392a104220f64436903a8447059465c801f044102de108903680770354039803f04220c74193817b027e00ec05b80eb01c603bc8288f2d011e02b40ae84b109ea13e4826905707b2088c3ea83df09321954b66902c844721b482a403b8076084403981830aba16ac2e8403ba66a1db43c881ad075e081c41281dd1f624cd43b68791035a0ebc41282230ed2343c3b392a1042201cc0bd80d5007e0c9c04881c502ba23fc27a8fc100763c5478783d910da3c4a01dc03b013a12d47e14223a66a1db43c887691a1e1d9c9508073042205ec06a803f072a06b41938317075e0f24396826309ea13e41118fb3038a089c4128f0d1f9a47ec7e74227844e410c82083d910da411a111c31701aa0c9c108839507921cb413184f909ea136499a876d0f221da468787670f4e4a84039817b00c600fc0d683af040e088c0e28227208641048228f291abe0f64b7684b50cf21262113d0531e5e00ec72c905684474cd43b68791035a0ebc103831701aa0c9c108839507921cb413184f909b21dbc3cc807302f604fc18e83c3015a12c48229049208e06ae34b850481ab08440d683af03b607ec03d93350eda1e44103902e80f703ac0779036807f084404a84f102ba0d84039839503ea07ec1e483c3063a0c9c43d803f08aa27ba01fc329062e515c04a84f102ba07d40fd83af06520c741088395288a0f2414e872b0e421ca4396895f064e0f0c056887b06c207e4039818303a604cc207807b07de035401f8269045900fe13b8095062e) (q (ReplayFast.packedGroup 6 0x3e7404e81091fca00448508043003612c425a909f07c6013485285cb204e1fdc84c41ab800a3e7404e81071f7a42840b890a302da06aa0d0c7f51d31027600a90a1000a3e7402181a1214606c41f181e5013a3a6400d8d8309621da4942812f0a460b241428061091a10a2164c0051f3a010c85081a1214606c40f2809d1d3220d400d409d802a06c416490a1002a068485181b1013a12c4b6c83be813b428484e84dd0342428c0d881e501d200147ce804301fa02741b0877525de1e2c09785cd0b8e157c81390a5087e23bc853869d12f20bb484941e588be21cc84e41b18342428c85080e9000a3e74021909f096a02743ba878b025e0f9c00a80051f3a010c85090a3213e12d40d88e9900aa148c04b85c70abe42946a7909d07c21204b5b842d08521dcc33292ff13e906c623c801a8343428407480051f3a010c0f28e990342427c3f891fa8343079474c855d002a428407480051f3a010c04b8173213a0bc40d087670ed21864942812f060605cc84e855d03621742181d0a1000a3e7400a83f50b964294496938712b63f920f2c55d002a0fd485080051f3a12140bc902702e23ef4023909d09ba079484f80952142172c85284f1125a3f94181835789fa090a181c065000a3e7402180fd0f8e099616c88d1213107960748043096a02745cc877525961ecc2a88528808f00540bc90272142500c18a4015a142426c1ab90a1213626943b887a70eea1e2c4a58e99097200147ce8043012e00548518047025a079484e84830ea6087c84f84cf02f21dec4f585ad039e017485241e5934a1dd43e792ef0ee212e4043806903ca0f4c16884050ea205ae11c8616808f00147ce810704c900564d287750f1603a42938805002a011a008d0a101d200147ce804302d6428c008909b08d6149c4d280470eea0054461401182d6428c34a90a1000a3e740218011213e12d426d83e706c100460b590a321420efc0b590a3214200440d542c989021d4a008c2c910e60f8407e88ef00223a6424083031c29004604a80051f3a010c6c1801b096247c4026857d00223f92164c16b21461a5485080051f3a010c84e845f09ba0d8425884b5213e0f8cae88237a1420efc85141e589ba08da0b5c16b214203a40028f9d0086079484e84830ea6427c25a809d0ee21e9c16481792806409c18ac5cb21490b262418753213e428484d877b0afa16ec85285cb058705e481341e58d2a42840028f9d008613740f2909b046f12e422b836083cb428426e8695000a3e7402181e5213e12d4155836083cb05ac0bc9027090a015485082ab07c6428426e8695000a3e7402183610b9612c485295d3085505ae85080051f3a010c74c894b213605ac6c1801b0ece12c425a8619213e02540b9909d0362429449696ef1fca15f44ad8011204d06c62e5836d0692409a0b9c47f0ea505ae85080e31d3100460028f9d036604243b387690c32343c0ca80051f3a06cc07e81e5214a4264278891b122600420b3c2f92131044e16490a2821b0f9c10f40e388f6429a008d08d0022424a02fc1e31a821eac3bf82d906ce0e8c84c401b9b06038c6724005800a428c02f801b2142173481381730919017e850800521461734813805f106e429202fd0a1000a01062e390a2800b428400d855d02ea05dc0b590271d323ef4002909d08fe426c85387930ece1e9c2e590a500ba01047f2405d89ea24b40fa909f062a16f2020c7930ed21e143b38d41000e010484e81df00c603cc6db8db9011204340ac877f0e02017c37987ab09c2136c854909f0c3a0fa40b38755043200dc02e813f20b2044c9f2416787ae155a02fc0fd05b242642e590a509ea2342002c175204e05ac7de81df02ee3a6403190a101e6006c22a84dd000a154c2a890a502ce017c8538007046e3f9404483870eea1e6c207909305863cd40d896f523f6160a207c0fd0eee102685483c391fe4262161c1771d3205d4813816b1f7a006c142845505f6077c16181ad076202da1c3c7f31d3108de8538e9900c6006c22a892d03ea427c3f98169800e137407e87ef0a4a0b6406f84f92152040400e82df096212d4846909324563cd20b3c1770866122400d411381fa12c425c894d1e69006e00d8113213642841c382428037006c0b3902b2145059e85181132136059c850846b043e08dc0b4909d0ee62e6a11bc5bb0afa3a643c987670f4e1dec84f84f103165a142e14167a14a428c089909b02ce1724813416782e6059c74c8fbd08e6152410f41138786428c089909d2142117c11b43c382ee044c178824286d7197ca6b874909f24c1c98d411380be006c6db8db90fd60dac1e196510bc2044c381902b11990f0e005881086d70dac099801b00be1fac1f0803708861bd20cbc549081d006e1e1909d08120f84850801b2146065c2e3840f95fe4292204d0a10036428c1e1909d0f020dd21f7d0a3035642821f3c477214d0f0e00d90a32142117c0cb8237843e15347de81670355065e00d922f003636640a190a708aa006c85080fd082a14cc29c840b1aa2120479a8e9901d2360c3b78799046e005c0cb909f215212d40804237800e0ce48518db71b72111c4138237077f171c8524237831608da1bac5cd0b8e409c90c90a4803715d400d84b106e9006e850853721360e1c29181771d3201043c987690f0a006c201909d07aa) (ReplayFast.packedGroup 6 0x426c02d80f924ee1d8c0d681cd1fca078c02180ef01ea3a64849817905820b1c851908d20b21534000821d0eb9010e0f180051f3a041c84e801d204e004c84f80430f1e4b2c9558525032a0b642bf90a503de244427c90a905be0b8c84982c12119010e0f180051f3a041c009909f213a138c034801d204e0234b3793d30a9a429485181ef02f23a64178803d00ee0b1402f8766803b0d1400e403982123f9200ec2b7214a010c84e801d0556428200ec0051f3a429401c8e99007a03ac03b876f0f321d9c3ab807b00864274850809b1e6a016c0268fbd03be06ac00e404da14a01ec04d8f3500b6023c850804d043e010c84e8013213e138c1ec80051f3a00e474c803d01d601dc3b392a1087a1bf43b787990eae01a42ae808d1b6e36e40fc801d03ba0b847f29099022e07c41bc87e9006e08642898750803b023c009909f09c60f64950843d00d2023407e87ab05b2103c06f909309f242a400e8675211a038c282403980f6010c84e80051f3a03f403982692142026c79a8039035a06bc6a88fe5096207d4009909f0b76170c2be84f91ee202a41af403981363cd485080f3009a01ec134805500e6004c84f8043213a0f64271806903fe023401c8fe503ea01b427c90a90156424c05f90a72dda4bbc0b440ab85be1a6c285406d811e03cc0398013213e0f642718069011a03f42de80df0afa0b6498b878d07be1f7424b843d02ce140405f850b212500e604780fd02e201540028187015635440568909007227fc90d806c815742840028f9d1f7a041c0398013213e12c405a80ab015102d6b7687d5255607a2055cba9213102a6009909f07b201a404690a9017e1c4c849407b8026427c021909d09c60f6484d807b0fda1da4054843d00d207fc04690a10a0e03cc4048e99053a1a5430582d90cea386485440a98faa01ee009909f2142018e1ef80750ef5013602684550026427c021909d07b2138c0028f9d01fa12148508e99214e03cc01e8077000e1d9c950843d078625e2026c0432136004c84f90a1096603cc22a909d214e01347f281f500ba143c3f787ed25de0f7c168877b12f215f4939405d800e03f434e8697212621bc854404d800e004c84f90a1096603cc0028f9d01fa01340808408809b06bc0ee81090966012c1ec8069011a1fbc3f692ef0f161f3c3ac92ab12ca0b440968405066e176c0ca8511284d010e0ff8013213e02340028f9d2806426c02583d5214203cc26d84b3008611542418e99214e1e4c9ce87670ede17cc30c87a70f32416402e88471fca424c15f810903ba064c9988725052a4232021c4f5241a0fac5cd801300860134023c7ff0b75010e02184f5241a0fac01180fd000a500c2bd88572e0a483c2de80ab02f607d479a8829008d0136396930680872e6c27a920d01fa0014a0180130f1215ec38184df09ea48340118f4d0151004e0028f9d00c6409c009804d1e69004e8508063204e0c54009909d00c6409c03d80051f3a1d4c41c845509063f9474c8f8b0afa010a009c0051f3a018c81381a11fca06bc0ee8109011203a40b980b5214212c4009909b012a03f4132816a835707ec84c416b88ae13741e9806901e6012c3d592f3100e4a7c3c387cb25de04b4202816b05a106860b980e903ea4e320b9d0a100c605cc81340b580c6409c85080b502e713c418a40b581d24284031902700f600147ce80b502e642748f887530f4a15f42418fe51f163a620b9c1731d32013c69b80e900c6001449689090b460a6a0b9d0a10026426c07485ab00c6409c0028f9d09221e4c3b392a10c3221444968fe5021207740d791d1032903a60319027062a428205ac0132136115422b87532139018e04a90a1016a018c84e84ef06e24262031c07b00c60d22071c4b12455018e26e807b01c6004c84d80b51d321e4c3b38d410eae03bc03180fd27a6429449688ef1fca0b6404481e325e5038e0028f9d020e0d2205ac17900f5004e03d80051f3a004c79a8173213a428400880e9036a06cc8138fe502f23a6417890c50ece05bc7de836d0341004e1f1807b0986016c00980b50aea10ba05ac0fd098649dc4c2888d016a01ec0b990a700b603f426180ab09e213cc8528ad712f218cc1ed40b58986567204ec4f32639004e85080fd098649dc02d80ab07c610a478485ed0a4600147ce809d1d3200f40d6807b02e64274156809508c603bc03b8769250a1d940978105002609241209058813b016c07e84c3015649dc03d83e3012a12142148f090aee199c090823d065a428203dc237000a3e740718f352146027425884c32142426c03d8e990f261da43c2890305ae427203dc09d01c63cd485184c321364284235807a813b027401195d0813b5b6484d84f1000a3e7404e8fe50212038c79a90a301fa02ac0d688050f0e186415b9027053615f40ca80b503c60f047de816d1d31027600d90a5035606b404e41aba142428c0718f3500364294278859126ce426c0028f9d03563ef408388050f0e4a846b38839213906ae0718f350036429449d81c107dd038e0028f9d01c6013481341a190ca4292071d0a3000a3e74850801103663f9443283be813b164443880332405026e0028f9d009b06d4008404389ea0fa4909401ba146171c8504015856a0b7c34c809a802306ac14381ab1d32428407181ab03420ab474c8015000a))))) (q (q (q (ReplayFast.packedGroup 6 0x22404588cf1ada2bb20d0c71f0b463ac4111839b0cd206f40d0819d05a60234043808b1ed219c46b1898c8343168c044808701163c5cb728f1a83271c7c2d18eb1032506561cd81a10cc649440ca41a583f6098a0d0c0a70325065e044808b07190656044808b1c3a0e344624193832602240458d6b071a234a0c9c08d011624ca0b9d46128f64972090d6c505520d041b140d3810e022c42288e91aee2632001c00301a6260404691d312e1034e069871d0aee25142bc8907126a2572069c71d0aee0224046858923a62502001c1730016034c38e874b0dca048400188bb0ae6230408688b28007216404480871ae2000c133880e824318bc68e886a81a7034c0058193119e4e5c44586fb1d3a2304090882283270224046808b1ada2bb4a6d8e9d1045034e044808b11a6034c6b6887e81a71c742bc80d282e7002c0b6888682df002c443416d8c5e23620b5c00b156905a69ff8c3482cf1d3477141619a7a2e32049c44f08a200d4049415b80162baa0acc63b048504f600581048263190c066412f8e922962096d50117c104362b2810c824316c49b94117876234f417d823523f20b3a089c3b107660c1405f410d8a0655da084ce65094500860188020820b08f458140fd83e63e5207cc5ed0279015e02b86a881eb1cdca5540eb8cbe54f44c48321244d03a619a926c81c704ac9dd8fdf046a0fd4b8340d79fbe0fd4abc8354817f0ccc92d92310fbe488427681e126e902d618e8e13049e139a055c65f024102a6940869f096617d204dc67115d901f63a5929880f71cbc396837a80f31d24827407780f22842036cd051c6611747134069ad8e180a031c67715d9004e1b391411d86451c7ad90d9000211e4009405f874a010410f405d8bc6181a026c9790395012e33882568087002c555404187ba13fc8af84691d9900f636e85fd0a8100e62d4839b014e06dc09c401d806a008c12d401b95960dba009c7fd1b050046b809116800b03241769724800303f40028f9d0026427c00e90270002004474c803d0082115401c909b07c2428485380ef000e01dc3b49285009612c425a8f3524ee03e40d681cd00b61d8c7f28109025e148c217801b130a4294116804c8037010c00d404d803a409c02584b10072426c00080412142004c84f84b51e6a03e402d80111d3211540028f9d007a03bc03b8769250a06b43b18fe5021204bc853800709b6010c85180fd03de13d406f920f05b2157c165404b80223a640208455000a3e7401e90a101de01dc3b787990026427c26d90a70086428c00e90270a0a171c85281ef00b900e60208455000a3e740088e99007a0bcc0028f9d0086428c29380111d32004c84f83d5008200f422a90a70562416400e902701fa1e149428403096212dc79a94c7035a070401c88048087010422a80111d32000400e90270026427c07e847f2142429c84d80ef0f2612cc003876f0f32040485484f70f3e4262020d0a10026427c020909b00223a643c987670ed21e9c031877b0b5e4292020c00107c2483485084f5214a010400083e1241a560c00e902702de000427a90a500223a6485080ef215213640028f9d007a004c84f808d1f7a079c021909305be4cc2021c00109ea42947de80db01ba007481380051f3a010c3b38d410ada42641b383bd0745010e0088e9901de001403e8f9c8023000400e902721420044851804307c212040b68fbd032e0432021c011214642840008013213e00147ce909b009611ac2938ddb0afa0dd2008c01d0585000600e9027000205b484e8e990c1a00147ce803d0022004c84f830d21390046850909d0086428c000801d204e05b474c8467000a3e7401e81eb0a8a152c009909f07b201a404680ef00ee157c3b3876925424a14b76801102ca04143a8804d0261004684e80432146000400e9027002205b474c84670026427c0028f9d007a03bc03b876725425bb430587691a1e1e9c2b38547214a017c84d80fd03d6085c6db8db902c248fc0368f3501f2132402d84b1099654347b883bb064615f424d406d803a409c00081eb213a004c84f80051f3a213425a8fe5034a3dc2021c01d204e05bc0004011803a409c000816f00863a640d6909d2146119c2a390a500da42740088f352142016c02f909a80db42748518547214a010c74c909d2146119c00e9027000207ac0368001023600147ce803d035a00748138013213e42741ec8069011a004479a808f03823f94850810901de017c03b909b0ece0f943a88219006d01b60d6801d204e16ec00884d703823cd2026c5df066e1b0a021c01d204e05b4000d09d003a409c7de8043000215340bc90a28003010c0008fbd0026427c84e804d12ca00748138179022501360028f9d020e004c84f83d909c603f43ea87d907be482424c815b27a605641b390a51fca426404888ff0d8e4cba021cfbd213a004c84f80051f3a3a6401e804d05e2010c4b2404d9d3200047de909d0aa64294306801d204e07bc0028f9d007a004c84f909d07b2138c85080ef00ee1d9c3b792a10f4e1e64b768f7109320134282405f803a409c0f78013213e138c3c980ef0ece1dbc6a387a70f3221243bd8809009b19bc2be9273215100067de80012141010e3ec87dd24121dbc06b966e800312c40028f9d020e004c84f909d07b201a400e9027011a03f425a84b31e6a) (q (ReplayFast.packedGroup 6 0x197c74e80c3001a458c02087cc801b197ca9e81b5063223b474e82750e9247dc015906d1d5206d4194865f0e9200ac38c86d3065600340a88ff903864942006c1b5065223b432f8749005604d438c86cf04fa0cac03c870b0bda1a54034800d00bd04d60f6964a801b1b9c047800d00b101a60da827d0cbe23b419480790e1617b434a8135074a017a015c1b5065223b41d2802a80bf10cc02f402b8cbe54f43a487190da201a4092802b02a6307c88b41538cbe002ca9e81b511da10cc3a487190da201a49cf92fb04fa04940158ea913221b4c19580790e1617b434a80ad02be05ec0a9966700bd057e0f8859d00bf01043e681b280571d248fb8579005606d43a487190da24bec13e939f0da6486c0af80bd00be128479c405f836a1d2438c86d125f609f421988ed1d3a0ca402f84c52229057e0af81fd022205ea0dac7491be106ce7b38ed10c9e45fa0b4c6fd04a102e62f189850cce092401b80b90c11056e0a2895082a3216ca2c859c829721dc2bd40f5836e032607a8c9d0296093c0a88c4d029603d464e866712d20324636898502b6282c1cd8609216e0fd436885e30e321c6c39687490aba329cb0593870f5a07fc64a849104a608b20adc0c918da002c575814b01ea327433380530c11032607a8c9d029615dc06490b682a3056c07a8c9d029606f4505815118da04ac7f980f5193a052c0de8a0b02a231b409594190ad6033410f892325aa2d2a0a8c0f5193a21dc07a8c9d049e052a07ac0f502d20544066416981ea05a463688ed194e248c10f856b004905a61c880f581ea2f645a5800b15d602fe1d883b301e202fa0a5c15b02d2329c53e814b193a4d5406681b3169605f43228923043d06ce0a58c9d29ca29f20b4c14b193a06dc0058aeb14fa08ec47687df1695052e0db80f517b229f40a58fa1194d052e0058aeb11da48f40d98b4a81eb06dc38e874b0aba002c5759397169603d464e95012abe087c9588c6d0d9e052c6538503016a174c2e781ff07b605a450581b5204905a61ca81d704160d6a0a5c1b725621b4438e955f18da03d464e800b15d615749cf83f5204a491450540f58296282c1ca80f5036e1d2ca808211043e0f3c3228329194d052e0a58c6d00162bac09581b70e3a1574a808ac5043d052eaaf81b681eb002c57581b914fa03d40be8c9c81eb03d4505800b15d606dc38e855d25621b440a58c4d2aca558c9f18c6c829706dc07a8a0b2abe54046368fed043d03d60db871d0aba1d2c1ca81c1193a4ac436781d7189a05a4653832901ea052a0e0c00b15d606e40be8a7c82d305a4b0541b9836e1d2c490899f194e07fc0db871d0aba582c2e88c4d07520f6a0dac3f9189a32940da81b7847a03320dac3a914fa4b6c5c941af836a05ae0b581b9179a07040db8bd100163f5ca4582711796157400081c5176e19140db8bd10a062ad40dc8b691a7a173c87986a50b6e16d40d741c5924607020b5c1c1036e2f4452381c7179605ac0058ab502fa19140e2416b838e2f2c0db8bd1148e2f4c9aa816a838f07040e381b9179a07044708452837306dc5e886730dee06e20e3c15117a507164918bb683832c3c37d81b717a22f3c33881b983721d020dbc1b9036e2f3437b9373179d06e62d88bc6836f3a740dac23d17a506ce32f86d11d3d0176209805c826b04d407d92770c1105862f08493005e2c02089c2350016058457240038006044a05fc003017d06c6001875c835f000ca9741ab80061dda0d0c0031e45065e001825e832b000c268419380061d520b9c0030ec105be00187c881c3000c07041638006342a009c5e10dce1c1c009800702c605bc300872304e23c949bc844516fd05be2f094bb0e0e058c716830f081a004c003841d12de39842f086e708fe05bc5bf41638026001c2f086e70e0e4becab893a5122a10343918c1129e211fc240816f123e09cc113816280271784a5d8e0d0e0e1784373958d0c4e3c94222823d28b6526c89c914102e611fc2408285103a04d415f801282e7516c2f086012ae244943958b7f09664c1c49e416f823636f20b6c5e92b090486adb8ace81fb01ac45540d392ea0fec1e840c98da21c6a059d3070e564e92046c56b127d022e00c864c811316840e84087945219c45134039824600e2001c23d010e000c044808b03720e344564087810e0224045838d101d021e043816f02da021e001808701120234802808d011602cca3c90d0816702348874087810e02cc1d2892d01123ffa059c0870b5603f400580d301660322069c8ad0c5e2172059c8ed032e3e8446940878166022c04390d681931d1437c883e8167065c2d888c0810f064c07e86e5010e0cf4114828f28f205cc2c9822f0e06005c41180b31ed23cdc30d8f5e816703f415382a9046205cc2d180c92d8a0cf4046808b0166071c0e2887b1c12048430380d31ac606aa0c9c0fd03260a3c07e819304520aa41188f051046005c0ca927b0112404a0cad27b045202240ca861b1fcd065693d80892019064e04580891fdd03f60c9819501fa1e74043808d01163d147b08a151a71064e0ca80fd010e023406e879d28ee3d8207ec1a1032a3cf4043808b1a22064c37281af26060e9407e933f0e0a10020d7c087032a022c7a041a1832606846c98173032a02240438f1a834351840c9c00b032606ac0ca81a08357) (ReplayFast.packedGroup 6 0x140c2b285d282bb02dc919815d074a0c442dd911482bb48cc0ae8a19062216ec49182430a0644fa0aed2332852281a0adc923048504c6a7a8ae68203521491840cdab32090a05bc0b701ce1bbc13080cc81df2e5c0068b9c81cf347464d40cd816e08f45aa86fb019a330433888a2819b02dc066823d1985033611e80e7019a02dc65b8921016e553a073c0b7047a505c66140cd801602dc11e8af6816f5404121800b2abe02dc57380cd021a2bd2066cadd001a508457940b7aa02090c05b80cd01ce03bc0068c992836285a077d501048602dc0668c932836284a073d501048602dc066932b126a116407a40cdaabe31d4634800d01cd02deaaf9501048602dc63480cd01cf043463d40cda65631dc31d82bd124229c205bd50104860ff4a5b921f140d022e649800d1931003e00786e70dd2380404582431c1611b42308df92e3237ea045c083001d01b6235824280c30be40d24019847a31ca007c019001e5caa00cc00f050e018470586e50032057a030ce0b001e378c030869d1c0101863058ced00c2115404587a100d9018637386e9048602dc234847b1c56388c3f58627084e14c40308e51096234846d482df0f85030e31b8130817b07ec1d5406f8d0e323a036c76f1ee5015e11e8c90801f3804007805700da13dc4fb8e0b02d2090a036c06f1c1601b400786e70d921b143728631111e0c840618cf51c5609f407780bc8187003c705824308c23802037c06d00dd015e036805700df09ec676405780de003c37387290dca1cc402b80c3111e382a02bc06f00ae003c12186e70dca382c4478715064203343238a8880df1b24362862d2a161cc4007806d0e661b9c37286e904f609dc6838d0519c2006407387c5084e01bc67940e7803201b4007875319f21b9c3728531054633cc67385f30caa3332036c06d001e1cc43a9873301ce04043e240e78dce1ba4007842704861b94b90857b01cd01b6039800f04863934007824308f611a47154057801e090c37386c90d8a1ba437582ad00ae007413e951704ee5614227806c81cf389423a8e5680db01b407393cb19e9039e22d846919e5015e700805701ce0ab4007824301de10ec0078531001e090c37286e90af6145a077c00f0e661cc402780ef0ea6040629884cc81df37ec007824308c2382a073c00f04861ccc37386e90e6234840738d19084e1f142698d1b07c6118c216805519b1039e007824308da34aa05bc47508da33f202bc6e70dd2003c3998731012e0ab402b80b701ce02f43e284270dca017c6fc40bd84861ccc37386e90e6238ac236847b1c4202f467a40e7816e025c00787330dce1b9437487311c661f14213805f1c4d02de007824301ce11a422e80b71c4d039e7058097001e090c39986e70dd21cc422d84611c4633f405ec42709f61bd407740b785ce003c37486f50549015e04b800f04861ccc37386e90e62015c21384fb0f8a02dc05e84690dea039c077c0550821039e67382b319c1015e04b800f04861ccc398805701ce1f1405b845b0179039e00786e70dca1ba40378019017b36bc1598dde816f368c1598dd480bf08f403740579b3e0acc6e8400f801e001c7054031976619c45d8400f8e661b94365800f00ae111c07384ef09ea00c202bc23d00ae1574041800f0e521b94398805f09e61aaca85848902b637841fa880b017a31fc6838e511c6e34b428685090e19017e02b855d0106003c37386e5016e1bc427c84892a160fd40668e0b18fe02f4284805e816f1ccc37286cb0b2a02da05ec52918fd015e041800f2e1a3a9491787330dca1b2c22384ef006313dc2ca823d2d7e378472f400f801e00c4077823d017a1b9402b85b1195d015e37386e500ae16c465140578dca0c7c36681011c1618dc06692f51226015a080c2fb0dd61b941d88ac102022c62077c03101dd0406a728a5081df170c70340b7ad7e381a018c03103da37d2018c0311be9015e19d8d84806307ec6c2833b1c0d003e041845500ae382c19480830dce1b940188377001e03bc0668dfb0c1e1a2470740319c160c9c18e8329016e00c4077c7330dce1b2c00b84f50b2a2974703403199da115470089490ede1e643b380ef01b6382c6fd848902ba00c4225816509623524080836d1c1e13e4703415d8dce1bac534831a816f036c39986c90d8a1b2c30584470c62542c13b84f911e216540b98d011cb638bc6d58e49061638fa02bc327063a0c5c1d787330e6a1ca4365815d03b608341e488ab19d607cc0bd859702e636446808d75016e2ebc0d680571a4d05ce372851a82d311b46fc415f8d123784707415b8dca1a246f08e6282a319dc0a84153998a19c466341518ce6332a073c4f701cd042e37b85d727b2496c96a8dc324620ecc1d8810b0d0219fc2a78196815317640544145a76e000a09ac33506a25aec69e8123030e08d473880cd274a55c439b86652bcd03867eb8e13049a0332052c5dd02d102260f3855301c101e6052825a80d31e540b9405f995e18dc6514041974e08ec5594009801208fa015c681032d00361b58ea9036a0ca400580790e921b9c006871f0e32227c0158089095e2b5c1ce402b8e9206d438c86d1273e1b4c32f802b001a23b419583290016056c0a281512cce07c47fc8ff102f500ae3a4827d19f64bea006c1b5065223b41d287490e321b440da92fb04fa))) (q (ReplayFast.packedGroup 6 0xb0c02542d5a466057a169c2c702090b46a47823e859f04141cf82cb8486140cacb823e8593085c06b87430d7649b2163c0d7083608fa162c879047d0b0e1cf824306e6191411e42c184c61a2444791ae857f087410181f4856f0fec12142b589062e6a158c335066607a2155c2291ab608c2154c22d047608ba153c1af2466530a152d59704850a8e68e8228833f067c03e42a19a3a090214ec0390537347411f42999a3a00b20dcc39b0cc6347414c823e82cf059c3318d1d073608fc0dc8299822e090214ac1d50479060e1018182847b08f4a054031847a00c2089c23d0225010611e8040825308f40944135847a04d2070c23d01c10a4611e96aa80ef08f403b428f847a0f1a0e4c23d03910a0e11e969e84ff08f4b234277847a4f72139c23d2e4d09a611e832c84cf08f44b54265847a3fda131c23d1bc1098611e88f284bf08f44104259847a24f212bc23d1105094e11e897284a308f44ac424d847a23e2125c23d195d092611e8b4e848308f45ca423f847a2bc211bc23d16d908ce11e8bf6846308f459b422f847a29b2116c23d15b108a611e8c50844f08f45e24223847a319a110c23d13f9087e11e8a28843b08f44dc4219847a2b0210bc23d1565083611e8aac841708f45724207847a2c620fec23d168907ee11e8a7683f308f454d41f5847a29420f7c23d170907b611e8a4483d708f45d941e9847a2c220f3c23d1719079611e8a3e83c708f44f441dd847a277a0edc23d1505061611e8a3082bf08f44e3410f847a284207cc23d13b5035e11e83a6810f057c121406f847a2a6c3388a98804b08f4194806f0016026c6f080250bc2035c11e83291bc219b4ac6800b01360c7419381230256021c1ca821101f2095413e822081f34e94ab887370cca0a42012c23d00160c74194809b00de3784a05810f024604ac0438211251203e4012824306ee02da012c23d004a591c20340f982461574293818501061a3411d80f8821f08f4a05831d1fe6076c125812904760ddc1a98333021d076e121868d07fa08eca5f409b813604120ebc23d065a450a0d2c1a51a2d054e56b807c82a305440a941d18a3201f205bc083042205ec1108425003e02da0e6c1230397215c03e4167825e059a0e3c321262107162ca807c838723d403e41c187f2090a097c721066104b62b08242822b12ac12140e3905634f2046d123223a15fc800403f807e2dc2029ce890afe3b62016c05317ba00b4524812f037100b60dc805317ba00b44768b10805b00b45eb800b29ca2ada029c0530486140c0168bd70c8a06e404681af072e39cc07a405383724edcabe80f4805b06e40718bbf00162adc5ed88e5005a27840298fd708a62924588833324da2daa029c1b9001a2f745ed867101ea562c03e85dd0dee1d042d594db09222dac1749666805b06e40068bdd01c62efc0058ab7025a03d41508115048629240168db500a606ba096c1b911ca114c588940d025904565ed81b9001a2f747388b6a81c7002c55b81b9001a2f744728665040e07044f080e3035e00b42d2841f0c92559444082431b6a157417781150b56493a0e0cbdb037a29240748b6a807334f454b8235007106e611e8bde801f003c13f41b5801e35ea0d9c00f27cd069600783b88333003c3124197801e42aa0b4c00f0531056e0078d088263003c41340ef801e1cf2073c00f0dc503262d0807c816f07dc1cc408b87620abc1c4407d80fa022c0b4407d81ce01f4aaf8d1d18d101f603e80ef01ce1d2c05b83950262090c10883cf05f6056c99582590192326431f8c3482b701f407795cf048501f60ad80e7016e03bc098807d256105ce356824280fb4cac2d4874b0e3a0e541218343042201f41ae835b12ee132c16a8d8c82d71d2c1ca81d70d9e4ac20adcd1d189104c6073939701162f540738705247a2f9c077810d821a090a096c39702d503be073950101de022c5ea887901ce00340458be70ce22f92077c00b01ce54040b980ef01162ae4073857901162f5437c8b13016e1dcc28a8be305065152077c08b025a039a045c00b01162b9c07794f5154903be077800b0262022c55280e711da2bd404d808b02622a9407388ed15ea05ccafe82428263022c00581308117056c085808a82b7039c0cb88ed01ce065c491819702b6022c12180e7072231eca108c9882b7065c04580e7033219140ad4199832e022c0cc83b10602039c4918243034a4d5c2fa86bd2a3231e20d2c0b707ea0fec1fe8c3f109e29c20ccc0e70a2a02da045c199028a039c0cc94f50115066607781979a3a2d1a0c8c63f048503be073819101de23b465a40ef81ce056c05b819101de039c0068a85037a314c27e9597011506460778197033205cc12185030d2a3f5c3449141228618fc0c8419981ce056c0868a7881df3e84077419782e6090c2819597192505ce49180e681df05cc65a897f01ce114c65d80ef033232fa0b9c8ed01cf08f4073415d8466030a092c407048504061fe8242816f002c05b819702ba05cc006812511da04045a8412582ba05cc47680b7024a042c4e84125a46602da085c10b017d02de0b9815d024a02dc0b9816b016e278c0058ab90256385c5ea4173816e05cc11e8be882e708f45cf800b02e6065e91989c082e708f41928a1882bb057405b8be72466285a0aec0b702ba05a668e8bd482bf) (q (ReplayFast.packedGroup 6 0xda410640459a3a092a015c02b008a029c02b821f027a09dca5b8ff307ea15741258d990259030e17180b982020f1a054c0d70ce221e401640a7808a035c43a86f9021e002c0e440458016011406b408b9fae08f2022c0e30186029c1578045045a07bc0bf822e808b040c05c823d011619c402293f9015208d40ae82e08207038c06182af0416079c0bf81fa8173022c06180a7055e02e411681ef04b208bc0d392c3030e199c16183bd28b20b6205cc671055e254c05c957f0e8634343a384910d7616ac1b1838a8173001c0f6824f0171038e06180a7011609340fa8227046e002c10c8d3d046a035c33880e312a602e63338671073642dc30485d501720fd43a3830904bd038e10c8d3d035a0a5c11e40c38186029c113808b055e08dc06b86710526479432c865b1c821afc24885ab06c60e3a061cfa10115029e00580a7053a035c053808b0186038c02281030bb20a52081c0a7011619c46d840e381ae39c40db40c381ae00ac037822b014e07ec0058185066a01140ea81db047a142437c9602814f002c0158045042e029c0f680c303aa010415f40c3806208aa053c08b037a08f405381b7018619cc30b823526661ec2053c217057e029c1cd8217046e0114157823502725b9446b81231b4e4bd2052c20b1eee0492045c02b027a00ac11981eb0116088c69e82350149022e0f58335029a0e2469e96bd03f10116015808b008a0ac408181290306038c2544183808a0ac4045810303060d740f2418385620514094c35d03e9040e015810304660e3410341278e8619c406b4103811601141cd82af02ad038e07181f88117011401581eb046e05140f440458056002c082838d041900ae005829b03060a840158045066a34f4081808b03f5040e69e83350206487404581288207022c0ed402b8306011415382d50056040ca5b81dc805734740f4923124b64b546e180bf07620ecc2da81270055040e15f8235038e5cdc08182e30656249411e42d5854e0f5c0c142a78306079c01d82a684bf16ac0a94183835e011401681178a125072022c00b008a086411b811704be2a5a08bc045022e07d40d7946707ba089a08bc045001608641fa823705aa34f2022c3f50016060c08b81e7041600ec0fd81e70732197c0228608822f045c1bcc00b0535045e0c183790cc60e6ca33811707bb0ffc075823c822f045c0f7437986f20f6e68e81da86f30fd415f82d5846a08ecae4823c857f34f4150418386f20f6c0c182bf2942076a0c1c00b05aa060c68e810e87b70fd4a61801904060c8c2b4942286f3002c0b1837903ce0c94a6143798016058c1eb83791c2e09021ebc00b02c62a5c00581630cc604ac1c2c265022d060e095818286ab34f41bc8354852f1404afd892f0d460a5c2f9838509810f4e0e882050aea0cb429d840b022304441de43d193260b62100c41904010f1e1708924814b015c1258fd9293e487411e83f52ae2035c05281b68613125418495c084af0e5412b80ee8787080c0ee42c38cce1b7416189a11b810f063a984cc877f0d1428e830f225a400c2bf912687230f047618391060a44ba1c8d4ed0e5a1caca4583910ea6450418691251aa60f84b2880d1077d0f06a76872d0e560e44003830507823ae475e875305f23adc1f083bf2ca10f0600394ed0e5a1cac1c882f10616447c89483e1089e1d4c1dfc3bf09a6016c22987ea877f325c9d28426864f16e407a4305864e0c1418b8ebc864f0c9c76143bd85b2574403e43bb90f2043a1dcd435110a06ba1d5d10b062244321d4c2ef03f10e9e9ab80d68283407c8e0857f2365044608889930282232a1d1ceef0afe3bd21cec92b01ad0e66969823c871b577c06b437b83ba079ca0d824086f3077409581e6855f0abc1bd837904ad0abe00585a9045a07bc1138d3d066a1cec39b83890762045c157822e86f31d1435c8378870f00b41258fa103b50dee2d7825686f347a406b4375812a0b62168c23b05a10dce96080d686e3523c0ed436f8016058a1a2c34522650db60f5800b04660534082436b82620ce2058c0b11d9602b2096c12d248d0d8e0c382de86c309240ed92db0481026e04d874085930b240c2435f820248721aed26d01ad0d66338822286a33bf44498e8e869f18ac0db43498bb217e49ab82e104fd0d1689f857f200d0d0e15892ba8683590406b433d840a071219dc1851c86057a19bc18705b10cce158834e866303d40ac8ca0865b0744102853c865706dc0ac823c864f0c3c8a043238b620b9ca1a42c981360b22121c43504850c8621b8242863f115c121431788c2090a18ac45f04850c4622e8242861f118c121430d88de090a185c47b04850c162348242860711dc121430188ca090a17cc46d04850bce22d824285e311d412142ef8a06090a176c47104850ba621c824285cf159412142e38ad6090a170c645048506a62be81a880fb165c03e42df8b3201f216cc59b00f90b5e2ce807c858f128403e419d833a01f2161c52100f9095e2d1807c840b167c03e41138e3e01f2044c4e90111038605a80e0800b0364002406189f20182022c00d02250056022801480b3023c02c40ab801a02aa0d8d48b1dd9033e03281b0800b033c00240af86b2109a02cc059015d08062ba853a82c7035c163810512420b1433e867b04320ab412b83b30762081410081628097) (ReplayFast.packedGroup 6 0xa400c8087048207b402082e70fca0744a9a8dfe810f021c9698370810f00640e88dff07ea554c1ed40299a3a001c1508029010e0e6c1bc80190b4e055c0164087847a00a41bc83db010e0064120823b0b4e10ccb04887915961b4c36e866d0c1e0d3a043c3db07320de2037c10f043e1be40934047800e0a62015c02b000e0a6411e80192466043ca47800b040a0744b04815e8057001c0fa9233043900a668e8007004f00b4919810e80370064b0981c2802707ac1e18086800f001c009801b2012092200dc0070036004c01485af00560bbc80484a8803700641cf8013000e00a4013800b01ae006c0b187e1047a176406b82a31a1a011a00dc0d70b5e0a8c24a91d106c1004e00c8013000e002c14d857506860cb2009c0070052009c00580190116006c00980d705920ac403783f5083e0d2411e406f8032035c0e881cb02460d4c09b8235013635a4248823d250208ec03740138036002c0458019000e00a401382690546029414d82b1008a0fd40e58013069a55c200dc01903a237fc1fa800b011600a404b841f003608f204bc019005209a40e88dff07ea0a8c26080970301022e013808b0052029c1518269056e029417083a6814f0e4c089801919be002c0b18029000e0ac400c81d1040a035c2ec9533046a0c742a1828b2bf619740188491066e35b2023c24b1ab612a2012c01901c2029433883bb0e8216ac2d7802500be0264aea4045854a01dc260401b8692035a009c00b047a001c00d8013045a53941184013801608f4003801b0026057ca7280f8803700640ed95771afe0b9a009c23d0032158c6bf82b6800f035c02280070836094a003c045000e006c06b8669004e00a4009823d06ee0b841349357056e0382022c0290089006e0138029002608f4005801b020a09fc69e81ea803700a4003801b0016009c009823d05960b84086817d03b500ae17385ce803700640138013073e19aa009c01302c1001e01480270032006c053802b04d2038c0748047000e0742074c01b005200ac13480a7004e0064003820481c734ec08940478052006c0158269014e009c02380078b5e01d40034047804e04c4014801b005609a400c8047012a0ce2023c0270262006c014802b04d2006402f9347067100ae01387070032018c089820503a2038c02f802b008e13e406b81b313c9038e00c80270036018c0e882050226029c383809506d609c41d0834701c656c40e140e383a2081441981a30a820c4c0c0400786ee001c8a540a78052009c00c967502c1018e2d78075227d006e0138029003216947c78493003200a41cf806301ae002c18e8163072608f400d8235051a0a2cafd8a250061018e11e8019073e00a403181db07520a92031c0290032002c167823b073e006e00d8d3d04cd00a6013800b003224840318e1b0b4a0e7c0538707005209c4493801d02da108a053c063004e19846eb80191c3608f433680a700160b1411d833280c7018c0138329103e035c922800b282e08f405382a3053608ec07181e9057603e2071d643014e035c96d82910e89018e031924500162484a0b823d014e038c17c8357045a0aa46f940e381c20adc1ce823b06750386152822880c7035c0058921282e08f41d380631f05029e49083da804f06dc06b80271242029caee81da814f029ca0b8026814f06dc06b823d0dee19dc3a088610521009e00c868904c6009c2ba80a7136a02c60848018814f0064013857504c61a240eb402784c61a2400c8027014e20340eb40a784c61a2400c81b70dee029c3e9805707a5029e134832b2389009e1318689036e00641cf80270c92113c11e832b0582472c174831511be092a052c2a50495026e10283d080c70adc154405f83a20cf202bc5af0e8100e610281d1022100ae06c9238804b16c40ed40198016006411f86f900ae1a542d8809a803300941bd8025066a006468e93bf021d006668e8018804b0a8401280392e22017c012802b063a0e54108808307e2084a02fc02500ae1a540158063047a0ab41d782e1014a017c21382690d4a084411c9357209603c41838a2480c700ac02b80e101ad009603180570d2a00ac01280a701ae03a407180b104a207ec24992db03f903a606b80a7004a015c34a806300560e5409a83a88163018c02b8695004a038c2f080d700560b8c7f9812301d24a2412a8493016218041fa921d06c102c610883950e561cdc33280b103b103a61088395274a55c439b86651c3e0fc2071c057036e02de0c88e72814f009402b81e705c60bbc14885ce804b018c053823501ae266c02b86950056020c14482fb004a1a8c13080e90a0207ba053c06300ae00ac05380131a7a06dca7f824080c7018c0528057047a185c0db802b014e0ddc0038aca814f0ac499480b6814b015c11e82e11595018e11e823b07b5015e02b80a500c608d41aa40a5805649140224063801600ac022892100ae035c03180a7042e061411a92db014a0834252823c814f029c031c1b7008a002c015892101ae0a0c031963a814f002c10b8045005624840c28057046a035c053823d129e09cc1ce40a780264b6c106405780560114a0b823d0016015c105892103f608ec0dd902b0af641d202bc045005606ec8158045005606eca0b823d02022484922800b065214bc14783f30a52249411d86b90d820cac140802904ba)))) (q (q (ReplayFast.packedGroup 6 0x7617785d28013001c1ca874b079e0074004806304fa0f24014932b272e0c1400f8023134600aa011c97702e5002600383950e960f3c18e8007003a1d2c1ca83c9079e0bac38e8009009e03fc0bb81cf1136024406f939713950026003806300524cac00493970636008637a80208013001c3a5800900c600741ca83cf004606b401483af084e21a40138f512062448c4c79728804f0c3475e913f00e240da00fc007003e1d2c1ca83c9027e05ec9cb81f68047001c07d80ad24ee008c9958026803b001ca80800700de16a41ca874b0792002c014871d079600240b5808701b607cc6c696f302ee022c01a825b003a03dc04b4035800e1d2c00483950792021c0f985a92de6022c38e8d8d02ee036c022932b005200e468f80350dea025e42f803c8117001c2d4874b0226095c26382de8073001c38e85a90e960e541e480871b1a05dc0f996f32656036c22892451d96002403783cf0116130c2638039034a0c9c70883cd0c361272045c0070e3a16a43a583950792021c6c6817703e64cac06d845100120efa043c0070e9601141ca835a80e30784245404b800e5404003804b00164cac020812100e203d405b8aee80e3001c005804b00521c742ae8071010e48745694041800e1c743a58329008205e41f886b4810f0d5c03bc00700eb1c742ae957680e3001c005804b0e3a1574038800d024255da038c04b001600a4069876a80df001c3a5812f02d1018ea80800680bf4cac003404b800e4cac025405d85d223ea02bc2ef2aed014e00392b10da2558a025c04b00a6002c02b887915de4edc07a405780160dfa029c007001600343308ae920c2375a025c94f000e5404003871d0aba002c014804b05de030cabb8ada8097002c0148ae30202001c014800b15c62bbc023c52d0e39010600388ed008101169cb80068083001c99583b6807700ec18582f9062e3b5a01dc03b1dc20c7c775403d807a0104022804705e20e8c7464047a31a15fc80a404586160be4029404180820c2c17c8ede80833bd41789192807b0d44038830d028100ee186830f231500e601c8edf1dea0c7c774403980720c3418791888073464c18891a280630c14015c0131d7100a6aaf800680270c14009912e804f113c0b94025872e001a00dc0070e064c1c4de8a62803316c407a4013861644a2003c019000e02541299347291e017a003c00b0036006401284bd004a006c075802502c6001c013801b00321d3c134802900260cb42d780751c9646ec2c687b700820d04043810e802700a4013801b0032050c09b802b082614e401c8269000e1d3c012801b0cce16bc03a81a91c9646ec80e80ef0f6e09940c68013048100ae00c8147003604dc5b88123004a058c33393c30c0d00a6013801b004a199c00c802900ba00ac29b84bf1ab100ae2ae826900560fd4031801901c212ec248805f0b56173a015c01b003200940e588c920ca098c02b4029804a093c00d4027804a006c00c839f2e620f1484a824f02950096005801b000e009401380b1044d009e003802504320064016824d003612c401380ab005600ec08a4027804a001c0548232804b009c0148031004a00ec01e80e100320a940228077021e0fd40e69450807b009c0148031004a00ec1ab82a280770064102801b2d920fdc2f18039007900960148019004e0744102801b004a0804134402585a600a401d80d7008e06dc0188019004e006c37c802508323c0cac381ca807700c401d81da808f009c00c860b0dee035c13185dd0cae12446e2805e8063009c0188019003608140e880470096067c23e93eb004e012c0ce80290032022c0a18019040a072c0ec95ab00dd022e0138019040a001c00d81d1008e02ac025819d006206fc19681cb02f2083c03780dd0ab501be00d80192b3e170c02f404b804e00a400c820503a2070c16c96d91bfd00c600c802703a2006c01884131bfd00c600c8027040a074401480310096067c0a982d909e2062c0e78fb72cb9012e00c801b004e08140e8804716fd00c600c8027040a0744018804781220dd2018c01902762dfc00d402b854616bcac491d1005600c2020c24b06e6088a01dc10f2af6092a018c1b72b16035a015c01b0032035c0c483590ca20aacb4084a4805302c400d40278096001c00d8019291e094c11f8387064a02ac087401b8036523c0058027003608f40ed8241047e0b4469e402786de009c00d806f291e00a412040278736009c00581630032169c00d804702ae09040189588804f00640b38019075a009a00dc02b0032009c00d83d2805700640e88961004f006c1518041005608f417080470036009c114822305ce16c40059435055206e41104027804e08f401585f306ae00ec0058115098209040ed823f0566289201dc00b06ae08f401582e1008e058c08a80a500760902013c007022a009a020c23d056e0e72015c01b047a035c9ab82b7054500a602383250056198c1c2401b8052002c04b801b0082022ca47810e81370b9ca114097805200641cf800702be0864191823e80370de4003802900320e7c00d8291046e09041e180cc8037001c014801b0df2009a00dc01b030e4b0a045c3b3064a0f0a043c325048101be020806f064a012ea4782408083001c01681e3249208da014c379000e0d2c00c839f047a035c014816700960db2014c23d0696) (q (ReplayFast.packedGroup 6 0xa1c144826b00f1002603580510e5e1cb4056884f114a03dc27d83e309220a7c45a80af0c72028c15c81ff031e061c16385890039000e05680170aba002c004804f0116000c0128047020248745779025141d000e00580ad0116182c00b855d008601642e9800301350166152802c8007080c00189d2809f005c177802500960bbc02380591502013ca5189b680b3040400b855d001614a41f9850904765cb2021c0170aba002c05c85cf0b6200a2004c2ad0086004c05680170aba0bbc0048059004b2d6ca7a8ca0801300b402f85b1004a002202cc2ef00b2042c4ec4059802e157402c804b004d01660809024808702b400b855d0016004c177804300b2271443e86fb286a080c3a185b703420ed2061c00b0242004a060c071002d022e025801680eb0c5c88b406d87563ad200bc0130116005c036405385de014a036c07500da59440608303062a44ba060c07500da59448958317228d01b6045807500da448418f912b08a2272c889406d811601d40368315223611444e5910a817b1d4c5cd81c4816f047c08e80e680cf0d5c17789fa8043091c010404180d6573200bc041002d018e03381010382018a003c391000d002600483b8801b003400340b38166001a05ac009048902c600487f8815b3a74003407b801201ea055c0090a3d02a69838006814f002406340a5a47a001a04ec00923e5026e00489c2813353b400340979e96001a045d48b000d021ead4800681070024a3b407780124f8203ac773000d01c62bc800680df1c14003406b8e06001a034c749000d00b6004802c80cf00240d7406580122f0a031c0091781017e00489e680b70024197405980122afa029c00917e1014638c8006809f0024527404b8aee001a024c009082d011e0138a028083001c1cb85770081005e0038ea90012001c2bc957d0882020c91786d1091e200400b83e101ba032c06d87b903620cbcb8188a50b02188c0a4404181060bfc40080cb01b606c201cc07d05b213c44554013800e004c2bc8441010655f4917892323ee1b4c40080c1002e1cb406580db038a1f040d88345037e5b42009c00700960e44004804f2252004c87b8049008e000416e804b06ce00e4020817102ee3f0c04f8fa7020e0224920913e809f012c1b38047000200e402087532266004c87b82dd0092013c75e817102ee05e47e1809f1f4e40dc08388dd03be0654272913e809f001c02580730721012e00483a52221004e0038047007201042bb827d1d7a450400982f1223e59441f0801b2a2d012602080ed01e205e481b4047801200e413c8ebd008e09c48a0801305e2447c4fb806b2221011e0038279072209e404980128073001c01c8e9d11da012c00380090082011c0b88fc302ee3e9c0839073009205e481b81df007223b474e800104360144899804f22520f6406791110aa603f489f404f800e000402080470072450474e9205056a450c89f86110031011e0238284807300e412e82850012013c89990730072086c033804102e205dc0bc8fc31f4e40dc0ef8049020e014c02c912907b2064c06791110f1e154c175858f227e0d9c05e4059800e00240299141008205c47e181771f4e041c839804900fe020402791330072086c033857700b202cc3f59111223e345c2f983d5055a01a202cc007008215dc90289432ca2450c3028045223d014e6e38038809f1d4c01c825d009e014600380410ea644a42bb9141060a014c30a82f302e205dc0bc807f1eaa03d488f8fc31f4e40dc6f48321048612c4072404f8502027431940398002001c02380390e0609c48a08e030016013c88f82f3225206d4028404f800e1c0c138804100fe15dc701800b032e45a201cc0070012011c13d90f7008205e481b80f102e23f0c0ef81771f4e01948a0907300960d9ca76826d0b1e1cb43c792cb1a1e39ac7aa80532266013c880912909c606ac16d914321a6444470c94790071013e00480530e5a1cac0208179206e05dc88f84cd05e634dc02791291212150c15a94792c0244fa029c007008215dc6f58753223e0bcc894404b800e45040208577012644a4179911f0dea347c8884047800e3af402085770722450400982f10126447c38180b3084e1fac38c805b0e561cb43e24041800e1dcc020913d2ca2447c1769140808b054408083ec808344f48948301228100e61a282de806b0b8c0e090248057002408581ae805300240d78c711672051456d4027801248cc0d74023800e23b45964009800e540401480090082009c0ff802b003b026c6384009800e00740038035016a009c10a800900b21c740ba81ff0082026c00380b50bda0024025871d0aba283c0118a811e0202649f18038806b010402f802b006a3284198810126ae32aa01ac007004e07fca9b871c803b009c0ff871d0aba0072013c041004e0fd401a81c1020200ac01cc009009600e450d941b194100e6003800900961c742ae805313f6221462740358056001c0148041004e0fd43a5899f00be012c6388c8914ea01dc1ab82f9188a0af40298c82804f00ac01480270082017c6448c710b625454646402b80be0bbc01a800705de01d2013c0070082002438e855d004e00ac90e8a0e8057017c177802b006b02dc07a402b808e001a013c00700961c742ae9024804700a40258a0f025631c200fc6f70df203d2004c2110011) (ReplayFast.packedGroup 5 0x7c400c80510e5a00847b7816501b600c4012c7531aa600f416f40218006005c00e806b00a21c8402580710032046408d819901ce178427d806c803b005c0388019012600c200cc00302e2005a008c7530066046c27d8aff007a0b5a004c6f90a1216c42ac4005889e114401980db02c9000e0608003000a0044054872b0bc2180400c8b8f0e5a1d4c03587210012005c6a980d108922dfc05b82df086615743f2401980060044004801b04f200c2008c0030012093c00280210022005c025800d0aba002c243844f07d6004c39b87390cca02f40a7812100ce1444a04801c8023008400482790026009401380110031009e0128009004209e4001800d1396200c0268018804b00944dd914b062e44b2012c0752219008601880030012093c006809308a201241434009802e000c05980092a7a0c6c0bb86030c12015436880510e5a003406080870dae012c0ad8085007e061c5b883f5000a00842c2819e8043005c2ae921d003b015c02340098182000c0598005001a005c2ae872b0e6e1ce4333866500a21b44009860507ea012c010831b02ee15c490e802700cd00160608029000600140598235001a002c5a687df15dd001607a8003001a4edc5a6925b0cee32aa001c017000601c4004801d000a0094650802985de004a012c0f5020205649a440058012000c00b801f00e2005c2ae85b100ba0014a7a8b56803b002400b80710116157400e8023805a01a490e80630cc2546a00ec0090006005c038800b003a0404011811701ea05649ab8aec8047005c0388009003a040404580030aba487407a8159059a007400b807100120404001855d243a03d40ac9357057a0294367806914fe05a48128a0c803b007468e8b48803b002c00e94f515d1007605286d30012005c038808b000648c400ac5ab003e16bc2d8801d084e312c1ab8035038213043ef83b10e860054892401d819201f40c392cd1721002600b807101160024007c01d001e53d4635401d80d22ce4a8d81150cc2008a007c00b005653d456d40098116000c00f800b19e200a2002c0170aba0d7a001c0c1015a182c00180c300260d5c1778065017e2cd2001c0170096000c00982ef0012002c056806b00a21cb43958f8f0e5e1c8400b855d000a0cfc00e804104b60094021804f051205dc04081d3030e0164266805b01be066c007803680b71244163858901aa31c202cc06b032e0d92027c72d0e56029c024807b00b63cfc09984110141010e0568281050a03fc02d402584de38a4319401d8fd60f02002c06b00a21cac0568017001605e41078209003a012404e8e4f000a0a142f48078803b01ac028872b0016))) (q (ReplayFast.packedGroup 4 0x13400980f50176001427582e501e605bc0f081df1f8d00460018017001f01c4003400d8006005c038800d000e0bec001806f014a005c038817104f60df405a8451002601341d88052801b000c03780a5002e01c4006800f1d8a43f48a6817102ee05e47e58fab207a041c0788099229e1cb4008844f07d616bc05e401180063f2c8a68367226202ec044802d05fa0cc2007c00d002e000c03780a5009601c42ae8151008a0fb405c89250a521424198400d800601bc00b80710132001c04382810e5605c403f817704da180c1c08097010600fa004c72d13f1001681990390aa63ed2001c01700e2001400b8003001a05542ae800f0022006400a8009169100660078005002e012c006855d004500560078011002e001405680a50dda1b4c025800d001634743a2801515d1003e00b8005009600340074011820200140018017015a05542ae800901ea175c0ac80050006005c0258171015a0034005801100321ee414480d905ee0594a1d84d48033003418c827500ee03dc8ac4011a65a0a12002c003002e01c40088005003200c2008c01d002e012c03880190006006c0088633044a059400984fb00750046001801700d6014439681f1003a01c400d804b003200447b7816501b6009200ec003003a0bd403b401d803a01ac00b800300e2) (q (ReplayFast.packedGroup 3 0x1600b80710002001c05680170016012c0148047001a001450d812b15f1001600080ad002e012c01480470202005c000817100960014003800300de0264138807f0102478c1c1872d2d360df4ac294bb00c242f41f487eb011a00e2006c001015a005c0258029008e05e40bb80070aba3e4405581010a5d001e0598279003500160008003000a09c400d4005802e05e40bb804b000a0244017808f012a20a41b28e05099e2062002c001000601bc138807f01890006001801700e200040398006800300042d5801f0e890006000800300de029434440018006005c0388367001a00440b8809f04f205e400080b508a2) (ReplayFast.packedGroup 1 0x6005c0078001002e00140b8817702f2000c04c8271070600241be80b120f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39017 : (runProg 6 (evenMask 217) (s39017,get4 s39017 0) p39017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h48 h54 h58 h61 h63 h64 h76 h84 h92 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R (R Z7354 u28 28) u92 92),(R u1 Z3 1)⟩,⟨(R u48 Z768 48),Z5015,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1731,(R Z5659 u117 117),Z1731,Z1731⟩,⟨(R Z2607 u116 116),(R (R (R Z6550 u28 28) u92 92) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4304,(R (R Z7534 u31 31) u104 104),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5282 u107 107),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1848,(R Z5775 u117 117),Z1848,Z1848⟩,⟨(R u63 Z2843 63),Z6766,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4476,Z7717,(R u71 Z368 71)⟩,⟨Z1197,(R Z5413 u117 117),Z1197,Z1197⟩,⟨(R u48 Z2044 48),Z6018,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3034 57),(R (R Z6891 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4643,(R Z7795 u31 31),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1390 u92 92),(R Z5536 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,Z6304,Z2313,Z2313⟩,⟨Z3386,Z7033,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4100,Z7392,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5048,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5682,Z1756,Z1756⟩,⟨Z2655,Z6602,Z2655,Z2655⟩⟩,⟨⟨Z288,Z4340,(R (R (R Z7592 u28 28) u92 92) u104 104),Z288⟩,⟨Z1049,Z5317,Z1049,Z1049⟩,⟨Z1899,(R Z5804 u107 107),Z1899,Z1899⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6812,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,Z4508,(R (R Z7744 u28 28) u92 92),Z436⟩,⟨(R u84 Z1221 84),Z5446,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),(R Z6082 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),Z6928,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z638,Z4704,(R Z7823 u104 104),Z638⟩,⟨Z1585,(R Z5572 u93 93),Z1585,Z1585⟩,⟨(R u126 Z2382 126),Z6372,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z7122,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4220 u107 107),(R Z7454 u31 31),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R Z5223 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,Z5711,Z1791,Z1791⟩,⟨Z2674,Z6664,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4387 u93 93) u107 107),Z7631,(R u7 Z317 7)⟩,⟨Z1105,Z5350,Z1105,Z1105⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5833 u117 117),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R (R Z6845 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4555 u107 107),(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),(R u76 Z478 76)⟩,⟨(R u121 Z1270 121),(R Z5469 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z6180,Z2187,Z2187⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6973 u31 31),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z680,Z4944,(R (R Z7846 u104 104) u116 116),Z680⟩,⟨Z1642,Z5602,Z1642,Z1642⟩,⟨(R (R Z2451 u112 112) u127 127),Z6428,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3545,(R (R Z7251 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4266,Z7506,(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z5256,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1824,Z5744,Z1824,Z1824⟩,⟨(R u126 Z2812 126),Z6708,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,Z4432,(R (R Z7655 u31 31) u104 104),Z334⟩,⟨(R u7 Z1141 7),Z5377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z5974,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z6861 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4598 u107 107),(R Z7778 u31 31),(R u76 Z522 76)⟩,⟨(R Z1338 u92 92),Z5500,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2244,Z6244,Z2244,Z2244⟩,⟨Z3325,(R Z7003 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),(R Z4982 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5626,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),(R Z6488 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R (R Z7310 u28 28) u92 92),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R (R Z7358 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),(R Z5023 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1739,Z5666,Z1739,Z1739⟩,⟨(R Z2612 u116 116),(R (R Z6560 u28 28) u92 92),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4308,(R Z7557 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5298,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5780,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6771,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4484,Z7731,(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R Z5429 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),Z6036,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6900,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z605,(R Z4679 u117 117),Z7800,Z605⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z5545 u93 93),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6316 u31 31),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4112,(R Z7418 u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5054,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z5693,Z1760,Z1760⟩,⟨Z2659,Z6632,Z2659,Z2659⟩⟩,⟨⟨Z294,Z4360,(R (R Z7596 u28 28) u92 92),Z294⟩,⟨(R (R Z1074 u93 93) u117 117),Z5322,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1920 u117 117),(R Z5809 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2913,(R (R Z6819 u28 28) u92 92),Z2913,Z2913⟩⟩,⟨⟨Z457,Z4524,(R (R (R Z7749 u28 28) u92 92) u104 104),Z457⟩,⟨(R u84 Z1226 84),Z5451,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6092,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3200 126),(R Z6937 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4716 u117 117),(R Z7828 u116 116),(R Z650 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5577 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),(R Z6382 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3488,(R (R Z7134 u28 28) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4236,(R Z7460 u31 31),(R u1 Z43 1)⟩,⟨Z897,(R Z5238 u107 107),Z897,Z897⟩,⟨Z1803,(R Z5717 u107 107),Z1803,Z1803⟩,⟨Z2683,(R Z6678 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z321 71),(R Z4400 u93 93),Z7639,(R u71 Z321 71)⟩,⟨Z1118,Z5355,Z1118,Z1118⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z6849 u31 31),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4566,(R (R Z7765 u28 28) u92 92),(R u76 Z482 76)⟩,⟨(R Z1282 u93 93),(R Z5475 u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2196,(R (R Z6194 u28 28) u92 92),Z2196,Z2196⟩,⟨(R u126 Z3301 126),(R Z6983 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z689,Z4954,Z7850,Z689⟩,⟨(R Z1655 u92 92),Z5609,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u48 Z2461 48),Z6446,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3613,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4278 u107 107),Z7511,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z5263,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1828,(R Z5753 u107 107),Z1828,Z1828⟩,⟨(R u126 Z2818 126),Z6724,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4447,(R Z7659 u31 31),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5384 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5984,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6866,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4604 u107 107),(R (R Z7782 u31 31) u104 104),(R u76 Z574 76)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z5511 u93 93),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2250,(R Z6260 u31 31),Z2250,Z2250⟩,⟨Z3352,(R Z7008 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),Z4989,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5630,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6508,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7325,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4068 u93 93),(R Z7367 u31 31),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R Z5027 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1744,Z5670,Z1744,Z1744⟩,⟨Z2620,(R (R Z6568 u28 28) u92 92),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4322,Z7577,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,(R Z5303 u117 117),Z1030,Z1030⟩,⟨Z1871,Z5786,Z1871,Z1871⟩,⟨(R Z2876 u127 127),(R (R Z6783 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R (R (R (R Z7736 u28 28) u31 31) u92 92) u104 104),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5434 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),Z6056,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6913,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z618,Z4686,(R Z7808 u104 104),Z618⟩,⟨(R u126 Z1539 126),(R (R Z5553 u93 93) u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨Z3425,(R (R Z7072 u28 28) u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4192,(R (R Z7445 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5206,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5698 u117 117),Z1764,Z1764⟩,⟨(R Z2663 u116 116),Z6644,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z298,(R Z4374 u93 93),(R (R Z7603 u31 31) u116 116),Z298⟩,⟨Z1079,(R Z5330 u93 93),Z1079,Z1079⟩,⟨Z1924,Z5823,Z1924,Z1924⟩,⟨(R Z2928 u104 104),Z6826,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z464 u12 12),Z4536,(R (R Z7753 u28 28) u92 92),(R Z464 u12 12)⟩,⟨Z1235,Z5458,Z1235,Z1235⟩,⟨Z2164,Z6116,Z2164,Z2164⟩,⟨(R u126 Z3204 126),(R Z6950 u31 31),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z654,Z4925,(R Z7834 u104 104),Z654⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z5582 u93 93) u117 117),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6400,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3500,(R (R Z7178 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4244,(R Z7474 u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5245,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1816 u107 107),(R Z5723 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2731,(R Z6686 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4408 u93 93) u117 117),(R (R Z7646 u28 28) u92 92),(R u71 Z326 71)⟩,⟨Z1125,Z5361,Z1125,Z1125⟩,⟨(R Z1973 u104 104),(R Z5863 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6853 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,Z4572,(R Z7769 u31 31),Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5482,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2204,Z6208,Z2204,Z2204⟩,⟨Z3317,(R (R Z6993 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z700,Z4958,Z700,Z700⟩,⟨Z1659,Z5614,Z1659,Z1659⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z6462,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨Z3641,(R Z7283 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4291,(R (R Z7525 u28 28) u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z5269,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1832,(R Z5758 u107 107),Z1832,Z1832⟩,⟨(R u63 Z2827 63),Z6748,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4456 u117 117),Z7675,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5388 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z5996 u31 31),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z6872 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4615 u107 107),(R (R Z7787 u31 31) u104 104),(R u76 Z581 76)⟩,⟨Z1379,(R Z5522 u93 93),Z1379,Z1379⟩,⟨(R u48 Z2259 48),(R Z6276 u104 104),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3372,Z7021,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),Z4997,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5644,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2564,Z6520,Z2564,Z2564⟩,⟨Z3696,(R Z7334 u31 31),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4080,Z7382,(R u1 Z18 1)⟩,⟨Z811,Z5034,Z811,Z811⟩,⟨Z1752,(R (R Z5676 u107 107) u117 117),Z1752,Z1752⟩,⟨Z2631,(R (R Z6584 u31 31) u104 104),Z2631,Z2631⟩⟩,⟨⟨Z267,Z4331,(R (R (R Z7588 u28 28) u31 31) u92 92),Z267⟩,⟨Z1041,(R Z5308 u117 117),Z1041,Z1041⟩,⟨Z1894,(R Z5793 u107 107),Z1894,Z1894⟩,⟨Z2885,(R (R Z6808 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z427 65),(R Z4500 u117 117),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),Z5441,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2115 121),Z6070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6922 u28 28) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z625,Z4699,(R Z7815 u116 116),Z625⟩,⟨(R u126 Z1545 126),(R Z5561 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2345,Z6360,Z2345,Z2345⟩,⟨Z3443,Z7081,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z4208,(R (R Z7450 u28 28) u92 92),Z35⟩,⟨Z873,(R Z5213 u107 107),Z873,Z873⟩,⟨Z1773,(R Z5703 u117 117),Z1773,Z1773⟩,⟨Z2668,Z6652,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z309 7),(R Z4382 u93 93),Z7617,(R u7 Z309 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5344,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1937,(R Z5828 u117 117),Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z472,Z4544,(R (R (R Z7757 u28 28) u92 92) u116 116),Z472⟩,⟨(R u57 Z1245 57),(R Z5464 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,Z6154,Z2180,Z2180⟩,⟨(R u126 Z3208 126),Z6964,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4935,(R Z7842 u116 116),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1634,(R Z5589 u107 107),Z1634,Z1634⟩,⟨(R u63 Z2413 63),(R (R Z6412 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3506,Z7199,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4259 u93 93),(R (R Z7491 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z909,Z5250,Z909,Z909⟩,⟨Z1820,(R Z5739 u117 117),Z1820,Z1820⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6696 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4415 u93 93),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u71 Z330 71)⟩,⟨Z1129,Z5371,Z1129,Z1129⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6857,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4584,(R (R Z7774 u31 31) u116 116),(R Z515 u12 12)⟩,⟨Z1322,(R Z5495 u117 117),Z1322,Z1322⟩,⟨(R Z2212 u171 171),Z6224,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3321,(R (R Z6998 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z704,Z4963,Z704,Z704⟩,⟨(R u1 Z1672 1),(R Z5620 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6472,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,(R Z7298 u31 31),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4299 u117 117),(R (R Z7530 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R Z5277 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1836,(R Z5764 u117 117),Z1836,Z1836⟩,⟨Z2838,Z6758,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),Z4464,(R (R Z7693 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5405,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6006,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6878,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z590 76),Z4632,(R Z7791 u31 31),(R u76 Z590 76)⟩,⟨Z1386,(R Z5527 u93 93),Z1386,Z1386⟩,⟨(R u76 Z2288 76),(R Z6288 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3380,Z7026,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R Z5008 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5653,Z1723,Z1723⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6538 u28 28) u92 92),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3800,(R Z7338 u104 104),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R (R Z7355 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R u48 Z774 48),Z5018,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1734,Z5660,Z1734,Z1734⟩,⟨(R Z2608 u116 116),(R (R (R Z6552 u28 28) u92 92) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4305,(R Z7535 u31 31),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5283 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1853,Z5776,Z1853,Z1853⟩,⟨Z2848,Z6767,Z2848,Z2848⟩⟩,⟨⟨(R Z386 u104 104),(R Z4478 u107 107),(R Z7723 u104 104),(R Z386 u104 104)⟩,⟨Z1198,Z5415,Z1198,Z1198⟩,⟨(R u48 Z2047 48),Z6020,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z3046 121),(R Z6892 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4644,(R (R Z7796 u31 31) u116 116),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1391 u92 92),(R Z5539 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6308,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4103,(R Z7393 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5049,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z5683 u117 117),Z1757,Z1757⟩,⟨Z2656,(R Z6610 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z289,Z4348,(R (R Z7593 u28 28) u92 92),Z289⟩,⟨(R Z1070 u93 93),(R Z5318 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1902,(R Z5805 u107 107),Z1902,Z1902⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6814,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,Z4514,(R (R Z7745 u28 28) u92 92),Z440⟩,⟨Z1223,Z5448,Z1223,Z1223⟩,⟨Z2136,(R Z6084 u104 104),Z2136,Z2136⟩,⟨(R u126 Z3197 126),Z6931,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4709 u117 117),(R Z7824 u104 104),(R Z646 u93 93)⟩,⟨(R Z1600 u93 93),(R (R Z5573 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2384 126),Z6374,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,Z7127,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4224,(R Z7455 u31 31),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z5229 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1792,(R Z5713 u117 117),Z1792,Z1792⟩,⟨Z2677,(R Z6668 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4388 u93 93) u107 107),(R (R Z7633 u28 28) u92 92),(R u71 Z318 71)⟩,⟨Z1108,Z5352,Z1108,Z1108⟩,⟨Z1957,Z5835,Z1957,Z1957⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z6846 u28 28) u92 92) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4556 u107 107),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u76 Z479 76)⟩,⟨(R u121 Z1271 121),Z5470,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z6184,Z2188,Z2188⟩,⟨(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),Z6975,(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z681,Z4946,(R Z7847 u104 104),Z681⟩,⟨Z1652,Z5605,Z1652,Z1652⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6432 u104 104),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3546,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4268,(R Z7507 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z5258,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5745,Z1825,Z1825⟩,⟨(R u126 Z2813 126),(R Z6710 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4434 u107 107),(R Z7656 u31 31),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5379,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z5976,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6863,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4600 u107 107),(R Z7779 u31 31),(R u76 Z525 76)⟩,⟨Z1339,Z5501,Z1339,Z1339⟩,⟨Z2245,Z6248,Z2245,Z2245⟩,⟨Z3326,(R (R Z7004 u31 31) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4983,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5627,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R (R Z6494 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,Z7316,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4060,(R (R Z7359 u28 28) u92 92),(R u1 Z10 1)⟩,⟨Z787,(R Z5024 u107 107),Z787,Z787⟩,⟨Z1740,Z5667,Z1740,Z1740⟩,⟨Z2613,(R (R (R Z6562 u28 28) u92 92) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4315 u93 93),Z7561,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5299 u117 117),Z1023,Z1023⟩,⟨(R Z1868 u116 116),Z5781,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6772,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4490,(R (R (R Z7733 u28 28) u31 31) u92 92),(R u1 Z396 1)⟩,⟨Z1206,Z5431,Z1206,Z1206⟩,⟨(R u57 Z2089 57),Z6040,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R (R Z6907 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z606,(R Z4680 u117 117),(R Z7801 u116 116),Z606⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z5548 u93 93),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2325,Z6324,Z2325,Z2325⟩,⟨Z3415,(R Z7063 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4114,Z7428,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z5193,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5694 u117 117),Z1761,Z1761⟩,⟨(R Z2660 u116 116),(R Z6634 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z295,Z4364,(R Z7597 u31 31),Z295⟩,⟨(R (R Z1075 u93 93) u117 117),Z5324,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1921 u117 117),(R (R Z5811 u107 107) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6820 u31 31),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z459,Z4530,(R (R Z7750 u28 28) u92 92),Z459⟩,⟨(R u84 Z1227 84),Z5452,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6094 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3201 126),Z6940,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4722,(R Z7830 u116 116),(R Z651 u93 93)⟩,⟨(R Z1604 u127 127),(R Z5578 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,Z6390,Z2401,Z2401⟩,⟨Z3489,(R (R Z7136 u28 28) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u117 117),(R Z7463 u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5239,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u107 107),(R Z5719 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2689 u20 20),(R Z6680 u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4403 u93 93),Z7642,(R u71 Z322 71)⟩,⟨Z1121,Z5357,Z1121,Z1121⟩,⟨Z1969,(R Z5857 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2952 121),(R Z6850 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,Z4567,(R (R (R Z7766 u28 28) u92 92) u116 116),Z483⟩,⟨Z1288,(R Z5476 u107 107),Z1288,Z1288⟩,⟨Z2197,(R (R Z6196 u28 28) u92 92),Z2197,Z2197⟩,⟨(R u126 Z3303 126),Z6986,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z692,Z4955,(R Z7851 u116 116),Z692⟩,⟨Z1656,Z5611,Z1656,Z1656⟩,⟨(R u48 Z2463 48),Z6452,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3632,(R (R Z7256 u28 28) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4279 u107 107),(R Z7513 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z5265,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1829,(R Z5755 u107 107),Z1829,Z1829⟩,⟨(R Z2821 u117 117),Z6725,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4448,Z7661,(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5385 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z5988,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6867 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4608 u107 107) u117 117),(R Z7784 u31 31),(R u76 Z576 76)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z5512 u93 93) u107 107),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u48 Z2253 48),Z6264,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3353,Z7010,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),Z4991,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5638,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u117 117),Z6512,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R Z7327 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4072,(R Z7369 u31 31),(R u1 Z15 1)⟩,⟨Z798,Z5030,Z798,Z798⟩,⟨Z1746,(R Z5672 u107 107),Z1746,Z1746⟩,⟨Z2621,(R Z6572 u31 31),Z2621,Z2621⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4324,(R (R Z7578 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5304,Z1032,Z1032⟩,⟨Z1877,(R Z5790 u107 107),Z1877,Z1877⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6784 u31 31),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4495,(R (R (R Z7737 u28 28) u31 31) u92 92),(R u65 Z421 65)⟩,⟨Z1210,Z5435,Z1210,Z1210⟩,⟨(R u57 Z2099 57),Z6060,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6915 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z620,Z4688,(R Z7809 u104 104),Z620⟩,⟨(R u126 Z1541 126),(R (R Z5554 u93 93) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,Z6340,Z2339,Z2339⟩,⟨Z3427,(R Z7073 u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R (R Z7446 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z859,Z5210,Z859,Z859⟩,⟨Z1765,Z5699,Z1765,Z1765⟩,⟨(R Z2664 u116 116),(R Z6646 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4375 u93 93),(R Z7604 u31 31),(R u7 Z302 7)⟩,⟨Z1082,(R Z5338 u93 93),Z1082,Z1082⟩,⟨Z1925,(R Z5824 u117 117),Z1925,Z1925⟩,⟨(R (R Z2929 u104 104) u116 116),Z6828,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4539 u117 117),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),Z5459,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z6128,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6955,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,Z4927,(R (R Z7835 u104 104) u116 116),Z657⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5584 u93 93),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u48 Z2408 48),Z6404,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,(R Z7179 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4245,Z7478,(R u65 Z64 65)⟩,⟨(R u84 Z905 84),Z5247,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1817 u107 107),Z5729,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2732,(R Z6688 u104 104),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z327 71),(R Z4411 u93 93),(R (R (R Z7647 u28 28) u92 92) u104 104),(R u71 Z327 71)⟩,⟨Z1126,Z5363,Z1126,Z1126⟩,⟨(R Z1974 u104 104),(R Z5864 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2956 121),(R (R Z6854 u31 31) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z491,(R Z4576 u117 117),(R (R Z7771 u31 31) u104 104),Z491⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5483,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2207,Z6212,Z2207,Z2207⟩,⟨Z3318,(R (R Z6995 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z701,Z4960,Z701,Z701⟩,⟨(R u1 Z1663 1),Z5615,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z6464,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨Z3642,Z7287,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z4292,(R (R (R Z7526 u28 28) u92 92) u104 104),Z141⟩,⟨Z958,Z5271,Z958,Z958⟩,⟨Z1833,(R Z5759 u107 107),Z1833,Z1833⟩,⟨(R u63 Z2830 63),Z6752,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4460,(R Z7676 u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5391,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5998,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z6874 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4616 u107 107),(R (R Z7788 u31 31) u104 104),(R u76 Z583 76)⟩,⟨Z1381,(R (R Z5523 u93 93) u107 107),Z1381,Z1381⟩,⟨Z2282,Z6278,Z2282,Z2282⟩,⟨Z3373,(R Z7022 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4999,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z5645,Z1706,Z1706⟩,⟨Z2576,Z6524,Z2576,Z2576⟩,⟨Z3706,Z7335,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R Z7388 u104 104),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5044,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,(R Z5677 u107 107),Z1753,Z1753⟩,⟨Z2632,(R Z6592 u31 31),Z2632,Z2632⟩⟩,⟨⟨Z268,Z4332,(R (R Z7589 u28 28) u92 92),Z268⟩,⟨Z1044,Z5310,Z1044,Z1044⟩,⟨Z1895,(R Z5794 u107 107),Z1895,Z1895⟩,⟨Z2888,(R Z6809 u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),Z4502,(R (R Z7741 u28 28) u92 92),(R u65 Z428 65)⟩,⟨Z1217,Z5443,Z1217,Z1217⟩,⟨(R u121 Z2117 121),Z6074,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6923 u31 31),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z626,Z4700,(R Z7817 u116 116),Z626⟩,⟨(R u126 Z1546 126),(R (R Z5562 u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2346,(R (R Z6364 u28 28) u92 92),Z2346,Z2346⟩,⟨Z3445,Z7091,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R (R (R Z7451 u28 28) u92 92) u116 116),(R u1 Z36 1)⟩,⟨Z882,Z5216,Z882,Z882⟩,⟨Z1787,Z5705,Z1787,Z1787⟩,⟨Z2669,(R Z6656 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z310 7),(R Z4383 u93 93),(R Z7621 u116 116),(R u7 Z310 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5346,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5829,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,Z4546,(R (R Z7758 u28 28) u92 92),Z473⟩,⟨(R u57 Z1248 57),Z5465,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z6160,Z2183,Z2183⟩,⟨(R u126 Z3209 126),Z6965,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4937,(R Z7843 u104 104),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1635,Z5592,Z1635,Z1635⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6416 u31 31),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3517,(R (R Z7205 u28 28) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4260 u93 93),(R Z7492 u31 31),(R u65 Z68 65)⟩,⟨Z915,Z5252,Z915,Z915⟩,⟨Z1821,Z5740,Z1821,Z1821⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6702 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4416 u93 93),(R Z7652 u31 31),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5373 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z5956,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R Z6858 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4590 u107 107),(R Z7775 u31 31),(R Z517 u12 12)⟩,⟨Z1331,Z5496,Z1331,Z1331⟩,⟨(R Z2214 u171 171),(R Z6228 u116 116),(R Z2214 u171 171),(R Z2214 u171 171)⟩,⟨Z3322,(R (R (R Z6999 u28 28) u92 92) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z705,Z4964,Z705,Z705⟩,⟨(R u1 Z1674 1),(R (R Z5621 u107 107) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2516 57),(R Z6476 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,Z7301,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4300 u117 117),(R Z7531 u31 31),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),(R Z5279 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1837,Z5765,Z1837,Z1837⟩,⟨(R u63 Z2839 63),(R Z6759 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4470,(R (R (R Z7695 u28 28) u92 92) u116 116),(R u71 Z363 71)⟩,⟨Z1182,(R Z5408 u117 117),Z1182,Z1182⟩,⟨(R Z2024 u104 104),Z6008,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6879 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4633 u117 117),(R (R Z7792 u31 31) u116 116),(R (R u76 Z593 76) u92 92)⟩,⟨Z1387,(R Z5529 u93 93),Z1387,Z1387⟩,⟨(R (R Z2289 u107 107) u112 112),Z6292,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3382,(R Z7027 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z5009,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z5654 u107 107),Z1724,Z1724⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z6542 u28 28) u92 92),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3818,(R Z7344 u31 31),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R (R Z7356 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R u48 Z778 48),Z5019,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨(R Z2610 u116 116),(R (R Z6554 u28 28) u92 92),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z194,Z4306,(R (R Z7537 u31 31) u116 116),Z194⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5289,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1859,Z5777,Z1859,Z1859⟩,⟨Z2857,(R (R Z6769 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨Z387,(R Z4480 u107 107),(R Z7728 u116 116),Z387⟩,⟨Z1202,(R Z5419 u93 93),Z1202,Z1202⟩,⟨Z2053,(R Z6022 u116 116),Z2053,Z2053⟩,⟨(R u121 Z3048 121),Z6895,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4675,(R Z7798 u104 104),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1392 u92 92),(R Z5540 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6310 u28 28) u92 92),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3390,(R (R Z7058 u28 28) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4104,Z7399,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z5051 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5684,Z1758,Z1758⟩,⟨Z2657,Z6614,Z2657,Z2657⟩⟩,⟨⟨Z291,Z4352,(R (R Z7594 u28 28) u92 92),Z291⟩,⟨(R Z1072 u117 117),Z5319,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1908,(R (R Z5807 u107 107) u117 117),Z1908,Z1908⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6815,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z446,Z4516,(R (R (R Z7746 u28 28) u92 92) u116 116),Z446⟩,⟨Z1224,Z5449,Z1224,Z1224⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨(R u126 Z3198 126),Z6934,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z647,(R Z4711 u117 117),(R (R Z7825 u104 104) u116 116),Z647⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5574 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),Z6376,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,(R (R Z7131 u28 28) u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R (R Z7456 u31 31) u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R Z5233 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,Z5714,Z1794,Z1794⟩,⟨Z2678,Z6672,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z319 71),(R Z4391 u93 93),(R Z7634 u31 31),(R u71 Z319 71)⟩,⟨Z1112,Z5353,Z1112,Z1112⟩,⟨Z1959,(R Z5853 u117 117),Z1959,Z1959⟩,⟨(R u121 Z2949 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4559,(R (R Z7763 u28 28) u92 92),(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),Z5471,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2191,Z6188,Z2191,Z2191⟩,⟨(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),Z6976,(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z683,Z4949,(R (R Z7848 u104 104) u116 116),Z683⟩,⟨(R Z1653 u92 92),Z5606,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6440,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3547,(R (R Z7253 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4272,Z7508,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z5259 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1826,(R Z5748 u117 117),Z1826,Z1826⟩,⟨(R u126 Z2815 126),Z6714,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4436 u107 107),(R Z7657 u31 31),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5380,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5980,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6864 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4602 u107 107),(R (R Z7780 u31 31) u116 116),(R Z545 u107 107)⟩,⟨(R Z1340 u92 92),(R Z5504 u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u48 Z2247 48),Z6252,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3327,(R Z7005 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),Z4986,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5628 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R (R Z6496 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3666,(R (R Z7322 u28 28) u92 92),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4064,(R Z7363 u31 31),(R u1 Z11 1)⟩,⟨(R u76 Z790 76),(R (R Z5025 u107 107) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1741,(R Z5668 u117 117),Z1741,Z1741⟩,⟨Z2616,(R (R (R Z6564 u28 28) u92 92) u116 116),Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4316 u93 93),(R (R Z7568 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z5300,Z1025,Z1025⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5783 u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2874 u117 117),(R Z6774 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4491,(R (R (R Z7734 u28 28) u31 31) u92 92),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z5432,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2091 57),Z6044,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3079,(R Z6908 u31 31),Z3079,Z3079⟩⟩,⟨⟨Z609,Z4683,(R Z7803 u104 104),Z609⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5549 u93 93),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2332,Z6328,Z2332,Z2332⟩,⟨Z3422,Z7067,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4115,(R Z7429 u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z5198,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5695,Z1762,Z1762⟩,⟨(R Z2661 u116 116),(R Z6636 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z296,(R Z4371 u93 93),(R Z7601 u31 31),Z296⟩,⟨Z1076,Z5325,Z1076,Z1076⟩,⟨(R Z1922 u117 117),(R (R Z5812 u107 107) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2926 u116 116),Z6822,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z461 u12 12),Z4531,(R (R Z7751 u28 28) u92 92),(R Z461 u12 12)⟩,⟨Z1228,Z5454,Z1228,Z1228⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6098,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3202 126),(R Z6941 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,Z4724,Z7831,Z652⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5579 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u48 Z2402 48),Z6392,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,(R Z7142 u31 31),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),(R Z7469 u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5243 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1814,(R Z5720 u107 107),Z1814,Z1814⟩,⟨(R Z2691 u20 20),(R (R Z6682 u104 104) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4404 u93 93),(R (R (R Z7643 u28 28) u31 31) u92 92),(R u71 Z324 71)⟩,⟨Z1123,Z5358,Z1123,Z1123⟩,⟨(R Z1971 u104 104),(R Z5858 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2953 121),(R (R Z6851 u31 31) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,Z4568,(R (R Z7767 u28 28) u92 92),Z484⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5478 u107 107),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2198,(R Z6200 u31 31),Z2198,Z2198⟩,⟨(R u126 Z3305 126),Z6988,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z693,Z4956,Z693,Z693⟩,⟨(R Z1657 u92 92),Z5612,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u48 Z2472 48),(R (R Z6456 u28 28) u92 92),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3633,(R Z7259 u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4280 u107 107),Z7518,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z5266,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1830,(R Z5756 u107 107),Z1830,Z1830⟩,⟨Z2825,Z6731,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4451,Z7672,(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5386 u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R (R Z5990 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6868,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z577 76),(R Z4612 u107 107),(R (R Z7785 u31 31) u116 116),(R u76 Z577 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5519 u93 93),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u48 Z2254 48),Z6268,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3355,(R Z7011 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R Z4993 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z5639 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z6516 u104 104),Z2560,Z2560⟩,⟨Z3690,Z7331,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4074,(R Z7372 u104 104),(R u1 Z16 1)⟩,⟨(R u76 Z801 76),Z5031,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1749,(R Z5674 u107 107),Z1749,Z1749⟩,⟨Z2623,(R Z6576 u31 31),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4328,Z7581,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1034,Z5305,Z1034,Z1034⟩,⟨Z1879,(R Z5791 u107 107),Z1879,Z1879⟩,⟨Z2878,Z6798,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4496,(R (R (R Z7738 u28 28) u31 31) u92 92),(R u65 Z422 65)⟩,⟨Z1212,Z5437,Z1212,Z1212⟩,⟨(R u57 Z2100 57),(R (R Z6064 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6916,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z621,(R Z4695 u117 117),(R (R Z7810 u104 104) u116 116),Z621⟩,⟨(R u126 Z1542 126),(R (R Z5557 u93 93) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2342,(R Z6344 u116 116),Z2342,Z2342⟩,⟨Z3430,Z7076,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4200 u93 93),(R (R Z7447 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z864,Z5211,Z864,Z864⟩,⟨Z1767,Z5700,Z1767,Z1767⟩,⟨Z2665,(R Z6648 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R Z4376 u93 93),Z7612,(R u7 Z304 7)⟩,⟨Z1088,Z5342,Z1088,Z1088⟩,⟨Z1928,Z5825,Z1928,Z1928⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R (R Z6839 u28 28) u31 31) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4540 u117 117),(R (R Z7755 u28 28) u92 92),(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),Z5461,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2173,(R Z6136 u31 31),Z2173,Z2173⟩,⟨(R u126 Z3206 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,(R Z4928 u107 107),(R Z7838 u116 116),Z663⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z5587,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6408,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3503,(R (R Z7192 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R (R Z7481 u104 104) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),Z5248,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,Z5730,Z1818,Z1818⟩,⟨Z2735,Z6690,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z4412 u93 93),(R (R Z7648 u28 28) u92 92),(R u71 Z328 71)⟩,⟨Z1127,Z5367,Z1127,Z1127⟩,⟨Z1975,Z5866,Z1975,Z1975⟩,⟨(R u121 Z2957 121),(R Z6855 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4580,(R Z7772 u31 31),Z493⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5486,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2209,(R Z6216 u104 104),Z2209,Z2209⟩,⟨Z3319,(R (R (R Z6996 u28 28) u92 92) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z702,Z4961,Z702,Z702⟩,⟨(R u1 Z1666 1),(R Z5617 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6466,Z2507,Z2507⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4295,(R (R Z7527 u28 28) u92 92),(R (R Z162 u12 12) u20 20)⟩,⟨Z969,Z5274,Z969,Z969⟩,⟨Z1834,Z5762,Z1834,Z1834⟩,⟨Z2832,(R (R Z6754 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z344 7),Z4462,(R Z7679 u104 104),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5394,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z6875 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4628,(R (R (R Z7789 u31 31) u104 104) u116 116),(R u76 Z585 76)⟩,⟨Z1384,(R Z5524 u93 93),Z1384,Z1384⟩,⟨(R u76 Z2283 76),Z6282,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3375,Z7023,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z5000,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5648 u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z6534 u28 28) u31 31) u92 92),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3756,Z7336,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4088 u107 107),(R Z7389 u104 104),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z5045,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,(R Z5678 u107 107),Z1754,Z1754⟩,⟨Z2651,(R (R Z6596 u31 31) u116 116),Z2651,Z2651⟩⟩,⟨⟨Z269,(R Z4334 u107 107),(R (R Z7590 u28 28) u92 92),Z269⟩,⟨Z1046,Z5315,Z1046,Z1046⟩,⟨Z1897,(R Z5802 u107 107),Z1897,Z1897⟩,⟨Z2897,Z6810,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),Z4504,(R (R Z7742 u28 28) u92 92),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5444,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2119 121),Z6076,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6926,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z629,Z4702,(R Z7821 u116 116),Z629⟩,⟨(R Z1547 u93 93),(R Z5563 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2347,(R Z6368 u31 31),Z2347,Z2347⟩,⟨Z3446,(R (R Z7097 u28 28) u92 92),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,(R (R Z7452 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z884,Z5217,Z884,Z884⟩,⟨Z1788,(R Z5708 u107 107),Z1788,Z1788⟩,⟨Z2671,Z6658,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z311 7),(R Z4384 u93 93),Z7622,(R u7 Z311 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5347,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5830,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z476,Z4548,(R (R (R Z7759 u28 28) u92 92) u104 104),Z476⟩,⟨(R u57 Z1254 57),Z5467,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2185,Z6172,Z2185,Z2185⟩,⟨(R u126 Z3210 126),Z6970,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4940,(R (R Z7844 u104 104) u116 116),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1640,Z5596,Z1640,Z1640⟩,⟨(R (R Z2449 u107 107) u112 112),Z6422,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3519,(R (R Z7217 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4263,(R (R Z7502 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z917,Z5253,Z917,Z917⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6704 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),Z4424,(R Z7653 u31 31),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5374,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z5964,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6859,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,(R Z4591 u107 107),(R Z7776 u31 31),Z519⟩,⟨(R Z1336 u92 92),Z5497,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2242,Z6236,Z2242,Z2242⟩,⟨Z3323,(R Z7001 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),(R Z4973 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),(R Z5622 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2518 57),Z6484,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7304,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4301,(R Z7532 u31 31),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),(R Z5280 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1838,Z5766,Z1838,Z1838⟩,⟨(R u63 Z2840 63),Z6760,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4472,(R (R Z7696 u28 28) u92 92),(R u71 Z365 71)⟩,⟨Z1191,Z5409,Z1191,Z1191⟩,⟨(R u48 Z2041 48),(R Z6010 u104 104),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3032 57),(R Z6881 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4636 u117 117),(R Z7793 u31 31),(R u76 Z594 76)⟩,⟨(R Z1388 u92 92),(R Z5530 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,Z6296,Z2295,Z2295⟩,⟨Z3384,Z7031,Z3384,Z3384⟩⟩,⟨⟨Z754,Z5010,Z754,Z754⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨Z2596,(R (R Z6544 u28 28) u92 92),Z2596,Z2596⟩,⟨Z3821,Z7352,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R (R (R Z7357 u28 28) u92 92) u104 104),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),(R Z5021 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1736,(R Z5663 u107 107),Z1736,Z1736⟩,⟨Z2611,(R (R Z6558 u28 28) u92 92),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4307,(R Z7538 u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5290,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5779 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2858,(R Z6770 u31 31),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),Z4483,Z7729,(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R Z5421 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z6026,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z6896 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4676,Z7799,Z599⟩,⟨Z1464,(R (R Z5542 u93 93) u107 107),Z1464,Z1464⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6312 u28 28) u92 92),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3412,(R Z7059 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4108 u117 117),(R (R Z7413 u28 28) u92 92),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5052 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5685,Z1759,Z1759⟩,⟨Z2658,(R Z6622 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z293,(R Z4356 u117 117),(R (R (R Z7595 u28 28) u92 92) u116 116),Z293⟩,⟨(R (R Z1073 u93 93) u117 117),Z5321,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1919,(R Z5808 u107 107),Z1919,Z1919⟩,⟨Z2908,Z6817,Z2908,Z2908⟩⟩,⟨⟨Z450,(R Z4520 u107 107),(R (R Z7748 u28 28) u92 92),Z450⟩,⟨(R u84 Z1225 84),(R Z5450 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2151,Z6090,Z2151,Z2151⟩,⟨(R u126 Z3199 126),(R (R Z6936 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4712 u117 117),(R Z7826 u104 104),(R Z649 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5575 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z6380,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,(R (R (R Z7132 u28 28) u92 92) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R (R Z7459 u31 31) u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z5237,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1797,Z5715,Z1797,Z1797⟩,⟨Z2680,(R Z6674 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z320 71),(R Z4392 u93 93),Z7637,(R u71 Z320 71)⟩,⟨Z1114,(R Z5354 u107 107),Z1114,Z1114⟩,⟨Z1960,Z5854,Z1960,Z1960⟩,⟨(R u121 Z2950 121),(R Z6848 u31 31),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4560,(R (R (R Z7764 u28 28) u92 92) u116 116),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),(R Z5473 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6192,Z2194,Z2194⟩,⟨(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),Z6978,(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z686,Z4950,(R Z7849 u116 116),Z686⟩,⟨(R Z1654 u92 92),(R Z5608 u107 107),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u48 Z2459 48),(R Z6444 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3550,(R (R Z7254 u28 28) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4276,Z7509,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5262,Z943,Z943⟩,⟨Z1827,Z5750,Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R (R Z6721 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4440,(R (R Z7658 u31 31) u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5382 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5982,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6865,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4603 u107 107),(R Z7781 u31 31),(R u76 Z573 76)⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,⟨(R u48 Z2248 48),(R (R Z6256 u28 28) u92 92),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3351,(R Z7006 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4988,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5629,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z6500 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R Z7323 u31 31),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4067 u93 93),(R Z7364 u31 31),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R Z5026 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1743,Z5669,Z1743,Z1743⟩,⟨Z2619,(R (R Z6566 u28 28) u92 92),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4320,Z7571,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,Z5301,Z1027,Z1027⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5784 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6777 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4492,(R (R (R Z7735 u28 28) u31 31) u92 92),(R u65 Z415 65)⟩,⟨(R Z1208 u20 20),Z5433,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2093 57),Z6052,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6910,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z615,Z4684,(R Z7806 u116 116),Z615⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5551 u93 93) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2334,(R Z6332 u104 104),Z2334,Z2334⟩,⟨Z3424,Z7070,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R (R (R Z7444 u28 28) u31 31) u92 92),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z5202,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5696,Z1763,Z1763⟩,⟨(R Z2662 u116 116),Z6642,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z297,(R Z4372 u93 93),(R Z7602 u31 31),Z297⟩,⟨Z1077,(R Z5328 u93 93),Z1077,Z1077⟩,⟨(R Z1923 u117 117),(R Z5814 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6823,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R Z462 u12 12),Z4532,(R (R (R Z7752 u28 28) u92 92) u116 116),(R Z462 u12 12)⟩,⟨Z1232,(R Z5455 u107 107),Z1232,Z1232⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6112,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3203 126),Z6945,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z653,Z4922,(R Z7832 u116 116),Z653⟩,⟨Z1606,(R (R Z5581 u93 93) u117 117),Z1606,Z1606⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6394 u116 116),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3498,(R Z7168 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4243,Z7471,(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5244,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1815 u107 107),(R Z5722 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2692 u20 20),(R (R Z6684 u104 104) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4407 u93 93) u117 117),(R (R Z7645 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1124,Z5360,Z1124,Z1124⟩,⟨(R Z1972 u104 104),Z5860,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6852 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z485,Z4571,(R (R (R Z7768 u28 28) u92 92) u116 116),Z485⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5479 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2202,Z6204,Z2202,Z2202⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R (R Z6992 u28 28) u31 31) u92 92),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z699,(R Z4957 u107 107),Z699,Z699⟩,⟨(R Z1658 u92 92),(R Z5613 u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z6460 u31 31),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨Z3635,(R (R Z7260 u31 31) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4284,(R (R (R Z7522 u28 28) u31 31) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z5268 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1831,(R (R Z5757 u107 107) u117 117),Z1831,Z1831⟩,⟨Z2826,Z6741,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4452,(R Z7673 u104 104),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5387 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R (R Z5992 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6869 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4614 u107 107),(R Z7786 u31 31),(R u76 Z579 76)⟩,⟨Z1378,(R Z5521 u93 93),Z1378,Z1378⟩,⟨Z2256,Z6272,Z2256,Z2256⟩,⟨Z3359,Z7016,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z740 71),Z4996,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5640,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z6518,Z2563,Z2563⟩,⟨Z3691,(R (R Z7333 u28 28) u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4076,(R Z7375 u116 116),(R u1 Z17 1)⟩,⟨(R Z808 u112 112),Z5033,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1750,(R Z5675 u107 107),Z1750,Z1750⟩,⟨Z2630,(R Z6580 u31 31),Z2630,Z2630⟩⟩,⟨⟨Z247,Z4329,Z7587,Z247⟩,⟨Z1038,(R Z5307 u117 117),Z1038,Z1038⟩,⟨Z1893,(R (R Z5792 u107 107) u117 117),Z1893,Z1893⟩,⟨Z2884,Z6806,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z424 65),(R Z4498 u117 117),(R (R (R (R Z7739 u28 28) u31 31) u92 92) u116 116),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z5438,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2105,(R Z6068 u31 31),Z2105,Z2105⟩,⟨(R Z3118 u116 116),Z6920,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z623,(R Z4696 u117 117),(R Z7813 u116 116),Z623⟩,⟨(R u126 Z1544 126),(R Z5560 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3441,(R Z7077 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4204,(R (R (R Z7448 u28 28) u92 92) u104 104),(R u65 Z34 65)⟩,⟨Z869,Z5212,Z869,Z869⟩,⟨Z1770,(R Z5702 u117 117),Z1770,Z1770⟩,⟨Z2667,Z6650,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),(R Z4380 u93 93),(R Z7613 u104 104),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5343 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z6840 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4543,(R (R Z7756 u28 28) u92 92),(R u76 Z470 76)⟩,⟨(R u57 Z1244 57),Z5462,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2177,Z6148,Z2177,Z2177⟩,⟨(R u126 Z3207 126),(R Z6962 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4934,Z7841,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5588,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R (R Z6410 u28 28) u92 92),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3505,(R Z7193 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4256,(R Z7482 u104 104),(R u65 Z66 65)⟩,⟨Z908,(R Z5249 u107 107),Z908,Z908⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6694 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4414 u93 93),(R (R Z7649 u28 28) u92 92),(R u71 Z329 71)⟩,⟨Z1128,Z5370,Z1128,Z1128⟩,⟨(R Z1976 u104 104),(R Z5869 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2958 121),Z6856,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4582,(R Z7773 u31 31),(R Z514 u12 12)⟩,⟨Z1320,Z5494,Z1320,Z1320⟩,⟨(R Z2210 u171 171),Z6220,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3320,(R (R Z6997 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z703,(R Z4962 u117 117),Z703,Z703⟩,⟨(R u1 Z1668 1),(R Z5619 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z6468,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R (R Z7297 u28 28) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4296,(R (R (R Z7529 u28 28) u92 92) u116 116),(R Z163 u12 12)⟩,⟨(R u84 Z997 84),Z5275,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1835,Z5763,Z1835,Z1835⟩,⟨(R u63 Z2836 63),Z6756,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4463,(R (R (R Z7692 u28 28) u92 92) u104 104),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5395,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z6004,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6876 u104 104) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z587 76),Z4631,(R (R Z7790 u31 31) u104 104),(R u76 Z587 76)⟩,⟨Z1385,(R Z5526 u93 93),Z1385,Z1385⟩,⟨(R u76 Z2284 76),Z6284,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3376,(R Z7025 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),Z5007,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,Z5650,Z1718,Z1718⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z6536 u28 28) u31 31) u92 92),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3794,Z7337,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R (R Z7390 u104 104) u116 116),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5047 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5681,Z1755,Z1755⟩,⟨Z2652,(R Z6600 u31 31),Z2652,Z2652⟩⟩,⟨⟨Z270,(R Z4336 u107 107),(R (R Z7591 u28 28) u92 92),Z270⟩,⟨Z1047,Z5316,Z1047,Z1047⟩,⟨Z1898,(R (R Z5803 u107 107) u117 117),Z1898,Z1898⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6811,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R (R (R Z7743 u28 28) u92 92) u104 104),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R Z5445 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),Z6080,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6927 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,Z4703,Z7822,Z632⟩,⟨Z1584,(R Z5564 u93 93),Z1584,Z1584⟩,⟨(R u126 Z2380 126),Z6370,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3449,Z7107,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4219 u107 107),(R Z7453 u31 31),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z5220,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1790,Z5709,Z1790,Z1790⟩,⟨Z2672,Z6662,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4386 u93 93) u107 107),(R Z7626 u104 104),(R u7 Z314 7)⟩,⟨Z1103,Z5349,Z1103,Z1103⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5832 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),(R (R Z6844 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4554 u107 107),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u76 Z477 76)⟩,⟨(R u121 Z1265 121),Z5468,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2186,Z6176,Z2186,Z2186⟩,⟨(R u63 Z3228 63),(R (R Z6972 u28 28) u92 92),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z679,(R Z4943 u107 107),(R Z7845 u104 104),Z679⟩,⟨Z1641,(R Z5599 u107 107),Z1641,Z1641⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6424,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3524,(R (R Z7249 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4264,(R Z7503 u31 31),(R u65 Z70 65)⟩,⟨Z928,Z5255,Z928,Z928⟩,⟨Z1823,(R Z5743 u117 117),Z1823,Z1823⟩,⟨(R u126 Z2809 126),Z6706,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4428,(R Z7654 u31 31),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z5376,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z5968,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6860,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4592 u107 107),(R (R Z7777 u31 31) u104 104),(R u76 Z520 76)⟩,⟨(R Z1337 u92 92),(R Z5499 u117 117),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u48 Z2243 48),Z6240,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3324,(R Z7002 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),(R Z5623 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2522 57),(R Z6486 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3661,Z7308,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4303,(R Z7533 u31 31),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5281 u107 107) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1846,Z5774,Z1846,Z1846⟩,⟨(R u63 Z2842 63),Z6761,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4474,(R Z7702 u31 31),(R u71 Z366 71)⟩,⟨Z1196,(R Z5412 u117 117),Z1196,Z1196⟩,⟨Z2042,(R Z6012 u104 104),Z2042,Z2042⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4640,(R (R Z7794 u31 31) u116 116),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1389 u92 92),(R (R Z5533 u93 93) u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,Z6300,Z2310,Z2310⟩,⟨Z3385,(R Z7032 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z5012 u107 107),Z758,Z758⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨Z2605,(R (R Z6548 u28 28) u92 92),Z2605,Z2605⟩,⟨Z3823,(R (R (R Z7353 u28 28) u31 31) u92 92),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39017 ok39017)
