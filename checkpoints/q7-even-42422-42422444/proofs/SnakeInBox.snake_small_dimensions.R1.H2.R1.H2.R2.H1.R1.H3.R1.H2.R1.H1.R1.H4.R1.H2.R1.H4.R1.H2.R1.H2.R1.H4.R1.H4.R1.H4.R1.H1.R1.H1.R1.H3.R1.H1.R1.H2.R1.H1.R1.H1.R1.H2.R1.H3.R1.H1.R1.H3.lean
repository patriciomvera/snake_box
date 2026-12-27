import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954862082686615563) (lf 972878685588357156) (lf 155653)) (node (lf 125905692565667) (lf 954857684640268332) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 1080990361923141704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906480301) (lf 138003608961118) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268778629) (lf 1026937269984591883) (lf 891820490707484740) (lf 10268778629)) (node (lf 130304007577741) (lf 981883680853655604) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 128658162139236) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 7453223270889304653832) (lf 2007221) (lf 2007221))) (node (node (lf 29139004497941) (lf 810731500642664472) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557064724) (lf 12214403126) (lf 3557064724) (lf 3557064724)) (node (lf 136903762026649) (lf 1130522262853320712) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293453) (lf 7969687071156861091852) (lf 3293453) (lf 3293453))) (node (node (lf 32437673631771) (lf 7822239228152575868956) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 8855419042361449857082) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 1130514567479771162) (lf 15772442787) (lf 15772442787)) (node (lf 3211631) (lf 7305649325995941199894) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1138823) (lf 1026920779927552054) (lf 891813892429758502) (lf 1138823)) (node (lf 10847144912193109417990) (lf 8486457131592242069548) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 9150593979034708475980) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411994799) (lf 1130534361507938372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81000833945388945089052676) (lf 16107233392) (lf 8781532989073698357310) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 8043735278220454035508) (lf 7449468967) (lf 7449468967)) (node (lf 15034073292) (lf 9150612001129799385178) (lf 15034073292) (lf 15034073292)) (node (lf 991320) (lf 882806691161735176) (lf 991320) (lf 991320))) (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505339063) (lf 8855392018564662329398) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 1103489670241091596) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 7010555458514021908492) (lf 3326231) (lf 3326231))) (node (node (lf 981886983751221386) (lf 9150503880653881835548) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 532542) (lf 8265096213702441074752) (lf 532542) (lf 532542)) (node (lf 65428391780391) (lf 1130534359360454692) (lf 65428391780391) (lf 65428391780391)) (node (lf 954846692946640920) (lf 7969849206241004863510) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 2483134469) (lf 1116994970222804999) (lf 891809487940616234) (lf 2483134469)) (node (lf 12416508041) (lf 8412724198492798189612) (lf 12416508041) (lf 12416508041)) (node (lf 129206375243971) (lf 8412697198885266473044) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974509) (lf 828739306377019400) (lf 1974509) (lf 1974509))) (node (node (lf 385055) (lf 1026943867054456843) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 8486484157588052852788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981901281160872082) (lf 9150639028225121796196) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986733119) (lf 7969885227341442498568) (lf 7986733119) (lf 7986733119))) (node (node (lf 10256632915856673923078) (lf 123155503644696) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953526455) (lf 8855446061760190873654) (lf 12953526455) (lf 12953526455)) (node (lf 123160269373646) (lf 1103490770289606676) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 8191327223218675843084) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 8634085118581622439964) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8634103152771341254720) (lf 5033746499) (lf 5033746499)) (node (lf 16712081639) (lf 16443179050) (lf 16712081639) (lf 16712081639)) (node (lf 864776894657298443) (lf 828753601236353050) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1105927) (lf 13690830859) (lf 1071957878195994672) (lf 1105927)) (node (lf 58826892337187) (lf 8043600170231632674868) (lf 58826892337187) (lf 58826892337187)) (node (lf 13758980293) (lf 9150621005030519259220) (lf 13758980293) (lf 13758980293)) (node (lf 2007251) (lf 5682272789415183171592) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1117021358502264843) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 7822257256844736544822) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 8191020978444014092300) (lf 3227907) (lf 3227907))) (node (node (lf 10268893321) (lf 9150666008041444212760) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405433594008) (lf 12482838586) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2105569) (lf 1103490770423824406) (lf 2105569) (lf 2105569)) (node (lf 3227975) (lf 7010555462912068419604) (lf 3227975) (lf 3227975))) (node (node (lf 6644129827) (lf 8264961094718503436332) (lf 6644129827) (lf 6644129827)) (node (lf 46734412161093) (lf 1117009263874179144) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407546245347) (lf 1103490772168654896) (lf 131407546245347) (lf 131407546245347)) (node (lf 94567060275244) (lf 8781623041275036631066) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 548871) (lf 1053941275965161483) (lf 7969849213937586257956) (lf 548871)) (node (lf 15369347237) (lf 1035922479140896812) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 8043735291414593568844) (lf 56629748359235) (lf 56629748359235)) (node (lf 7584211051) (lf 1130512370872401982) (lf 7584211051) (lf 7584211051))) (node (node (lf 221195) (lf 14630838362) (lf 1071964475802632260) (lf 221195)) (node (lf 129754184654988) (lf 1053941275965325364) (lf 129754184654988) (lf 129754184654988)) (node (lf 1827023) (lf 131956831289446) (lf 1827023) (lf 1827023)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122309) (lf 8855247886883911794712) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098979476296319140) (lf 1116992771199664182) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867454554264) (lf 1130534357481406472) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260687) (lf 747674506776330252) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 9150404801462079504412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 8634112156672061128762) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778798116) (lf 137999715483684) (lf 6778798116) (lf 6778798116)) (node (lf 3252619) (lf 7969741119849947774998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 1071957877524906022) (lf 1204363)) (node (lf 12282355879) (lf 119858310889516) (lf 12282355879) (lf 12282355879)) (node (lf 50032947060803) (lf 9150611993433217990732) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317913600174) (lf 1103503967784779846) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 112710479093893) (lf 1008926169741606923) (lf 8781541996272953114686) (lf 112710479093893)) (node (lf 16040468655) (lf 8634031088580233429044) (lf 16040468655) (lf 16040468655)) (node (lf 16107962572) (lf 8855491117547673960538) (lf 16107962572) (lf 16107962572)) (node (lf 16711884985) (lf 999900281473581064) (lf 16711884985) (lf 16711884985))) (node (node (lf 99516339626117) (lf 8043645190834743672856) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 125356540198966) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967331868826) (lf 1130514566540247052) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277083) (lf 891813890684928012) (lf 3277083) (lf 3277083))) (node (node (lf 1946370060) (lf 8486457122796149047324) (lf 1946370060) (lf 1946370060)) (node (lf 12953575609) (lf 125357211287616) (lf 12953575609) (lf 12953575609)) (node (lf 15504007367) (lf 134702523793446) (lf 15504007367) (lf 15504007367)) (node (lf 10201686040) (lf 7453376400973216923670) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 4630814725) (lf 12886007872) (lf 118759604551722) (lf 4630814725)) (node (lf 11879620745) (lf 8486529189186280128556) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 9150566961834990714964) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974449) (lf 7969624018563054534664) (lf 1974449) (lf 1974449))) (node (node (lf 1695883) (lf 1117015861950873696) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 8634085131775761973300) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547396) (lf 9150666050922397696102) (lf 48384216547396) (lf 48384216547396)) (node (lf 7919616062) (lf 5534689831825006821388) (lf 7919616062) (lf 7919616062))) (node (node (lf 83573018345606) (lf 131951596797976) (lf 83573018345606) (lf 83573018345606)) (node (lf 16711622839) (lf 8855464076158700388406) (lf 16711622839) (lf 16711622839)) (node (lf 6510329944) (lf 1130525562193559572) (lf 6510329944) (lf 6510329944)) (node (lf 3178801) (lf 7010438369321756573716) (lf 3178801) (lf 3178801))) (node (node (lf 15101075613) (lf 8855473069064303984668) (lf 15101075613) (lf 15101075613)) (node (lf 13624713411) (lf 9150620994035402981440) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 138001863180330) (lf 1974501) (lf 1974501)) (node (lf 954848892238331932) (lf 855768595756826650) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 581639) (lf 1008918476045942860) (lf 8191210149419573297200) (lf 581639)) (node (lf 90068884478223274941366282) (lf 9150404814656219037748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 123159932829786) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7231799291609604079624) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1117024658312331376) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 8486340043499488362550) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865737) (lf 1130500272620437512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 675616912738271244) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 8412490002516081475612) (lf 119307280507017) (lf 119307280507017)) (node (lf 32439015923739) (lf 9150503897146556252218) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778806339) (lf 1130522263792844822) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 891813891221798932) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 9150404810258172526636) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 15435874376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1126030764565946570) (lf 1130522265537675312) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 11543863340) (lf 101166075953188) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 548883) (lf 1116991672963498036) (lf 8191246171619522560036) (lf 548883)) (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 119860458373196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960551) (lf 1130525565012131902) (lf 7449960551) (lf 7449960551))) (node (node (lf 1269899) (lf 15033171979) (lf 1071965575314260038) (lf 1269899)) (node (lf 3288719403) (lf 112162266251316) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 136355548954736) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 7010555456314998652936) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 7822239225953552613400) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476296204436) (lf 8855355989767643299894) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 1130493675819008012) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 101164465340428) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 8043645193033766928412) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 9150666026733141884986) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789605) (lf 1130507971080994852) (lf 15369789605) (lf 15369789605)) (node (lf 136348770959367) (lf 855785094336987158) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1597587) (lf 981886979388424203) (lf 7969876236634862157862) (lf 1597587)) (node (lf 8486322024707295297670) (lf 128654404042796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 9150666036628746534988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925806) (lf 1130522267282505802) (lf 925806) (lf 925806))) (node (node (lf 918820095354028164) (lf 1035947770391609434) (lf 8781650082664010203198) (lf 918820095354028164)) (node (lf 1071961176731410598) (lf 123157382692916) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5704933395) (lf 9150612004428334268512) (lf 5704933395) (lf 5704933395)) (node (lf 2056379) (lf 7453340364479616499720) (lf 2056379) (lf 2056379))) (node (node (lf 6641530511650192507012) (lf 1053925882802536472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 1130485979774369812) (lf 6510338139) (lf 6510338139)) (node (lf 3227941) (lf 7231979437793722482700) (lf 3227941) (lf 3227941))) (node (node (lf 10537361549) (lf 119857237147676) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 136352327729216) (lf 12953526449) (lf 12953526449)) (node (lf 16577781959) (lf 1130511269750145062) (lf 16577781959) (lf 16577781959)) (node (lf 1080947482781679640) (lf 8191327228716233981974) (lf 1080947482781679640) (lf 1080947482781679640)))) (node (node (node (lf 13221568645) (lf 1026926277217255488) (lf 909831583300042794) (lf 13221568645)) (node (lf 1351817) (lf 8634112148975479734316) (lf 1351817) (lf 1351817)) (node (lf 8634058123378647646346) (lf 8855446078252865290324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 6124985639985762959368) (lf 974899) (lf 974899))) (node (node (lf 113261375733894) (lf 1117018060974129252) (lf 113261375733894) (lf 113261375733894)) (node (lf 132504104607917) (lf 8634103146174271488052) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 1103463281693196296) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018049) (lf 666609713483513868) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253401) (lf 9150566928849641881624) (lf 1253401) (lf 1253401)) (node (lf 136902151184565) (lf 9150666024534118629430) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321433) (lf 1130494776001740822) (lf 15101321433) (lf 15101321433)) (node (lf 3211583) (lf 738671705568083988) (lf 3211583) (lf 3211583))) (node (node (lf 123158188490904) (lf 7527082324569524437036) (lf 123158188490904) (lf 123158188490904)) (node (lf 14161600707) (lf 1008918473160097864) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 138003205521450) (lf 1925227) (lf 1925227)) (node (lf 981870490002604060) (lf 882806692369694746) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1630343) (lf 1080976068271767563) (lf 7969903263730184568880) (lf 1630343)) (node (lf 26941055131685) (lf 864790089333997620) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480269) (lf 131956025983066) (lf 15906480269) (lf 15906480269)) (node (lf 2056371) (lf 8191029983444245594120) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 8043483061248158040088) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7527136373262611120182) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 1130507969201946632) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 7969669056758351577100) (lf 3227913) (lf 3227913))) (node (node (lf 14563877013) (lf 7527082315773431414812) (lf 14563877013) (lf 14563877013)) (node (lf 32438948806682) (lf 9150539925943575281722) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504023779) (lf 1130494776270176282) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 7969849205141493235732) (lf 3342667) (lf 3342667))) (node (node (lf 55528894275619) (lf 8633913990591875072044) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 1008926169741606984) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906726117) (lf 138001461477438) (lf 15906726117) (lf 15906726117)) (node (lf 1053936880133685292) (lf 999889283538305060) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 1138821) (lf 12214919222) (lf 909818389160345638) (lf 1138821)) (node (lf 8412526040113556504708) (lf 116559775957036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457663250566) (lf 131955086458956) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192090855) (lf 1103500669115629636) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 42333143932933) (lf 15436144742) (lf 1071975470918910040) (lf 42333143932933)) (node (lf 3154468903) (lf 8633995059783214399540) (lf 3154468903) (lf 3154468903)) (node (lf 15101190349) (lf 8855446081551400173658) (lf 15101190349) (lf 15101190349)) (node (lf 2039929) (lf 7969786148149640167432) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 8855256894083166552088) (lf 117108525670547) (lf 117108525670547)) (node (lf 531458844581576742) (lf 8265096208204882935862) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083914) (lf 1130500272888872972) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211543) (lf 972854491231895564) (lf 3211543) (lf 3211543))) (node (node (lf 837755303000948874) (lf 10469572636) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105565935550638) (lf 8855355995265201438784) (lf 105565935550638) (lf 105565935550638)) (node (lf 9003074083391570215076) (lf 1130512369127571492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 810731504870522904) (lf 972878684648833046) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1409359877) (lf 1053944574500093959) (lf 7969903258232626429990) (lf 1409359877)) (node (lf 1368229) (lf 8486484153190006341676) (lf 1368229) (lf 1368229)) (node (lf 113813212455107) (lf 126458065109076) (lf 113813212455107) (lf 113813212455107)) (node (lf 17248952559) (lf 1103512765085892696) (lf 17248952559) (lf 17248952559))) (node (node (lf 139275) (lf 1080983764853276683) (lf 7969903275824812474438) (lf 139275)) (node (lf 35737416605713) (lf 131953475846196) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 8634112179761805312100) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 7305793433487435923464) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957683957892) (lf 8634031073187070640152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 8634058111277509328950) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913153249393756454942) (lf 1103478675661520916) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 7453376395475658784780) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 128653330300956) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8855419045659984740416) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 1103500667102363686) (lf 131407143297191) (lf 131407143297191)) (node (lf 810733698323546123) (lf 828752501724708890) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 11074183301) (lf 1138760) (lf 972886377069330474) (lf 11074183301)) (node (lf 1515657) (lf 819754093060210740) (lf 1515657) (lf 1515657)) (node (lf 5167988804) (lf 8855464092651374805076) (lf 5167988804) (lf 5167988804)) (node (lf 64877763379250) (lf 7231790284410349322248) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1204243) (lf 1053968763756265483) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9150639001836842729524) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 1130488177992351752) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1157561459784024256) (lf 7231790286609372577804) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 48929945329673) (lf 8634103130781108699160) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526425) (lf 8412580091001303466042) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 138001058545686) (lf 17248821471) (lf 17248821471)) (node (lf 3293509) (lf 828753600833699860) (lf 3293509) (lf 3293509))) (node (node (lf 2617548835) (lf 8633886968994110799916) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 14227767368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 60480320979018) (lf 138001058758704) (lf 60480320979018) (lf 60480320979018)) (node (lf 1116978478555529244) (lf 999900282681540634) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 79791760533807327459983364) (lf 14228217940) (lf 891817192172601406) (lf 79791760533807327459983364)) (node (lf 26391299309604) (lf 9150449850652492824628) (lf 26391299309604) (lf 26391299309604)) (node (lf 5302214727) (lf 128657893703776) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 7305604282303086018568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 8412580088802280210486) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987481624) (lf 1130512367248523272) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3178765) (lf 6493947545257412608012) (lf 3178765) (lf 3178765))) (node (node (lf 14563877001) (lf 8486313007608072929308) (lf 14563877001) (lf 14563877001)) (node (lf 137451504287898) (lf 126456320278586) (lf 137451504287898) (lf 137451504287898)) (node (lf 15772475619) (lf 1130507970409906202) (lf 15772475619) (lf 15772475619)) (node (lf 3211615) (lf 7305604289999667413014) (lf 3211615) (lf 3211615))) (node (node (lf 10773348923200854310916) (lf 8412580083304722071596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 1080987063388209224) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 134703731900490) (lf 16175177933) (lf 16175177933)) (node (lf 819754097556504628) (lf 7969786163542802956324) (lf 819754097556504628) (lf 819754097556504628)))))) (node (node (node (node (node (lf 286725) (lf 954862086377865268) (lf 999900283352629284) (lf 286725)) (node (lf 125906229436579) (lf 11543314476) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 1080992560946430024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855504637150434525356) (lf 134706147819630) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83572078723204) (lf 1026937272601968724) (lf 909834889216999492) (lf 83572078723204)) (node (lf 130303739076749) (lf 1008905279020531764) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 131956697071716) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 8781388844198808289288) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 981884780365283382) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930329) (lf 1103503963624030216) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162383) (lf 828752500785184780) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 100066027552796) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592311) (lf 8634085135074296856634) (lf 4362592311) (lf 4362592311)) (node (lf 8634112179769926238370) (lf 1130525562596212762) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244399) (lf 7969732112650693017622) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1204359) (lf 1053942377423388726) (lf 909828290939273254) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 8634031084182186917932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 8486529206778466173004) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913796814) (lf 1130514570432561222) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 81000834017446539126980612) (lf 16644104312) (lf 7453376422963449479230) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 8265096207105371308084) (lf 7449600047) (lf 7449600047)) (node (lf 16107815116) (lf 8634112174264247173210) (lf 16107815116) (lf 16107815116)) (node (lf 16712130745) (lf 891813890416492552) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516071190661) (lf 8633913979596758794264) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841255) (lf 9150539923744552026166) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1130511268005314572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 7305703363693911605260) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 9150539929242110165056) (lf 4362584112) (lf 4362584112)) (node (lf 61029808136231) (lf 137999849701414) (lf 61029808136231) (lf 61029808136231)) (node (lf 954846689523597323) (lf 8191210135125922136086) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 4630618117) (lf 1116994970222805003) (lf 972874282441244714) (lf 4630618117)) (node (lf 1515687) (lf 8634085127377715462188) (lf 1515687) (lf 1515687)) (node (lf 129207314784459) (lf 8486484175180238897236) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177905) (lf 7231754255613330292744) (lf 16175177905) (lf 16175177905))) (node (node (lf 647199) (lf 1053965467436007520) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 8855419039062914973748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 9150666049822886068324) (lf 1744981) (lf 1744981)) (node (lf 7449862207) (lf 8191246156226359771144) (lf 7449862207) (lf 7449862207))) (node (node (lf 10256632915856606773254) (lf 125354526933016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719513) (lf 9150593966940080570422) (lf 106115288719513) (lf 106115288719513)) (node (lf 15034212558) (lf 1130512368053829652) (lf 15034212558) (lf 15034212558)) (node (lf 3244331) (lf 5682272796012252938260) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 8486529180390187106332) (lf 6375858207) (lf 6375858207)) (node (lf 5570650179) (lf 8855464081656258527296) (lf 5570650179) (lf 5570650179)) (node (lf 1974503) (lf 16845832234) (lf 1974503) (lf 1974503)) (node (lf 918820090991050763) (lf 7969741122048971030554) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 73735) (lf 13691347020) (lf 7231979457584931782704) (lf 73735)) (node (lf 58827831877675) (lf 8264961099116549947444) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480331) (lf 8855491114249139077204) (lf 15906480331) (lf 15906480331)) (node (lf 2007219) (lf 6493929528659879837704) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 1117021359777448042) (lf 3422773267) (lf 3422773267)) (node (lf 3959840787) (lf 102266795671606) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332425) (lf 134699301552136) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619))) (node (node (lf 12416393367) (lf 6641602571436743295004) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1035930175722291258) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 1130512368188047382) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7231916391796985692180) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 8486322023603420708908) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 14630469704) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245323) (lf 1130512369932877872) (lf 131407546245323) (lf 131407546245323)) (node (lf 918828887084204043) (lf 747687700915863588) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 286731) (lf 1053941278180196404) (lf 8781505953182282924068) (lf 286731)) (node (lf 12148056197) (lf 1053936877918814252) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 8486457149184428113996) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211047) (lf 1130514569895690302) (lf 7584211047) (lf 7584211047))) (node (node (lf 352267) (lf 14630469643) (lf 909835988728627270) (lf 352267)) (node (lf 129753983254668) (lf 1080962874132201524) (lf 129753983254668) (lf 129753983254668)) (node (lf 1958095) (lf 136354877866086) (lf 1958095) (lf 1958095)) (node (lf 974951) (lf 8191102041038283653128) (lf 974951) (lf 974951))) (node (node (lf 83417800140907063963435012) (lf 9150395792063801491480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 112162400469046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354006204568) (lf 1103463281961631756) (lf 136354006204568) (lf 136354006204568)) (node (lf 3293455) (lf 828753600296828940) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 7822257242551085383708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405495) (lf 8855473085556978401338) (lf 106115691405495) (lf 106115691405495)) (node (lf 55531914428452) (lf 1130500274499485732) (lf 55531914428452) (lf 55531914428452)) (node (lf 3187075) (lf 792716001010860054) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 12482723851) (lf 7231979452087373643814) (lf 1335435)) (node (lf 15503581351) (lf 123156845821996) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 8634112166567665778764) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 1130525565549002822) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552835717) (lf 1008926172627337306) (lf 7969903271426765963326) (lf 112711552835717)) (node (lf 12819226791) (lf 8855392017465150701620) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 9150639022727563657306) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 1071957875511640072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108525670533) (lf 8412580072309605793816) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 126456051843126) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331803290) (lf 1103500665357533196) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293467) (lf 972878683977744396) (lf 3293467) (lf 3293467))) (node (node (lf 15944663597068) (lf 8634031075386093895708) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575601) (lf 126456722931776) (lf 12953575601) (lf 12953575601)) (node (lf 16577847527) (lf 138001058676774) (lf 16577847527) (lf 16577847527)) (node (lf 981868287690473483) (lf 7969885235038023893014) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 9463472261) (lf 12885426187) (lf 122058139484202) (lf 9463472261)) (node (lf 1450149) (lf 8634103141776224976940) (lf 1450149) (lf 1450149)) (node (lf 8043708269824413548682) (lf 8412724220483030745172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952497) (lf 8190984947447971807240) (lf 17248952497) (lf 17248952497))) (node (node (lf 1433735) (lf 1117015860944044043) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 8855446060660679245876) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547348) (lf 9150666053121420951658) (lf 48384216547348) (lf 48384216547348)) (node (lf 7382745150) (lf 5682263784414951669772) (lf 7382745150) (lf 7382745150))) (node (node (lf 819738705199775878) (lf 136349643374616) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614297241) (lf 9150611981338590085174) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510329944) (lf 1130534358286712852) (lf 6510329944) (lf 6510329944)) (node (lf 3211569) (lf 7231799298206673846292) (lf 3211569) (lf 3211569))) (node (node (lf 15101075609) (lf 9150620974244193681436) (lf 15101075609) (lf 15101075609)) (node (lf 14161584323) (lf 9150639008433912496192) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 138001997414442) (lf 2040037) (lf 2040037)) (node (lf 10470088732) (lf 7010555466210603302938) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1122439) (lf 1026932871938015243) (lf 7305793455477668479024) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 7822257255745224917044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 125358956118106) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 7305586267904576503816) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 6862891440528599253016) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 8633913996089433210934) (lf 12148170899) (lf 12148170899)) (node (lf 48933972287513) (lf 134702523547656) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007063) (lf 8486276978811053899804) (lf 119309428007063) (lf 119309428007063)) (node (lf 34088820293674) (lf 116560715481146) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 972878684514615316) (lf 3195211) (lf 3195211))) (node (node (lf 1017911383462019235) (lf 102266124582956) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926681115943859833552900) (lf 15704342600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1126029664987136202) (lf 1130525564072607792) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 1026915282369413164) (lf 855774093314965540) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 548899) (lf 837769595577647158) (lf 8191327236412815376420) (lf 548899)) (node (lf 125906229502117) (lf 8412634126500250615852) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263053914246) (lf 123158993305676) (lf 113263053914246) (lf 113263053914246)) (node (lf 7449960527) (lf 1130534361105285182) (lf 7449960527) (lf 7449960527))) (node (node (lf 1663115) (lf 15033524320) (lf 972888582535184458) (lf 1663115)) (node (lf 3288719399) (lf 8265060178308352278580) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 8412724223781565628506) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 7231916385199915925512) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190675) (lf 8043600154838469885976) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 9150503894947532996662) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 1130494775330652172) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 855760899175432204) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 8265006121918684200988) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299327662) (lf 12885491776) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15906676933) (lf 1103489671851704356) (lf 15906676933) (lf 15906676933)) (node (lf 702645113813434392) (lf 882806692101259286) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1597603) (lf 981886982677020730) (lf 7453376409769309945894) (lf 1597603)) (node (lf 11879637157) (lf 131952938975276) (lf 11879637157) (lf 11879637157)) (node (lf 99740291179273090748661770) (lf 119860995244116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584202800) (lf 1130525565817438282) (lf 7584202800) (lf 7584202800))) (node (node (lf 918828891447050372) (lf 1053962166686400519) (lf 7969885260326791331908) (lf 918828891447050372)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 9150621011627589025888) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 7969849198544423469064) (lf 2105595) (lf 2105595))) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 8265123229802647207990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 1130494775867523092) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 7969849200743446724620) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 123155772080156) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559289) (lf 8265123235300205346880) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 1103490771497566246) (lf 15503777959) (lf 15503777959)) (node (lf 1116976279532273688) (lf 8781623039076013375510) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 10000375941) (lf 1053947874981527616) (lf 972881979022753834) (lf 10000375941)) (node (lf 12416589961) (lf 9150620983040286703660) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478159274122) (lf 9150593983432754987092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 6493920521460625080328) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1117018059967332363) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 9150611980239078457396) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530389) (lf 1130484879457419272) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248952545) (lf 6493920523659648335884) (lf 17248952545) (lf 17248952545))) (node (node (lf 13745439023113) (lf 8634085116382599184408) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 864793387868880954) (lf 12416622745) (lf 12416622745)) (node (lf 15101321433) (lf 137998775959574) (lf 15101321433) (lf 15101321433)) (node (lf 3309887) (lf 6493992585651732906004) (lf 3309887) (lf 3309887))) (node (node (lf 15033958556) (lf 7822230229749414133804) (lf 15033958556) (lf 15033958556)) (node (lf 15235342531) (lf 1026932871938015304) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 138003608223786) (lf 61030076801099) (lf 61030076801099)) (node (lf 1026906483658555403) (lf 891813891624452122) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1122313) (lf 1117004865827602443) (lf 8191327243009885143088) (lf 1122313)) (node (lf 26941055131661) (lf 7822284277342989189172) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 136354072559706) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 6125012661583527231496) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 8486204919017992585240) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 7822284278442500816950) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 1103489669972656136) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681))) (node (node (lf 119307280490633) (lf 7822230220953321111580) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911276699) (lf 119859250413626) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772459235) (lf 137999044395034) (lf 15772459235) (lf 15772459235)) (node (lf 3178841) (lf 693636808805924886) (lf 3178841) (lf 3178841))) (node (node (lf 55528894341157) (lf 9150422824656682041388) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1117012562409111624) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726093) (lf 134703329247300) (lf 15906726093) (lf 15906726093)) (node (lf 1116987274648551468) (lf 828759099465662500) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 1204357) (lf 12214951990) (lf 828759099599880230) (lf 1204357)) (node (lf 1368103) (lf 8043735273822407524396) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 136353133035596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090831) (lf 1103503967650562116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217674757) (lf 15435874315) (lf 1071978769453793374) (lf 42334217674757)) (node (lf 4228243499) (lf 8855355988668131672116) (lf 4228243499) (lf 4228243499)) (node (lf 16174932173) (lf 9150593986731289870426) (lf 16174932173) (lf 16174932173)) (node (lf 8121139288) (lf 8191147077034557440008) (lf 8121139288) (lf 8121139288))) (node (node (lf 117110136283283) (lf 9150404799263056248856) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091763) (lf 8412670160794827784246) (lf 105015777091763) (lf 105015777091763)) (node (lf 51683154083866) (lf 134702523580428) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227927) (lf 999876089398771724) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 1116978477548503068) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015844192430) (lf 9150503900445091135552) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892455) (lf 1130514568150859812) (lf 1892455) (lf 1892455)) (node (lf 810731505138958360) (lf 999900282413105174) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 2483101701) (lf 1053944576446644282) (lf 8191327237512327004198) (lf 2483101701)) (node (lf 12416589991) (lf 8634058105779951190060) (lf 12416589991) (lf 12416589991)) (node (lf 120410416455883) (lf 128657088397396) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974511) (lf 1130534363252768862) (lf 1974511) (lf 1974511))) (node (node (lf 253969) (lf 1117012562409111559) (lf 8191327255104513048646) (lf 253969)) (node (lf 62126769446957) (lf 136351522422836) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8855473108646722584676) (lf 14295916691) (lf 14295916691)) (node (lf 140754267570412) (lf 7969876220142187741192) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 7822230220957885309060) (lf 8855392002071987912728) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 8855419040162426601526) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195727) (lf 1130500273425743892) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 7969885229540465754124) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 131951865233436) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 9150566950839874437184) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1130525563401519142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 810733704162213916) (lf 7305649328194964455450) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 13221666949) (lf 123154362794056) (lf 882806693846089776) (lf 13221666949)) (node (lf 828759099600830600) (lf 7527091336166825705524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167988748) (lf 9150611997831264501844) (lf 5167988748) (lf 5167988748)) (node (lf 2023669) (lf 7305577260705321746440) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1117019160754192486) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 9150666023434607001652) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109332) (lf 1103472077786349576) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 8855464059666025971736) (lf 10268893333) (lf 10268893333)) (node (lf 16711688377) (lf 8486367067296275890234) (lf 16711688377) (lf 16711688377)) (node (lf 17248821465) (lf 1130507970141470742) (lf 17248821465) (lf 17248821465)) (node (lf 3342661) (lf 7231871355800711905300) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 9150395803058917769260) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 981901273039798344) (lf 1613893) (lf 1613893)) (node (lf 60480320978986) (lf 1130507971886301232) (lf 60480320978986) (lf 60480320978986)) (node (lf 1116978477548142603) (lf 7969849208440028119066) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 9740205138888510980100) (lf 981901273039798283) (lf 972881985465417790) (lf 9740205138888510980100)) (node (lf 26391299309580) (lf 918833285130944564) (lf 26391299309580) (lf 26391299309580)) (node (lf 6375989323) (lf 131956428636256) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7969687068957837836296) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 8264916047727113371672) (lf 1220629) (lf 1220629)) (node (lf 3557179428) (lf 8486367065097252634678) (lf 3557179428) (lf 3557179428)) (node (lf 12691900403601361141784) (lf 1103492968507588616) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149))) (node (node (lf 14564139161) (lf 8633886960198017777692) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998078618) (lf 136351925076026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007363) (lf 1130511268944838682) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 8191048005539336503318) (lf 3277151) (lf 3277151))) (node (node (lf 11611185315) (lf 8633941012189639344172) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276964839618) (lf 1117015860944044104) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177901) (lf 138002266783818) (lf 16175177901) (lf 16175177901)) (node (lf 837768496066019380) (lf 882806693040783396) (lf 837768496066019380) (lf 837768496066019380)))))) (node (node (node (node (node (lf 548869) (lf 981883684142137396) (lf 1071957877390688292) (lf 548869)) (node (lf 12148121765) (lf 1008900880974020652) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839556) (lf 1117021358502264904) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1957999) (lf 138004682702958) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 1117009263874179083) (lf 972885284000301124) (lf 1138699)) (node (lf 96768634421388) (lf 1026919677798449204) (lf 96768634421388) (lf 96768634421388)) (node (lf 1695947) (lf 136354743648356) (lf 1695947) (lf 1695947)) (node (lf 991351) (lf 6494001586253917896712) (lf 991351) (lf 991351))) (node (node (lf 46732801155093) (lf 8043591147639215128600) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 1008906378532159542) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354476007636) (lf 1130525561388253192) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 7010501415318493364236) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 8043600157037493141532) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592303) (lf 8486529196882861523002) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1130534358689366042) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 828753600967917590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 1053942377691824182) (lf 972878685722574886) (lf 1335431)) (node (lf 11745419427) (lf 8855392013067104190508) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 8634103159368411021388) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796782) (lf 1103500669249847366) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81000834017453136196747268) (lf 16643981323) (lf 7969885257028256448574) (lf 81000834017453136196747268)) (node (lf 11879702695) (lf 8412670159695316156468) (lf 11879702695) (lf 11879702695)) (node (lf 131956429406412) (lf 8855473103149164445786) (lf 131956429406412) (lf 131956429406412)) (node (lf 17249018073) (lf 909828288926007304) (lf 17249018073) (lf 17249018073))) (node (node (lf 117108257235077) (lf 9150422813661565763608) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1103490769752735756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 7969786150348663422988) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 8043735265026314502172) (lf 15944730714125) (lf 15944730714125)) (node (lf 532528) (lf 119859653066816) (lf 532528) (lf 532528)) (node (lf 531485236082262054) (lf 1103478676869480486) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 954846693215076376) (lf 7305793441184017317910) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 2483200005) (lf 1116994971498381370) (lf 107764488110122) (lf 2483200005)) (node (lf 1368201) (lf 8855446056262632734764) (lf 1368201) (lf 1368201)) (node (lf 129206509461699) (lf 8634058127770183745620) (lf 129206509461699) (lf 129206509461699)) (node (lf 2105585) (lf 7305541231908302716936) (lf 2105585) (lf 2105585))) (node (node (lf 81605370723245044590002182) (lf 1080987063388209163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 9150566944242804670516) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972369429) (lf 8855491124144743727206) (lf 48933972369429) (lf 48933972369429)) (node (lf 7919747166) (lf 7969903241739952013320) (lf 7919747166) (lf 7919747166))) (node (node (lf 100615582834835) (lf 126454038577176) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184567) (lf 8486529194683838267446) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967062734) (lf 1130514567077117972) (lf 14967062734) (lf 14967062734)) (node (lf 3260715) (lf 675621310784782356) (lf 3260715) (lf 3260715))) (node (node (lf 12953297049) (lf 9150611967044938924060) (lf 12953297049) (lf 12953297049)) (node (lf 6644392003) (lf 9150611986836148224064) (lf 6644392003) (lf 6644392003)) (node (lf 2040039) (lf 138001460477994) (lf 2040039) (lf 2040039)) (node (lf 954848891969896476) (lf 792718200034115610) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 188423) (lf 981896874993221643) (lf 7453340386469849055280) (lf 188423)) (node (lf 58827831861283) (lf 8412535051706494795828) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758980237) (lf 9150639019429028773972) (lf 13758980237) (lf 13758980237)) (node (lf 2056439) (lf 828744803935240200) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 1117024658043895920) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 8043618185729653817398) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 137997836435464) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 5682272791614206427148) (lf 3260675) (lf 3260675))) (node (node (lf 14563877015) (lf 7527046286976412385308) (lf 14563877015) (lf 14563877015)) (node (lf 34638576115755) (lf 1116994970222919738) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 855785094202769428) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 8633895976193365557292) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 15033172040) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224444023324234498250) (lf 1130514568956166192) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 954857688331354156) (lf 828753601907441700) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 548875) (lf 1116991672695062580) (lf 7969876235535350530084) (lf 548875)) (node (lf 15369412773) (lf 1080958476085690412) (lf 15369412773) (lf 15369412773)) (node (lf 12027628456416746422278) (lf 8634031101774372962380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129856897071) (lf 1103500668712976446) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 614411) (lf 14630871130) (lf 972886383511928902) (lf 614411)) (node (lf 1062946280693858444) (lf 1116991671688036404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 131957099724906) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 891787497708011528) (lf 974903) (lf 974903))) (node (node (lf 83418980732527781374738436) (lf 6863008534118911098904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 8043699250522946633782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354476007576) (lf 1130484879725854732) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326223) (lf 7305658327697637818380) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 9150422815860589019164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 9150620990736868098106) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778552356) (lf 134702523777060) (lf 6778552356) (lf 6778552356)) (node (lf 3219847) (lf 909809593067323414) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 12483387450) (lf 7969849215037097885734) (lf 1597579)) (node (lf 15503646887) (lf 125355869110316) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 9150621000632472748108) (lf 58829979639883) (lf 58829979639883)) (node (lf 1076488969238724782) (lf 1130534361642156102) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112711552966797) (lf 1026940568519524363) (lf 8191327250706466537534) (lf 112711552966797)) (node (lf 16040452263) (lf 9150539922645040398388) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 9150666044325327929434) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 7231979435594699227144) (lf 2056427) (lf 2056427))) (node (node (lf 117110136348821) (lf 8855301930079440338968) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 128655075131446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 1130525561656688652) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178789) (lf 999900281742016524) (lf 3178789) (lf 3178789))) (node (node (lf 1946320908) (lf 8855392004271011168284) (lf 1946320908) (lf 1946320908)) (node (lf 141300197744817) (lf 128655746220096) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911047) (lf 1130507971215212582) (lf 16040911047) (lf 16040911047)) (node (lf 981868290979348504) (lf 8191246163922941165590) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 10000343173) (lf 981890277923356683) (lf 130854232637482) (lf 10000343173)) (node (lf 12416491657) (lf 8855464070661142249516) (lf 12416491657) (lf 12416491657)) (node (lf 8634004080183119200394) (lf 8486511196778003169364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974947) (lf 5534689829625983565832) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 1053967664244621323) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 9150593965840568942644) (lf 12953460909) (lf 12953460909)) (node (lf 46734747664404) (lf 1103458883646619656) (lf 46734747664404) (lf 46734747664404)) (node (lf 17249018097) (lf 6051198665889813790732) (lf 17249018097) (lf 17249018097))) (node (node (lf 100065759912070) (lf 8412697165899917639704) (lf 100065759912070) (lf 100065759912070)) (node (lf 12953526453) (lf 9150620988537844842550) (lf 12953526453) (lf 12953526453)) (node (lf 794718) (lf 1130488178931875862) (lf 794718) (lf 794718)) (node (lf 3244337) (lf 6051225691885624573972) (lf 3244337) (lf 3244337))) (node (node (lf 12886179992) (lf 9150638988642703196188) (lf 12886179992) (lf 12886179992)) (node (lf 15235326147) (lf 9150666030031676768320) (lf 15235326147) (lf 15235326147)) (node (lf 2040049) (lf 138002265882666) (lf 2040049) (lf 2040049)) (node (lf 10470121500) (lf 7305703371390492999706) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1237127) (lf 1053954470104891403) (lf 7969876242132420296752) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 8043618184630142189620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480325) (lf 126458467762266) (lf 15906480325) (lf 15906480325)) (node (lf 2056419) (lf 7453160220494521352200) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 702645109585575960) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 138001058430984) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 828744804203675660) (lf 3178761) (lf 3178761))) (node (node (lf 10268876937) (lf 9150359765465805717532) (lf 10268876937) (lf 10268876937)) (node (lf 34088820293658) (lf 8265096210403906191418) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181459523) (lf 1130534358420930582) (lf 7181459523) (lf 7181459523)) (node (lf 3244363) (lf 1071957876316946452) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 16107044936) (lf 117111747289283) (lf 117111747289283)) (node (lf 1126030764498763978) (lf 1103512762401538096) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 1035922481624170540) (lf 891802890870800420) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618414134) (lf 792724797103882278) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8486421102795223040044) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 125358016593996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960495) (lf 1103490773510832196) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 15301927012) (lf 999910180299456586) (lf 1155085)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8486511200076538052698) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7305703361494888349704) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 8412535036313332006936) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 137998104870924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 891789696731267084) (lf 3293461) (lf 3293461))) (node (node (lf 120409073885339) (lf 8412580074508629049372) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583414) (lf 1116998268757803072) (lf 105565935583414) (lf 105565935583414)) (node (lf 15906676901) (lf 1130511269615927332) (lf 15906676901) (lf 15906676901)) (node (lf 702645106632753163) (lf 891813891356016662) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 7158066364012550996100) (lf 1008908580441292858) (lf 7969885243834116915238) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 136350985551916) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385855918090) (lf 123159530176596) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 925744) (lf 1130534361910591562) (lf 925744) (lf 925744))) (node (node (lf 918828892453707914) (lf 1053962168632688730) (lf 8191246189211708604484) (lf 918828892453707914)) (node (lf 35737416622125) (lf 126455917625396) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586579) (lf 9150639026026098540640) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 8191210127429340741640) (lf 2056429) (lf 2056429))) (node (node (lf 7822230220957885309074) (lf 8043735262827291246616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 8412697182392592056374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087631) (lf 134700106858516) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 8781505939988143390732) (lf 3211559) (lf 3211559))) (node (node (lf 10537312397) (lf 125354795368476) (lf 10537312397) (lf 10537312397)) (node (lf 17248559281) (lf 8486484164185122619456) (lf 17248559281) (lf 17248559281)) (node (lf 131407143526599) (lf 1130512369261789222) (lf 131407143526599) (lf 131407143526599)) (node (lf 774704900767711243) (lf 738675004102967322) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 11074117765) (lf 1116998269764829248) (lf 1071961172301299754) (lf 11074117765)) (node (lf 1515697) (lf 9150638997438796218412) (lf 1515697) (lf 1515697)) (node (lf 1679437) (lf 8486529211176512684116) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 828743704423596040) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1117018061242564708) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880044) (lf 9150620987438333214772) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 117112149942421) (lf 1103464381204840456) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952513) (lf 828743704692031500) (lf 17248952513) (lf 17248952513))) (node (node (lf 48929945346069) (lf 8855446045267516456984) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 105565599039546) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 1130500273559961622) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 7010501419716539875348) (lf 3350935) (lf 3350935))) (node (node (lf 15033958552) (lf 8043591158634331406380) (lf 15033958552) (lf 15033958552)) (node (lf 14161633475) (lf 1035940071326974024) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 138004682096682) (lf 61030076604459) (lf 61030076604459)) (node (lf 1053928081825431563) (lf 909828290133966874) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 40133852209157) (lf 1117004867103031372) (lf 8781623053369664536624) (lf 40133852209157)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 125359358771296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 6493947543058389352456) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 8855139800492854706200) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 105565330604086) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 1130511267736879112) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007061) (lf 8043591149838238384156) (lf 119309428007061) (lf 119309428007061)) (node (lf 137451705688242) (lf 123157785346106) (lf 137451705688242) (lf 137451705688242)) (node (lf 15369789635) (lf 1130500273828397082) (lf 15369789635) (lf 15369789635)) (node (lf 3277145) (lf 828747003898052630) (lf 3277145) (lf 3277145))) (node (node (lf 55528894275589) (lf 105564659515436) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 1035951066443415624) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726061) (lf 134703463465030) (lf 15906726061) (lf 15906726061)) (node (lf 1116987273641295883) (lf 7010555471708161441828) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 1335429) (lf 981884780365135883) (lf 855785095410728998) (lf 1335429)) (node (lf 10846928735012479320070) (lf 8265096202707324796972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 9150566957436944203852) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 1130525565414785092) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42334217805837) (lf 15436177510) (lf 7305793463174249873470) (lf 42334217805837)) (node (lf 7449468971) (lf 9150503893848021368884) (lf 7449468971) (lf 7449468971)) (node (lf 16175079631) (lf 8486529214475047567450) (lf 16175079631) (lf 16175079631)) (node (lf 991350) (lf 8781442887394336833544) (lf 991350) (lf 991350))) (node (node (lf 86321931657349) (lf 7084387477402337886232) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091751) (lf 8486457137089800208438) (lf 105015777091751) (lf 105015777091751)) (node (lf 51683154018330) (lf 138001058463756) (lf 51683154018330) (lf 51683154018330)) (node (lf 3277079) (lf 1071933684510441484) (lf 3277079) (lf 3277079))) (node (node (lf 981886983818403978) (lf 8412634117704157593628) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 1103500666968145956) (lf 56631493189671) (lf 56631493189671)) (node (lf 819738704393715736) (lf 1071957876451164182) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 4630585349) (lf 1053944574500093963) (lf 101166881308714) (lf 4630585349)) (node (lf 11879637129) (lf 8855419034664868462636) (lf 11879637129) (lf 11879637129)) (node (lf 129206509478091) (lf 131955623329876) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248952559) (lf 5460866824533992112136) (lf 17248952559) (lf 17248952559))) (node (node (lf 385041) (lf 1117012562409111563) (lf 385041) (lf 385041)) (node (lf 62125695672337) (lf 8265123228703135580212) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 7986864223) (lf 8191237149027105013768) (lf 7986864223) (lf 7986864223))) (node (node (lf 84022336846697872777953286) (lf 9150539907251877609496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 9150566945342316298294) (lf 101717107974297) (lf 101717107974297)) (node (lf 123160269373646) (lf 138001058529300) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326247) (lf 8191246158425383026700) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 8634085138372831739968) (lf 5033730115) (lf 5033730115)) (node (lf 16175128805) (lf 1130534359494672422) (lf 16175128805) (lf 16175128805)) (node (lf 837755296490422283) (lf 7969732114849716273178) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 13221798021) (lf 136348502523976) (lf 972878686393663536) (lf 13221798021)) (node (lf 32438747504683) (lf 7822239241346715402292) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336164282380) (lf 8634112170965712289876) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056437) (lf 7969660047360073564168) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 1080992560946429959) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 837769591081353270) (lf 3557187619) (lf 3557187619)) (node (lf 1098995421161226388) (lf 1130493675550572552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 9150611964845915668504) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184537) (lf 8633941019886220738618) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843417) (lf 1103489670912180246) (lf 1843417) (lf 1843417)) (node (lf 3162439) (lf 792714901499232276) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 100067101294636) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 1053958868151468104) (lf 55530236715075) (lf 55530236715075)) (node (lf 60480320782378) (lf 1103489672657010736) (lf 60480320782378) (lf 60480320782378)) (node (lf 1116978478823964700) (lf 8191210137324945391642) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9740205143286557491204) (lf 1008922871206674439) (lf 999903583229689918) (lf 9740205143286557491204)) (node (lf 24741830492172) (lf 954862082686779444) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731147) (lf 136354475212896) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 738665108498317320) (lf 2007269) (lf 2007269))) (node (node (lf 29139004465171) (lf 9150359763266782461976) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179412) (lf 8633941017687197483062) (lf 3557179412) (lf 3557179412)) (node (lf 136904298930389) (lf 1130514566271811592) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 7969822186296669536392) (lf 8855247889082935050268) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 8486484160886587736122) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1130512368456482842) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 738672805079711766) (lf 3318163) (lf 3318163))) (node (node (lf 12148056227) (lf 8855301941074556616748) (lf 12148056227) (lf 12148056227)) (node (lf 954875284410613892) (lf 1117018059967332424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676941) (lf 134704671424600) (lf 15906676941) (lf 15906676941)) (node (lf 918833285130780683) (lf 891813892295540772) (lf 918833285130780683) (lf 918833285130780683)))))) (node (node (node (node (node (lf 286727) (lf 1026919677798285323) (lf 7231979450987862016036) (lf 286727)) (node (lf 11611185285) (lf 1026915279751938092) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1117024657037197384) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 1130511271360757822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 106507) (lf 1117009265149542484) (lf 999906881764573252) (lf 106507)) (node (lf 129754184655012) (lf 1035926877187407924) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695943) (lf 128658296356966) (lf 1695943) (lf 1695943)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 8486313005409049673752) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1053942375476953142) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866671256) (lf 1103512759717183496) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244303) (lf 7969732107153134878732) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 8412535038512355262492) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341815) (lf 9150611983537613340730) (lf 4228341815) (lf 4228341815)) (node (lf 6778798148) (lf 1130494776941264932) (lf 6778798148) (lf 6778798148)) (node (lf 3342703) (lf 7305658333195195957270) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 1080963973643681803) (lf 999900283486847014) (lf 1597575)) (node (lf 12282290339) (lf 9150539918246993887276) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 8855464088253328293964) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855513644349823500462) (lf 1130522267014070342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049477) (lf 16644137080) (lf 8191246185913173721150) (lf 95118293049477)) (node (lf 12819243183) (lf 8486457135990288580660) (lf 12819243183) (lf 12819243183)) (node (lf 16107962574) (lf 9150621008329054142554) (lf 16107962574) (lf 16107962574)) (node (lf 17249018041) (lf 972878683709308936) (lf 17249018041) (lf 17249018041))) (node (node (lf 117110136316053) (lf 7822284261949826400280) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 1130512367516958732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244315) (lf 882806691430170636) (lf 3244315) (lf 3244315))) (node (node (lf 1946370068) (lf 8412670146501176623132) (lf 1946370068) (lf 1946370068)) (node (lf 106115691389105) (lf 123158187999296) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911075) (lf 1130500274633703462) (lf 16040911075) (lf 16040911075)) (node (lf 10201653272) (lf 7969876227838769135638) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 4630683653) (lf 918839882200645643) (lf 111063023042602) (lf 4630683653)) (node (lf 12416589989) (lf 9150593961442522431532) (lf 12416589989) (lf 12416589989)) (node (lf 129207314800843) (lf 8855419056655101018196) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952497) (lf 7453115184498247565320) (lf 17248952497) (lf 17248952497))) (node (node (lf 1433739) (lf 1117015860944044039) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 8412724202890844700724) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 9150639029324633423974) (lf 48933972254741) (lf 48933972254741)) (node (lf 7919747134) (lf 8191327221019652587528) (lf 7919747134) (lf 7919747134))) (node (node (lf 819738705199775878) (lf 128653061865496) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639129) (lf 8634103147273783115830) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 1130522263658627092) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 828744804740546580) (lf 3309867) (lf 3309867))) (node (node (lf 15100780697) (lf 8634112140179386712092) (lf 15100780697) (lf 15100780697)) (node (lf 13356277955) (lf 8634112159970596012096) (lf 13356277955) (lf 13356277955)) (node (lf 16712081637) (lf 134703328297002) (lf 16712081637) (lf 16712081637)) (node (lf 954848888546885643) (lf 101165404864538) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 319495) (lf 1008918473160097803) (lf 7969849220534656024624) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8633895980591412068404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 9150666041026793046100) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 7010438362724686807048) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1117024657037197323) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 8412553067204515938358) (lf 12550840499) (lf 12550840499)) (node (lf 53332287332377) (lf 1103478674856214536) (lf 53332287332377) (lf 53332287332377)) (node (lf 3285391) (lf 6051207673089068548108) (lf 3285391) (lf 3285391))) (node (node (lf 101715094462601) (lf 7822194192156302082076) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 8412634134196832010298) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 1103500666028621846) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 882806691967041556) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 8855256905078282829868) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 15301640264) (lf 55531042086981) (lf 55531042086981)) (node (lf 1126030764565946594) (lf 1103500667773452336) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 11543830572) (lf 7305658340891777351716) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 286739) (lf 1116991671687872523) (lf 7453376408669798318116) (lf 286739)) (node (lf 15369281669) (lf 1116987273641525292) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 9150539935839179931724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 1130522266477199422) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155211) (lf 15033491552) (lf 999907981276201030) (lf 1155211)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 136355146301546) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 828759097586614280) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 7084369463003828371480) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 8265060179407863906358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454554264) (lf 1130488178260787212) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3178773) (lf 792710503452721164) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 7527136358968959959068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372719) (lf 9150639005135377612858) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789637) (lf 138001058660388) (lf 15369789637) (lf 15369789637)) (node (lf 1105931) (lf 7969786155846221561878) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1335443) (lf 981886982408585274) (lf 7305793449980110340134) (lf 1335443)) (node (lf 127005875298467) (lf 126455380754476) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 9150639015030982262860) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974385) (lf 1103500669518282826) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 1035947770123173978) (lf 8781623061066245931070) (lf 774704907278172292)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (node (lf 5704933443) (lf 8634103170363527299168) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 7305766411889671651336) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283269) (lf 10201137176) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1071957875780075532) (lf 3195173) (lf 3195173))) (node (node (lf 10537361557) (lf 9150539909450900865052) (lf 10537361557) (lf 10537361557)) (node (lf 17248559295) (lf 131954281152576) (lf 17248559295) (lf 17248559295)) (node (lf 16040911015) (lf 1103489671985922086) (lf 16040911015) (lf 16040911015)) (node (lf 1035911486507892760) (lf 7969903249436533407766) (lf 1035911486507892760) (lf 1035911486507892760)))) (node (node (node (lf 11074084997) (lf 1008911876090232843) (lf 882809985133166634) (lf 11074084997)) (node (lf 1515685) (lf 9150611975841031946284) (lf 1515685) (lf 1515685)) (node (lf 8634058124478226456714) (lf 8634085149367948017748) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974931) (lf 6051198663690790535176) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1080989262411497483) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 8486529193584326639668) (lf 16174686381) (lf 16174686381)) (node (lf 48384216432660) (lf 1130480481410842632) (lf 48384216432660) (lf 48384216432660)) (node (lf 17249018081) (lf 6124985642184786214924) (lf 17249018081) (lf 17249018081))) (node (node (lf 100065692762246) (lf 8486484142194890063896) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115288703129) (lf 9150639002936354357302) (lf 106115288703129) (lf 106115288703129)) (node (lf 794712) (lf 1130493676490096662) (lf 794712) (lf 794712)) (node (lf 3309873) (lf 6493947549655459119124) (lf 3309873) (lf 3309873))) (node (node (lf 15033663640) (lf 9150666010240467468316) (lf 15033663640) (lf 15033663640)) (node (lf 13624729795) (lf 954875276826345544) (lf 13624729795) (lf 13624729795)) (node (lf 136355549855972) (lf 134704670638122) (lf 136355549855972) (lf 136355549855972)) (node (lf 981870486713761803) (lf 7969786158045244817434) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1368199) (lf 1053954472319729740) (lf 7969885249331675054128) (lf 1368199)) (node (lf 1417261) (lf 9150422829054728552500) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 128657491050586) (lf 13758931085) (lf 13758931085)) (node (lf 2056403) (lf 7969669054559328321544) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 864791188845625398) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1103486371437723656) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 7305586270103599759372) (lf 3211529) (lf 3211529))) (node (node (lf 12416393365) (lf 810733699665920028) (lf 12416393365) (lf 12416393365)) (node (lf 34088820228122) (lf 8412670162993851039802) (lf 34088820228122) (lf 34088820228122)) (node (lf 7181459491) (lf 1130493676758532122) (lf 7181459491) (lf 7181459491)) (node (lf 3260747) (lf 7305766418486741418004) (lf 3260747) (lf 3260747))) (node (node (lf 29140078338083) (lf 8486340038001930223660) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311491) (lf 16643981384) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177963) (lf 1130534360165761072) (lf 16175177963) (lf 16175177963)) (node (lf 1053936877918584843) (lf 972867685371428900) (lf 1053936877918584843) (lf 1053936877918584843))))) (node (node (node (node (lf 1106053) (lf 918834388870463542) (lf 101166210170918) (lf 1106053)) (node (lf 125906229436549) (lf 9150503889449974857772) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457193447558) (lf 128656551526476) (lf 126457193447558) (lf 126457193447558)) (node (lf 110620845065368920025317422) (lf 1130514570298343492) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217707533) (lf 15301640203) (lf 999917876880851032) (lf 42334217707533)) (node (lf 7449485359) (lf 8486421107193269551156) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8634085152666482901082) (lf 16040845519) (lf 16040845519)) (node (lf 136356019617974) (lf 7453277314084833198088) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 99516339626131) (lf 8486322012608304431128) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 8043735279319965663286) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 1103478675124649996) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 909804095509184524) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 9150449837458353291292) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935583406) (lf 8633995066380284166208) (lf 105565935583406) (lf 105565935583406)) (node (lf 15369543845) (lf 1103490771363348516) (lf 15369543845) (lf 15369543845)) (node (lf 702645114081869848) (lf 909828289865531414) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 872488965) (lf 1035930177937129530) (lf 8191246172719034187814) (lf 872488965)) (node (lf 11208532105) (lf 8265123224305089069100) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 125358553464916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 1103503968992739416) (lf 16175194349) (lf 16175194349))) (node (node (lf 7527046286980775231620) (lf 1053962168901124186) (lf 8191327254005001420868) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 128654940913716) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 9150666047623862812768) (lf 14698586323) (lf 14698586323)) (node (lf 2105581) (lf 8781505937789120135176) (lf 2105581) (lf 2105581))) (node (node (lf 7822230218758660702340) (lf 8486457120597125791768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 8486484158687564480566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087583) (lf 137998641741844) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 7969876222341210996748) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 126454307012636) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620231119024) (lf 8634058116775067467840) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135805726941383) (lf 1130514568285077542) (lf 135805726941383) (lf 135805726941383)) (node (lf 810733703893778460) (lf 6493992588950267789338) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 13221601413) (lf 1105992) (lf 972885277557686314) (lf 13221601413)) (node (lf 1450121) (lf 9150666019036560490540) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 8634103163766457532500) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 7010429355525432049672) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1053968763756265479) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 8855491096656953032756) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1130485978969063432) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248821441) (lf 7010429357724455305228) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346057) (lf 8486529178191163850776) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614280857) (lf 8043645209526441345082) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843423) (lf 134702523662358) (lf 1843423) (lf 1843423)) (node (lf 3178821) (lf 747678904822841364) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 8412526040109193527340) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 1117004865827602504) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 134702523875376) (lf 58830516477995) (lf 58830516477995)) (node (lf 1080949679992307723) (lf 972878684917268506) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 9739988966106397196292) (lf 14228185172) (lf 882809992917844030) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 8633941016587685855284) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 126458870415456) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 828747002958528520) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 9150287705672744402968) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8043645207327418089526) (lf 1482805) (lf 1482805)) (node (lf 12691792317210304249880) (lf 1103490769484300296) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 693631311247785996) (lf 3326217) (lf 3326217))) (node (node (lf 12416393353) (lf 8412526031313100505116) (lf 12416393353) (lf 12416393353)) (node (lf 137451705688218) (lf 125356808634426) (lf 137451705688218) (lf 137451705688218)) (node (lf 15369789603) (lf 138001058578458) (lf 15369789603) (lf 15369789603)) (node (lf 3342681) (lf 7010456384819777716246) (lf 3342681) (lf 3342681))) (node (node (lf 10773132750418740527108) (lf 8043645201829859950636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 1053965465221333064) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 138001998348358) (lf 16175177957) (lf 16175177957)) (node (lf 1116987274916986924) (lf 7305703376888051138596) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1597573) (lf 1008906381418037302) (lf 882806693175001126) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8412670155297269645356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 8634085144969901506636) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994831) (lf 1103512763743715396) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 80999653353768227677749252) (lf 15704612970) (lf 7969876249829001691198) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (node (lf 16175079629) (lf 8634103167064992415834) (lf 16175079629) (lf 16175079629)) (node (lf 8121139288) (lf 855785093397463048) (lf 8121139288) (lf 8121139288))) (node (node (lf 99516339658901) (lf 7822257240352062128152) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091735) (lf 8634031089679745056822) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033282596890) (lf 1130507969470382092) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293463) (lf 828759097855049740) (lf 3293463) (lf 3293463))) (node (node (lf 8043618171440365453450) (lf 8486421093999130017820) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362584112) (lf 8043735284817523802176) (lf 4362584112) (lf 4362584112)) (node (lf 65428391780423) (lf 1130525563267301412) (lf 65428391780423) (lf 65428391780423)) (node (lf 837753102903230488) (lf 7305766419586253045782) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 1409392645) (lf 1053944576715079738) (lf 855780690384781354) (lf 1409392645)) (node (lf 1450151) (lf 9150566939844758159404) (lf 1450151) (lf 1450151)) (node (lf 120410282221763) (lf 136353669906516) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194289) (lf 5682227753418909384712) (lf 16175194289) (lf 16175194289))) (node (node (lf 253963) (lf 1117012563684425818) (lf 253963) (lf 253963)) (node (lf 62126769446929) (lf 8412697181293080428596) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 8855491123045232099428) (lf 14698569875) (lf 14698569875)) (node (lf 7986864191) (lf 7453376393276635529224) (lf 7986864191) (lf 7986864191))) (node (node (lf 10256524826167014998022) (lf 119856968712216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136901614297269) (lf 8634085132875273601078) (lf 136901614297269) (lf 136901614297269)) (node (lf 15034212570) (lf 1130507970007253012) (lf 15034212570) (lf 15034212570)) (node (lf 3162411) (lf 7969903243938975268876) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 8265123215508996046876) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 9150593972437638709312) (lf 5570601027) (lf 5570601027)) (node (lf 1892581) (lf 138000520839210) (lf 1892581) (lf 1892581)) (node (lf 837755301926486044) (lf 747682203357724698) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 7231862348606289805445) (lf 13691314252) (lf 999900284157935664) (lf 7231862348606289805445)) (node (lf 32438613270563) (lf 100067638165556) (lf 32438613270563) (lf 32438613270563)) (node (lf 5167939596) (lf 8855473099850629562452) (lf 5167939596) (lf 5167939596)) (node (lf 2007267) (lf 8781316786604770230280) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 1117021359509012586) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 7527109351664846848054) (lf 3557187603) (lf 3557187603)) (node (lf 1098997070629994644) (lf 1103473177297993736) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3219847) (lf 7969660049559096819724) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507029) (lf 9150638986443679940632) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622809) (lf 9150449853951027707962) (lf 16711622809) (lf 16711622809)) (node (lf 17248821465) (lf 1130511268676403222) (lf 17248821465) (lf 17248821465)) (node (lf 3211591) (lf 855765297221943316) (lf 3211591) (lf 3211591))) (node (node (lf 3422904355) (lf 8043600165833586163756) (lf 3422904355) (lf 3422904355)) (node (lf 55530505150531) (lf 1080980466318344264) (lf 55530505150531) (lf 55530505150531)) (node (lf 58830449360938) (lf 1130511270421233712) (lf 58830449360938) (lf 58830449360938)) (node (lf 837764092583575559) (lf 7969885237237047148570) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 9740205143287027277830) (lf 1008922871206674443) (lf 1071961177267748926) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 12080185396) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 126459138850916) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7305649318299359805448) (lf 2007253) (lf 2007253))) (node (node (lf 46732801122323) (lf 6862999526919656341528) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140413874196) (lf 9150449851752004452406) (lf 29140413874196) (lf 29140413874196)) (node (lf 123709622493337) (lf 1103500665089097736) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260685) (lf 7305604284502109274124) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 9150395794262824747036) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8634058113476532584506) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 1103492969715548186) (lf 15772442819) (lf 15772442819)) (node (lf 3342687) (lf 6493992586751244533782) (lf 3342687) (lf 3342687))) (node (node (lf 15369281699) (lf 9150449846254446313516) (lf 15369281699) (lf 15369281699)) (node (lf 1026932878448541828) (lf 1053968763756265544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 138003206307928) (lf 15906676909) (lf 15906676909)) (node (lf 954862086109429812) (lf 909828290805055524) (lf 954862086109429812) (lf 954862086109429812)))))))
set_option maxRecDepth 524288 in
private def p34455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470e1ca83a91bb1460e3f680bf1b4e36fc0ee82a100ce0c4c10e87370dc61c1c39a86df0ed6346404391c70ce219948c180c501a633a48e182590665471e35786ad08fa12048e2cde52226378a8e1d14d1aea01b46df8d19010e1abc86b8deb090603140698ce902c247048e1838f01a200a40a451c382c2453403690fb036e039c0a451c1890612142438de51bc617541e08515086d460e3579183229a35d40de90d71bd54536048914ca3231abc2a251839aaa46840e09177230637aa3f6c0bf0d620aac8c89185232e47041cb839b06820c9c1168dd9073a02ec14e808b00de1abc68e82730fda0b043a4874b0db61b7c39f86fb21ae469c0689177035e12140d1809f000600fc13485d51a89470605f919723224614155806f0d6245c41cb839b064e08b46ec8d1d073a09cc003847701a21fb635687f10c221fb2003c08b04e6035400351bfa22638aa8dec0d901c244d46b951bb9afa444c6c051b980ee000409e51b7813e0b048dac6fb23671e343a551b1812646be24280d0a35b1e2438d51ab8e3646a63c48706a32308e48c8474f8dd61d3a8d3d1a51b0607046a651a5837206f46b551a3800a103a003c2970d5e1ab4160914b0e92001c03280690db6354c6b1873f222609a42ea8d64a33702240458d72a3230aac047806f017e1ad435886710cde0a1c8c8839707360e7418e832701a246548a380f92336370c6ac8dd91aee0a740dc808908ee023c337866d00ca452c06b8ced0096121424380b303ce11bc1ec519da33a467c13891a19aea06e46aa519f9ae606e46a9519d9a9e06e46b7519b9bb2466c6c75147811e06d48a3519b84e2370a8ccc76b08651c5e3c58716a29301dc06291490dd9465e1218dc2a3271e14394519185561ac4113839a9b2b365466e841f1b3144f635883a7063a0e5205fc0bf22f637ba05fd13d017e1ad48c7c2b3050d462e14980670d6203148a58707073a1b8c1ca8737062608728b2d153073a0c4c1ca515fa2be1cca89ed16502a2462c8ca8d8523260c4c8c78d0900c602fc13f8def1baa0a448c886db0e2e1ccc8a98dbd064e35b489e81b9027946468b281512326462c05f827f1bde463c68480d700c63754148826f0d6219c433286ed0e9201dc8c882c100720e746a5839702de0aac1995165a3260c4c8c580bf04fe37bc8c78d0901ae018c6ea82910d6245941cb81cd055606d46de8d4b22a600e439986db0dda01dc7028153063e35b28cac1b122ed464e358916507294646031815102b601dc01c8d4aa31f0934702518d8f161cca8c5c0bf231345ec8c251878f1a1c928c2c6b50511460e35886af0a8a14fc06781c9072d46062478544a2ff1e2c3ae517d8e4a1dbe3c687048013062c39287290dbe1b9c382876f018a0024218517b8d6245e615383ab072d02fe05f8e04a2ef1ac43579175812206728a0c6710cca01b40378333228102fe05f9170a2e71b6c3768076a2e31ac41d48396817f1ac405f914ea2db039c0a340bf818e375405f82a71bde09c46d082731a5e015405782ab1b7a0c4c18f8d6d036206d48b6516f8e3a1e1439c516d9b0a03840dc80671a96093468481530072035c8b5c13d00ee45a638b915f8f161bb2897c78d0e2102fe3589165072a44bc8b280bf1baa457c6b6516788aa10c28b2c3a91c09458e232844ea2c3033c2a2515fa2be44f606c80e12279457e03286b1072a0e5c189828f0556050c6de871f03ba08748aec6eb0e75456e2b385d8a2b31cec06286eb0e15453635886af2299455e86b8e3a817f02fc6c281b91ada38148aac6b1063e453e1d48394817f02fc05d86b10d5e02440ce81af034606c46a58d2f007e027c37d86df0e96030405d86b1229e0e5c1ce83ab058237ba8a9c1dd0439453e35780c7019e453c8a8c5451c75453e35886af038206f46b68d85229b03bc0d0514b858203143a491498f161c0a8a3c053015d451635786ad08fe11ec8a1ce2d222638d28a0c6b101960e6a89fc4e10d3544f689a8d84a277294c89cc68b0d8d44de1069110a26b1ac4357913381220682898c6870d3944be18f8e04a25b0abc1cb512b89de1a6a894c6850d91448e3409122a24f0acc1cf512589c2152a891c2e506154486349867b0da20d14355511f823e0d5e33d82e706ae0c2a88ec68d0d91446e33f82e7024e0c2a1bbc6b106ed18de31b86baa23300bc0188582a22f3cdc13b906ca22b0c140758130a1cb0f3c8725113812612341e78452a2231a041a68308a21f056c0738130a21b0b0c885c73322131e2c3a443798d620de2209c0710825441e035816d010544163b191038f0a1c722d4c4150b5216c433c510185ce0c220f3c0c9019a00d20f2c1e503ce19e287fc071091a104a87ec17b0a1d43ee0b081cca1f3125c06850f78a62153287ac161039d43ce03590f182f2020a877c51121ae4382876c0e7026543ae2ab90e98912129a873c2a90c554396049848d0895438e2b086ba8aab155435d50e199fa145468250df839a073c86ec6d70d75434e04983c921a5436e24390d980e20f1c20a50d78aae12242a050d580d6020a869c461090a112a868c48708251a7e34484f30d3d433e2158518a19b180435d50cb8856147a864c6850d3903de07b819aa18f1a2434f50c5897212ec01a50c3857618d2860c2e106fe0daa85fcb0109de2c9a85ec2bb04f1) (ReplayFast.packedGroup 6 0x1c943b587370442087c189800f00260e6c0c58431018e068c22a809d016a3452132c1810c1e453405f80b9052e1fb413285370baa27bc6b888d71b7527be045806703ba1b9c4e4c2690e6a271e3c6874091af02fc3f680b90302099429b85d508fa022c14b86b50d5e1ab40de8515116628ec143824f04a2235c06287070dc636ac39b86e691af035c67645378116183c35686af222645340368d811b6e38cc0de81dd0906462c06b80d519fa470469442bd8096020a132c08b0c1e1ab43579113229a0a5c137827104e6099431782bb057a14dc6c08db71c6606f403386e7090645623c0d1a90e6d14de35786ad08fa175446b853700ce1e04459453788fa175446b808b0d5e1ab4687808f0a6e1b8c39b86e71ae2361c243851500aa129c4e38bb68a6f023c35786ad0e0e03140de85330a6e35bc64b8bb700aa271e0e480ae91af022c6968d9f1b76023c02a806701661b9c22a846f0e6a387436f83bd23310996307914d052e099423e85d50c2e1e0c371873711ae36ec46ec0670dcd235e35786ad11ba170c46b89c71945237635786ad11ba32a44e3c6e70f0314546b8426584e609c4137808b0c1e1ab43579113052e34a46db8d9b1c66019c373805509061cd439b86df0dc61c943c1861704c60992307c4932321099604786ad0d5e444c8a68d81090e02bc8c881a31c6606f40c480dd228e35120c0d14d017e02e414b87ed0d6219b433285bb03023744047826504de09c430789c70b921ce43c085d504c6388c6cd8b6300aa09440598cfd08de107c70b4781a3b6022c8c186ad17fe185c65c87810f061b7c371876b0e6e1b9c6da8db7078210cc1f1858c8c1f09c4137808b23060a5c35786ad17160af41318ca30c1e1ce44e480c5030a14dc86b8d829393023c04591830e0a1c1c36f86e30ed61cdc3738db51b6e361c1e0843300aa458a4e3c6b10d5a473c66242659ba2060404587ed2306453405f80b9052e09946b881dd0dce1cd436f874104d2175439c8d8084cb1ad40c08265050e07b41048dd101161fb48c186650cda16ec8a680bf01720a5c1be873921de271c6db81dd0dce1cd436f874104d218244e491df13dd271e35886af0d5a17545ff8b89194632e40c1858d138e0f8c0568c2aa1df1ad414382970d5e1ab431785cd04a227bc2ea8ca3198e145489449ef9b6e33f437380d7221909966e8818101161fb4332866d0b76453405c80bf0d621abc3568a3913de294413285d50c261ce46db8d81030a060c8c5896b01ae477c8774dd1817202fc35791d51ba2120c24090d71c55475603680d701aa333c0b08083003605226e8d18503021fb4332866d0b7602e405f9183229a0a5c35790d71a1e09cc5174d0f8116344c6878d2d23aa1b9a0c0c7ed2306199433685bb229a02fc05c82970d5e06046d18d731b96339424080d723b234543ae8421083e37446e490d31b9a435c8f491d71ba6145445851e9a29a01b40b2855d03aa073c1c7916d036d479e381878b0df147668f3818119ca372c04791d9083e372423780570165479e05c81810fda339406b80bf1b9612046d19183052e461404791d90842107c6e88dc908de475c06791e58aba12820c0c7ed2306199433685bb229a02fc05c82970d6a466c6d18d731b9612048ef818104a20a1c6c481d9043e1ccc36d874923c234548f1c0d504ee0b0a8f0c08f009602ba0c0c2970d6a1abc3568251050e36240ec821f0e6e1b8c3838b8b030218244e341818302060c06282bd14712e2e35886ad0c122e224e4c6b10d5e32945c581831391477e03691d323bb012c02681b68ebb00dc8d1807b043e1bb400986db0eba103a39cc4850e71476e23e84811c45468e399873b0db61bac3768765234547663f6808f230602fc05c82971b46372c672848101ae475c06787391b9a0f04207875d0eca1b6c37586ed0e7601ec001821ea3af45346b9919b00da1ac41cd80d1062612241108dd323ab1cdc0de91d18dc6473638380c4a347468c03d51c78f121d828e1c06d063e05328d0c73b0efa1d928c1c06700d236d28aad1551c011b9e0ee821e81731fb405f918323421b9c03680b92383012c8e940b99b4e36fc0ee914d1aea01b405c82a100ce1ac4357915521ae096c6f5805523821b7c39a91cd043e0c4c2cd85a30736378c0678418a383023c8e387410ed6470439c8de50baa1454134843504de458e22a80b28e73023c35786ad22c51b9e8d080bb230602fc3f68da70542019c6aa8dbf03ba47446749195238635d410e80e10e721b9c38e813d02a2054c6ec8d3b075206d40e651d184b237628e7c263171547261e08410a343460c3f68da7017e47446df91d50196033c8e491a1239d47260ee91c70542019c35786ad229a35d48eb821f0b36168c6f191132392379406285d50e0a1b7c3b591911bd6145421b83b90829475e8a68d75238e0a8403387370dc61c1c06281bd232237aa8eac7ed1b4e02fc8c18dbf03ba023c8e891c70542019c35886af0d5a19c43368665072e0e6c1a0831322820ccc10e80d1229a1cdc6ba86e30e0e03140de8deb0926123c2dd8de31bca168c2ea8b89030a328a8e9c161010547460458dbea39f471c1508067018a1c1c37187372386473603391531b7d470e3588313238546868ca91a0a39707242a051c98d5e45346ba81bd0a8a37aa8c1d1830d62)) (q (ReplayFast.packedGroup 6 0x1b7c6b18d5f1aa612042d186e70e761bac3b2840f083e107466b90f11ad11b7e35686af22260e746e18df71aee12040dc80070e72347236dc53711ae37ea29bc24f22c6019c36f88d7030202fc05c82970d5e1ab412c8537222635946cd8cfd03b2035c01d875d0f060b0c1608607073a087c39986db0dda01dc0ab8b8b1c611e0e03386b10e921b6c399821d0626453a3aec2711b9914de12c88d7017e02e414b85371b3636645b184810b4633746cc80670d5e1ce48698d111b2a1d7229bc0bf0172235c8b18067052e1fb40ec878319fa14dc8ed8e2301ae087c8d18421178e38c23c1c0bf0172060446b87830dbe184405c8b6303b2458c03380bf052e087c39986db0dda236467c803b00ee055c7138bc787522e2e2ae81d496c7035c06a8739199d236605f84810e661b6c37c809301721abc3568b630e7212148698ccf089e33d40438277008623625b1c7330db61be401d91a3083e024c35786ad0e7212148698d23089e021c13b88d988aa028a3c1c067052e1abc6b28d4f19ae358c0ec80d70902168c10f91a3083e434c6af46df91ae060405f80b9052e1fb435886af0d5a19c43328d9f072a0ccc3c186df1aa23594889824f1ac6353c2d1827113dd1b7e3f680b90302235c6cf87830116199433886b1072a0ccc18980bf0d6a1abc356866d00ca236404991130b761b7c1279171050e361c067827108a629440188b63226a35c236fc7ed0cca1ab435780bf0172235c3588d9f072a0c4c338818106661e0c03288d92226022c14b81dd22a61cd436f874104d209c41398259049e34446cc8cdd232a120406b919d1715236604582971b6e07748a987350dbe1d041348271049e366a3c1cd531b9a01943588395062602fc14b86af0d5a19b43328093222616ec88680cf08a6368c6e580310902168c89a8bc711b208848cf87370dc61c1c3c180c5057e185a886c6b1072d367e6cf83a91b85367e46b83a91bf61fb40c083a90b3e033c063839d017e02e435786ad08a600c489a86ad0d5e444c39c90d7234e367c6938e2b0906001a6cfc481000e3472693c6af0d5a024c889844f08ca349a46bcd9f0752443446b914b03ba02fc2ea8d9f00ce023405c82970d621ab41ca83130692454c39a86df0e8209a415c90c91795443605f914b0baa44346cf88d708fa023405c8297171606e48b2827104e6093c6b791951a2145960ee80670d6209a439f87410db61b7c3a4873522ca0b028b1c6b106b20d1c1ca4b8b80ce0a5c35880c50e061c1c36d86e30e921cdc3738b8b22a5452e05f80b90302023423e88d71b3e44348c1914b237a019c14b86b122e20ea40678395068e07340d1918b232a345413b9162a3170234357919f1ae6031438286df0e4a062c28a85451ba5460e06b80d519ca345403581770579452e8c1914b233d460e8c581d922c7093c6c4514ba26a03a469b91770346019c14b86b1075246541ca8d15062600fc04f86f90df61b6c36f87330e96088430582c2a253093c143510d9b3e235c05f81810172354c04682970baa077412c824f19ae353c06b827113de09a4305874123660b0a6cfc1811ab21fb40c0859f019e1ac4332867106660e5488681b903821abc6bb8d9f1c0144363f681810d6219943388333072a0e7405f847d01721abc3568dc30baa001c68e91951aee435c700851518dd441e1388d10a1df013488348d78fda235c6d54e17807201da6e8c6af037207046b88dbb1b3f472c8bb48d7817e1fb405c8da30baa1ad435886ad07520e541a4824f050e361c13890c914a9167e35886710cca45c4199839a8a6f36dc2d18e22830306048a680bf0fda466c46b859f0b4214dc6db861116c5343e3c686fa96c71fb405c8cc5017e182c5b14cc581aa325e39c8d1296c702fc3f686ad0d5e444c6da8481230602e414b8c9705861d2436d8b6314761ce48c24c9784e2361c1278daa8a6f02fc3f6914d0302167c46b919b01721abc3568c97222614dc1388d9b049e37ea64bc0bf0b46077403380b9052e1ac47118cc51a1e09a439f87410db61b7c3a4873522a60c4c1ca839d0582035464b4d0f8c2202fa662c0bf0b4602e41398c978e72349a459c31322a5168635786ad1ae236042d191131af9167e8a681810b361fb405f859f1ae2168c6be806d192d167e05f88d7030202e43f6837d0b4245348cd85d5116636ec3078db50b3e1b22459c47d0b3601b414b81bd0a2a22cc6da8c97890e1062459c6af0d5a22cc1e084370ed61b7c3828779018a14e406b854719c2477c87a4b638e061cfc134826b03b606146c380c504a2035c67045a1817e06041be85a10d92060405f85a111ae175435786ad0a2a182c65485cd0d3a32aa46bd14d2336060405f80b9052e1fb435886af0d5a368c6b980670b46372c889860f16c637346e9847d037a145406287030e0a1c1c36d86df0dc61d243b5873711ae08745c5c313072a0e7430582c491af1ab435785a31b96444c6e6847d0026184421b426580aa02ba0c0d14d017e02e414b87ed0d5e1ab40c091130c1e09946d18dd31ae63734241808d16c6019c3078dd30d6206f446b80c522961c1c1ce86e3072a1cdc189822096c701b406b80d519ca470468a48d78c1e374c28a81bd011a019c8a6826f11ae031406b80d519ca34548ef91e091af09bc04680670d621c1438386df0dc6) (q (ReplayFast.packedGroup 6 0xe744fd8365066e20e41984365873a1ab4358836484d70b8c35686b11af209ac691839d06cb1bc41b24d2382160b8c6bc826b0e2209246ba82950d661ad441183b71ae6466c69182871ae209340ee8cd904d2035c4e4c73f22120b02411c6ad0d62208a135c26b049235d41718d79052a042c1898229139235c25aec2db06e127ee35686b113e20e044fd49c980ce35cc8cd81dd1392454a135c2e30492042c5ae826b1ae12d766bc86b30d5a1ac46918b5d13e20e044fd8d4d86820eda5aec6b516b9348e6bc86b50e222d7614382351aed208e3788b5c8e231ab4358871113e109ae0858249167e0b8c359821b04d60edc1a08822967f1ad4356808f05121fc2411c2e31af21abc3568b3f1046034424590d7170736143618d82967f2cfc17183871af12cfe124810b0d6a1ab4358912913e109ae6b882491aea0b8c6bc829502161ab43588b3f107a2d741c18b830e6e1e243a1826b1ae52cfe1718b3f1ae209246ba8d79021619c433286f1065e0d1c69180d7039a477c66c4d238de20c4c14a83811a452e0e0338b829a47019c160874d0f121cdc5c1d1531ae52cfe6b88d790ce2199435686b11a9a0cdc18a86f115d50b8e12482e31c2e35d2491c08f000e20fe8b18d232282366241cc235050d0b8e8b186710cca45341719171066636246ec42b5874e35da124c10b22f609243388665056a35e441c82cd0de2095459f483b84aa0cba41cc2b51af2092433886650d5a0e041c389fb13ca0d0459f4711870e2792378c3870d5a0e0457e42b584aa453412486710cca1ab419882b5059a1bc44f242b58ce2199419882490d5a0ad457e86f1870e37c215ac249070237c2124c6710cca1ab435889f1059a2d748bd8711229a095419891a88217042c8bd82488217092408582b50e210d961c18aea857308cc19742b58ce2199435686b1229a09541988aeb056a467c5ae42b58d5a1ac441d883f0d5e2dfc165819d01a207245c1853109123802124c10b0ce2199435686b1229635bc8a691bd056a376c15c824916b90ae66df914d1aaa376c8de86ad0d620d045758365062a08d46d342b5a37a1ab4358883f0d5e0ad45ae834106b60d645758b8f124606740e4869f17050ad68de914d0ce2199435686b1056a09261c1824915d50ad615c82b5229a1ac4356883d1072356c6e2918304e209cc6d68d911a3e0774126819f04da33c469f87432332054c3c486f100ed46f68a686710cca1acc35686b1076e0cc45ae91a995d6467e1c18df09adf35dc6b78d74a33b09b43a187410f121e3439b874b22a61b9c1c1859b23170b1431786229adf35cc138824f1add452e8b1914b22e235da8a5d163229645c46ec5183846a08ec6c882711bb54596705847d1c250b8e35891630735042e33886650d5a042c1be82e306e20b8416d8d73229a0e048b2918b046a460c19b8afca3174534048865d0d5e19c433286ad0d620cc4533830b01d206828b2c6710cca1ab48b2918322220cc453351658cba19c43568a7715fa0cec1844b3f847e0cba171c2e3167e093c6bb4b3f9ade09c46ba871184aa35da171c38705c50d961d891950dc6346413a8d8a85c745341b2837d0ce21994356838105c607b43888235066e2bf417d91828e23453433886650d661ab41988afd04960eda171d14d0122197435786710cca1ab4358866f05c60cc459c8afd0342067407481c9167e14c428d854b095a138426d8b1e85c719c435682e30676444457e42e3a29a1ab41718a6705f609c413a8255232a3462171c6710cca0926121833682170db41b782e305c20b6c12e810b0492459466c8d7704a609346ba82711add09261378d7919e2092468f81b123c1092613a82731b2209246ed410b8d5e1ac48c58d79012245346ad81a1232a03a468f8d3f01a6054c8cc806300ee1bb4377878b0f1a1ccc38891531b5a042c68f827504e636441198dda8217024435786b1033e34fc08581a30339067e04886af0d62067a8ccc0910d5e1ac401b80391a3e34fc0cfc0e90366067a8c5c6b122c645941cb86ad1aee460e1a0834d14cd45968b1914b22e245ec6ec5163855e453e1538006a297453433886650d620acc00382af22e20e6c199919504721b8a886c2e1070e0db2883c7110f1a1bba878c2db06d943866b985d51b0138c625686589c4f438466c4e178566001c6fbc2af1ba3122c6cfc6ad1a21366624580d09b2b125c2a04d898566001c15786ad0d620e6c116863b0c4935a60328dd3237a07040a1418188fe11ec0c04d5f8d620c7c1cd4d4f81d244d2691c2af22e1344631685c30c5133161598006992f0b6c17d4bc78f161cfa371c6e3220e34525b1c6af0d5a37348898dca91b3019c8a982210b46372a46bc7890e6d1e0e6a98d3719ca1d760a9813c8dd7035c06a8cce8dc709dc1398d888dbf1e2437846db80ce385a29bc5d51b6d06066db91131b6902e603286da800f1fb405f86b10d5e1ab405c82970302235c29b8db71aa23314049911300ca36d424080071b46022c6cf8395062645c40678453006244d46b881b901c21b6e06287070dc61c6c0a140078d5a1abc8898db50902354435886710cca0ccc1ca859f073a033c6e88da3000e325a29bc181017e02e414b87ed0d621abc35686710cca019c29b914106660e542cf80c7019e1b6c8898453003e00c41dc83c9226a) (ReplayFast.packedGroup 6 0x36ec2dd81dd0b46088c41b840f06260c540028d6b00f205440a64e1d8786374a6afc6ad0d5e444c715841f21a638720efc3c303be035c8f88dea9713168c5c441df878638cc0ef8d5f1c2136c66dd913d0fd9357e01083c3000e1ac4153922d072d077e01083c31c7611f4044806303760a8c06287050f1a1d040ef8dd2878700841e191d11abe034c91892009abf357c0108db10786474405f829d012645140de808900c61abc35680c50e061e2c37c92050fda376c8b89200a29f09cc8a752059b620f0c1528e34a3a31b0c1218e04a2e309cc242914fa42237421e1cdb1004245c48e883c301a64804153922e878700846d8917123a2024c35786ad019e114c1e483b9051e45140de808900c6031438387890ec2453c01080bf00c648646d683c31c0d47461be82b10d86384a8b8cdb11c6b024c35786ad090a45c2709c2551c09357e0108e351abe48c46e24d69890a114a05fc0bf1c25357e71a8021228a06f404480631baa368c6e282a11ad2487c8e88d5e9ad300846ea8da3054236c404986af0d5a033c22983c92409357e38d86b107360c4c6b48d531abe370a917c7392451481e0318e2d240e388290fc0d3243d38d601091f49ba300dc0514db18a2a36c491785150042367a6d8c0210a2a38d46e6829d228a06f404480631b62031406b8de522f637426d8c0210a2a38d46e6829d0d621c1c3c487371b3e382c1cd83131b6236dc918d17b0fd948be8b18e0a9ba31b0c7054db180c6454a6cfc6c31c69008604480630d5e1ab40108db11ba2024c889849108a638ac6e983c91c3a00f420f87391a5a034c6cf828f05520ab46f58dbb04e60774133807b233b1b7c3a14dd19b62008404480630d5a38cc2458dd1051e0aa415682af1bd636ec7088dd301ae07740dd922f085a4672917c48b00c61ab490b83c4a2170b148859152a45b0e9c70052178b36484e31d86229b63374415682a9051e033c0638515037a022435786ad242e444c227873908c2114c1dc9205245218ec03186ad0c46166c6d892131b6936c6031847f23a236c2914c0d701a634626d8c0630ec21cdc207841f0dce36c2902c515037a0224031921f16c63724069803708fe481290bc2ad05520a3c06780631b9a37946db80d70c76484e0ee86ad0c46166c29a83c4a40b107c909517188a6009c04980d0829305440a44021804245c415792291c2145c69148e1122e23802010c183030a02240318021240a0a3c15482af240237148fe8ddb01a600dc1399141013d48169028d9f8922367a902c0210a2a382c15791711bf5008628a86af0d5a0d9c90b8021004e0334902522986ce374a90bc3672452485a915c59b078948a61b385150306061404480630d5e1ab423f848b1b9a487c049844f01a600dc068845501420a3c8a052278b6610626f1c6ad0c5216e431f8de2a44b3714911d1f51ba5488639c8d2ca403384468f85152401487e6e98d150a2a1ce46e6521d9ada384c0708367031d477e36191de8e1b1c3406241df86ce175428b81df04d9486e6b585151ac948568ec9214a2871abc3569142a4331abc3568e091c22444c28a8e0aa42f2d8c28a8dd2a42b371414e8e12a4270314381878b0dda01ea908c455089d48260a9813e8d7f018c90441df8d7e077a907c10b21c23612906cd291a5e1454905c5d5086d476614d91d8a4130314381878b0dda018c903c03d083e01ea902c4531b9944f689e8e008b731ab42dc442f85360d9c0088013031e10bc13641e1a22638ca0efc1e103be19628edd1db1c5a11e471a52038e060312900c7391c1547fe8f382951b8946ee35786ad08f611fc8dd51fd8d5e1ab423d847f1c1647ee8898e08a3f347e415082a31b5947e66de829f1c2546fe8df8e32a3ef1b0c6e251d78b461b9a1e1c5a323ad0da62ea8b7f086e0da435e83c2a2b317545bf43c5a2b2087a1e1c3c3078a1962388c6ad0e2147d63618dd4a3e717546e251f184aa38024fdc9fb0e752b8e1c18ae2a39f0e0c8e74b578d5e1ac457b838716ad47ae03191eaa3df0d9c1c451ed8dbe1d3203fc06300fd47ae01d8076a3d3018c8a451e785360a446ed517380c645ca2dcc5b90c59477e2ea8e32833f00dc01c8d13033e34ca0c0c6af0d5a06028ecc2a31ba9475e20f840ea3ab16bc316516b80c646e43be873b043a003c001916aa373018c37a871f2371451624191448f031e0411051cf8d5e1ac41c08ae4a2e745cc38151cb9bb60c546aa51c18d620a9c1cd51bda35a1c9a3b7c015018a1dbc36e470b8e16099c3a3c77d0e8d46a606784a6a33f01b40a4517d837602248be47678eaa1d9a8c1c2a90e2145f61c481890ea6452e3be872aa283479c062512b86ce03148be8188a25336fc1b38ddaa213054c69e4d918dbe1bf26c4c6b11adf0a9c1cb4d5b8116099a691c381073d2cfe3a389fb8efa1c0241cc6852255208e8bd8d748e7f1df437447118c7e18a2378c70b01890b8e6bc914d1ab509ae6ac8249a29a35da0cec2db05f9042e085824905c6067413543659be20964678419d967e0d946ed86af0d6206840ce919501d2068c68f8d3f010e035401f809f0df21e2c39f8d1f010e376c6e2829104d207740ed8dad1b2208d46f84365a29a1acc35a83650de21c4441183b7232a093c14646f18ce2199435a8337066208d41a0828713f50d9633886650d6a)))) (q (q (ReplayFast.packedGroup 6 0x14de01080e523f2167404486af0d5a1ac41b38b7f031e003c13382731a4e184c29b8dbc8c271674044802106ce063c00080d90d621abc417806322a61b9c03b83130c2605440a3921c8d831b046e246138d5e1ab435886110c16184c5bf46c184ca07840108dd51c3a1b02132c59d0112018c0f091f9018a1c1c3c487370e0a1e343a087250e061e2c3768149080e099446c83671b5a475c05f48d98cca19b42dd802101121abc35686b116fe20cc0c7818d16fa003c06e81a30c22099c6a5920704de09cc02d80af1a5d09966e28da300420784332866d080e16ec2ce808900c647e406287070f121cdc20386af0d62375446c85a3070e2df20f0c59d01c60224356848b03c2479c1328dad03ba455490942658112018c06287050f1a1d04392848b0292008435786b106ce20cc0c7818d001e068c133826f04e609c41328d1380c6031438387890e6e1c0c3c587490d5a454c8aa8383231507866e2859d03c2052414a8b631b4618ec0448063018a1c143c6876b09160084356862322aa128c009916683c3078407191e70292008404480630d5e1ac406287050f1a1c943a08d3b1b5a0d9c419818f031a003c0d1826704de09cc13882659a2609946c34d3b8e0e1e2439b848b00c61ab445bd2170dcd07860a480210112018c357848b240a37140dd80c503c21c1420f878d1b921c943b5863b21a648646e6843108aa128a0a4c0e30292001c6fb814981c605242ebce1d0bad0526356848b227a038c2458ddb0376008404480630d5e1ab43588db1018a1c143c6872502921afc8c88dbf225248cc6f5414981c6376c0dd8021011236fc8948149031e0634210841f01b2037407081a31bd2377c69d8d5502be016c26b81328e230d9c18a8ae48d7f1abc35691c48c270e0416245d79bb637bc3618dea8293022403180e323ce0314382878d0e4a1c0c3c586ed00421abc3589129105e063c06c800101c201e40a48d5483c3022403180c50e0e1e2439b87050f1a1c94381878b0e921bb401086ad1b463714915807b0b3600040018623031e0874317837f0589038e01086af0d5a0acc0f0806f054a038c23b85d71bc61afc05f80d10c2622da35fd1450042387471545d788ee0a942038e352306476a071c0e322f6167670e859c81c745ec07181e1054a01bc159802101ca378c38891590bae1afa388c0bf1c6a47ec06845d78d5e1ac42eb46bfa3ee3752072c4890916039435f86c18d8638aa35fc4871c11039624584871c59038e8bd81e1054a0084044806301c61c4490a80c50e0a1e343b580e523e6078415280e30e2201bc01086af0d6247d42ebc36710660342071c08900c6038c2459215018a175c2448e108baf1c143c6876b0916122441b40e383c20a94010808900c6122c90a80c50e0a1e343b580e301cb371405f8e351162382a071c08900c60314382878d0e4a008435786ad0d6247d41b38b7f0d7e063c36186c11c42039407190d31b3e175c32c51fb915e382a8acc0210d5e1514715c6af0d5a1ac47158dd31c76444c1b391591c6547ce382878d0ed61abc8b2c545106f00840448e3b1ba620dc71988b18782482a3c0ce1d1ba516760dd81bd1c2107868bd81e0885f1e0406243698532454a0f0c0210d5e1ab40f0836908ee460c8b2859d23f50da60f086af06d2435c708436983c2008404480630d5e1ab435881bd085e460c8fc80bf018a1c143c6876b0b3a38248898e0b06d23712457c6af0d5a47cc45b459d817e36b4357866d0cca1ab435884070b4616ec45788b119462df40688609194a37141648263147110be0f08dad00421abc33686650d5a121c2458e090b7602fc2d18ca30c12192465241e18d5e10bc23b85450d5e1ab42ce91451c76120423e81e1243d167623b9182885f387491a9183244206ec0448063246a460c8fc80c500421abc35686b10b3a101c889842f246e0d9c8ef8b7e885f06ec0448063018a1c143c6876b0e821c9401086af0d6237548a1836703ba10bc2188833031a099c22a809d034609bc05a8d2e8b3b0084357866d0cca1ac42dd921f24721c143c687250376008404486af0d6238ec6ea8367031e2df436080e501c6167432c5235891647e491a8487243d48d63368665080e16ec91080210d5e1ac491a92398b462df41b392378d86374a91ac1bb0112018c06287050f1a1c9401086af0d5a1ac471d8dd5090a367c1b3923396fe48c60c785d70d8203940718658a45f1d7c916c78d0ed5113e049844ea457018c06287030f161bb403d8003078948866dd86c31b79487e71586c31c5948660dd8021011200441e0818f06ce3732908c0c5235604fa902c6ad051e3442900c327073547c635786ad23a3024c22951a580de0a9406845b9855a16e28c1c6ad230545c6356913ca2ab018c91543c3837602241e1513d855a4752010c0211c3b1abc86b4db1852a0a7c6d34d5f8d5e125c2a243c381c2077e18a80b880431abc35680210786077c8898e2b1c3a357c41b8e111b6245548d24db19c7636c414e84810112018c0ee85a3078920de6af808903760d9c41b4d5f81a6488241bce3b053a1ab435791131c5612040498063018a1c0c3c586f9106e37ac39c8485229e34b241bc6ad0d5e444c6af8e3b1c56120414e8063018a1c0c3c586ed0e0e1e243b08737047e38ec14e8e2b0902018c33686650d62) (ReplayFast.packedGroup 6 0x63635686af22260084031849123e200c41e491351af635d46be8d711ae600f420f80d700f61bb43c58733116d0606010810b03021d748a6882f03021d7435786b1012206840748073107645348ec8063031a35946a28dcd0072054c0459173018a11dc8a285451c6506360c0875d0d5e1ac404881a101d201cc41d914d23b2018c046818d018a11dc23d847d22a10636010810b033e018c381878b0dda101c2ea818d1a6d101e381878b0dda018c0c68d4a833f1e046b64181891645c424588af09161abc2a28073091620cc048914d10761abc35881a101d236c403184071b46067c6a88d331b76022c0a981812291101e039848b080e20cc048914d10761abc35881a1004603a40188db1124622d420d88d903ba022c031859b22aa1b9c23d873b1ad635243be831502a646e245acd63116a350a491cd37116a354a419cdb100421abc6c08d710a8a00846b981dd011a35d406b80bd1b0646ec6894407891645c42458833229a22bc039883b0d5e1ac404881a101d236c42038db711b335946a288b5862a054c8b548af80421abc2a280bc907746549144407878211e40468db10d5e1ac404881a101d203648a68063018a1c0c38287070f161e343c486ed0dba1c6c39b8407107635449048d3290771abc3588091034203a406c914d00c6077400a80391a620c548a944078d5e1ac404881a101d2453469b8d53080e368a419c48b004236048b88073004235d43578545004235c46b981dd08f2023414a80d700c61ab405e80c5078a1c0c383859b0f161e2431187490e6e18bc162838304391ce68f391ff1b7d101e0a986da80e7008408586af0d5a1ac407180731af202fc04881a10062101c2ea85d79ad2382a203cdc500e7038c0398407054a175c419440780e6008435786ad0d62101c39c80932226114c6be803103411ce620380e323f201cc357875d0a8a008405e873910761676361859c90771abc3588091034203a406c914d0042042c031808d08fa17546d18d371aa6054c18a813d0e3a1e1438480c501a61e0e8ca8d148e73008405e86af0d6202440d080e901b245340318dd51c761e0c04591450e3a1e1438487390189101e03986af0a8a038c03980210d5e1ab4203809308a600c489a8b82880f038c20391f90042042c8ed86c12446022c8ef86af0d6202440d080d9229a008405e8d6d1b7a0c5405c873981a61ce22ebc6af0d62175a039c23f00e520de04580b8906700840858d851c6a4382039c489019e38d401080bd01c647e4064810b0d5e1ac43ae914d03420364074807301a6488c39c85d5232a34a23aec021241d01ce23b80210216018c039808b018a1c1c3c4871b0f0617546db8d650eba35123c1c0631ada352c3ae8dbc80e711dc03180731b9a368c6a9808d062a03148d58782905f06fc6b68d650f0317546a9475d862a1d7239cd1951a5d1b060108b828baf02440d0802301a1063601c815300ed05268bf86ec81c7122c8c140bd837e070c6b5914d1b0500860718021017a248c91440bda2f6008607180d7017a175c11f818d0042038c06b80d3017a1abc35681491a3e02fc04787391c16175445a86c1090e034416583a3176d1b066d680bf0d5e19b433286ad0b7638242d18ca282931ac43578021031a0d9c419882f017a1b0406886710cca0522360c6b10d5e1ab45bf866d0cca121c2dd8b7d0c22384a0c6cdc51c3a02f49114149859620ec29b40bd8916460c07180d72452023c35886af004236fc6ed8367105e03441568da70d6602f429b8ae5076e1b048e540e5a30e1d7a05ec48b2306038c06b8dbf1bb60d9c35880210d5e48a4047882f01a20ab46d380bb017a022403186710cca0c4c19b832f22a60d040b1818d0e75038e071814901ca001a3b5c0632215039607281490d5a11dc1578d108293039423b86af029247f4395c5451c211b061ac814c829305241b386b100421abc5b9418d8efa073439581a30319184e13989ec8a6f473c5ab414981ca05248a28537090211f470e859d8d5e1ab48df45378d5e455a132c347065d0526072814916c611ec6af8dd2829311fc3c040e581c603940a4800683c318bc2458628829337dc072c14901c6008404480630d5e1ab42ce91ff018a1c143c687250e821dac13281e10a6e039405f8e092226382c45785d5241610d4008801308aa062c13481a304de09cc05a8d1e81cb03948ff859d01121abc35686b106ce2dfc419818f031a003c06e81a304ce09bc13982711a4e184c36185d51c56183c711453783c209942ce808900c6052407191ff018a1c143c6876b0e061e2c37c80210d5e1ab429b80bf1162382c0498739090a453c68f453783c209942ce808900c6052407191ff018a1c143c6876b0e821c9401086af0d620d9c419818f031a004400780dd0346099c137827304e214dc30986c322c9184e6a58d2f1b42016405745378d621abc0108367106602242448485106e483436180af1a9601646d041e183c2008429b80e51b9601bc91345378a6e09943578545244914de6e282651baa167404480630292038c8ff80c50e0a1e343b584890d8620da132c1e1055a1ab424591d483c316740a480210112018c35786ad03c247e406287030e0a1c1c3c5878d0f121bb43a487250e821dac39b82650d8214dc7048dad017e444c70586e72416166c1de90db1c0d)) (q (ReplayFast.packedGroup 6 0x36c40c0847521ae43cc10f80bd0d5605440e38d59027a1c743c28709018a093406a8d1c849b37a485f8b308483038c039914d00420b8c67e8e0b1bca3594120824d1b6201946db8d9b062a076410e873b0efa1c048ca91771a52068c203c08701aa09dc020809e85c709641714365802a1cfc39d42e3804233c4129c08d22ee06bc0d19195229a00843578ce919ae1bac6678cd3052a01940df803f04a6027c37d878d0e0a031423d90d71a09094e010827319c9038e039817f0216038c12b82bc81c7094c0714181830214da0cfc19f1ab10af60108cec81c7008467e8ce50baa038c68442b581d200d20c0c42b0301067e18a8daa8303067c57840bf80ca019c6a84073804201cc05f8cd9048235da05fc07300420ad4039824505c60d9c15e8073004206041b280bf046a33b205fc02119d21abc35a86b119ba0a1c05f436580421674713418180421abc68490d703010b8e8cb8072857b01cc11e8021047633b215accf1048237c2133c14501f101ce0398d770042096466c421f80a24352039c073043d09263468658843f00841b2419f87020ad20c6c5170cb106060108248817f09c44f6408380ce087a039c0bf1b6206ec04480731b6e373403381dd06ce020c0108cfd009643540bb8dfa810737346f286af0d6a1ac41448d2904e603544f682670e821e3438280c50a6a435c7194073817e1abc86b859f057a101c0c0806b009601cc1718177010501ce02583670d5e435c6d881bb0a2a36ec03380730f1a1cd43a8818d0706454a0c6c06b0d5e435c0dd91ef23a6067a039c0890e4a1d04229807283031abc86b80bf1b6206ec044802119c206347138d0500ce0774171818102c61e3439a87510b4222cc29b45a180da0d9c0dd808900420e748f78313028e03640c787290f0a1d141338271049e3372203c367017e36c40dd80890d5e1ad435686b105121684203827301aa27b43ef89f10a2a10b46dd80c503ba1c2a2d0c0210d5e1ac47138613199d0af61b386af21ae008435a86b119d237ac035851505c605dc12682871b1627b413a82bd1a31167e35790d71b6206ec0108ce51b7e368c6e9806b00ce11ec28a82e302ee0af40108ce502ee1abc86b8dd30112345406a80c50e061c14384878b0f1a1e1437c87250ef6167c0e785470a71167e06a80890346062c12680010dc6027a229c26f23c2451c0d18d4901ba0622203c6b505121abc3588d191a5a14544f686e3049a0b8e33886650d660cbc1db8536856b1abc35686b115d62b942158ade84d7122406842498d8634120f0d1410145067e28a921b062a36ea0c6c6710cca0cdc01086af0d62338466b8cf11c4e1c4205fc0bf01c6483c12b80210d5e19b433286ad0d6233846788cfd1a120d9c2ea8b7f1c4e183c2dd8b8919f106063a087250a2a00846708cf103ba0d9c918826c817f008467282531b8501ce133800f03ba063c6db85151b750086039917b017e00841358072817f01cc70b802100e6101c3f680bf01220aac03786b10736034424b8327030235540e08dea817f01cc01086b105560e6c1938181234e16743ae402180e61abc35686b10042024c05f914d034200c422980cf0b3d02fe0c68021804202fc0398249000d008605f80211ae235d401081810176030403986ad0d621d746b982af072e0e6c1ce831303c21daa0c0c0730302067c203826b8d821fb20cfc18101261abc35686b104d606840188453019e067a135c181031b02fc03980211ae235d4149818d000d06060398181056a45ec41d418180e6060413582e30122101c41f87ec85c701cc0108d730522208a135c07303021ac4155806f00c61abc17180910342353c06c80d108ee09ac062808b011a3732135c0730d620aac1cd831d0626018c38387890e3609ac884813c84d701cc35882ab07360c74010826a880f45ec03942e380e6060435882ab07360c740108d76830301cc338866503020ad48a6883b1b1247041d38332856b035c0398021104506060398181051e0ad48a6859e856b1ac4039828f072e00846b88293056a35d2124c073229a0abc2cf418180e606048b1819fa29a167c0394181804236046b8818108f638746c1418180423604046807300c61ac406287070eba35cc3c482af0e6e22cc1cd40bf80e6008433886650d620a9c1cb839b074e0924199407380421abc35686b1030235e404881a10062175c010818105c635e435786b1012206840748d3f02a601cc41d9199021602340cf8dad1b8a1ce42ea80bf080e47a40e08e110b3b125c8b8440788ee11e42dc8e08833f00840c082e3033e070470e8e10833f01cc0c08ddb00420b8c6bc86af0d6202440d080e91a7e054c41d86db0dda1e2c3818293011a018c062847708f61caa0c0c07300421abc0c084070e721b0435f86ad0d5e444c049842500421ac40cf91431afa06840188453091e16720cfc6ad0d5e024c35885a10042018c6ba919b1b0a035c24080c50e0e1e243b0819f23e20ee41e48d7b083e1032360c49122e1101e35781810042101c35fd1810179101e0398db10d5a1abc0c091130126109401086b1080e1afc6be8db501ae45340d080e91169101e03981810d5a1abc04986b1080e16860d080311ad1101e6d8818d084a00840318d851aea35c42d0848101ae067c8f883c91af6107c91591a30016087a0cfc48f0d81) (q (ReplayFast.packedGroup 6 0x367e043808b04f5366e109830e9b1f0b9c1874d8b869e0c426c4c685227d361e10683109b0b1b4c35d4d8387e616622eec6090bb936061be837a9afb110c2934d7b832a14a228ec5310a3935e6044808d0a3d35de342869a9aeb1b5435d4d738996193c34d4d7187b6161a6b6c12b09b935ae2bb8575006935a625b85269acb0b240684d63825a0c3a6afc12109b509ee15d827a9ab3041c0d54d558cfe1aea6a9c08d010e116a6a8c08d011635226a7c2cd076d352e0448087035135262b385de8a3f12b428f400b80ce1d948e3915d239a002c0414d45811e03426a1c057016134ce6a181b91a65350e6a18f7703823f726a1c1bf0376070c7bd4d33837a06ec7d1407b881e052403d42a39a663a441518e9c9a7f019439b9105028534ee2bc85e49a6f035422b804303c134ce14b82951d6d34c6697906f084641aa697c41f084241b2696c04b016134a630084748ee3035c14c81dd0ee1349e07481af03312b7e2f88ade9a3b033c251427f9a3a451c0da8053050209fc0e88ccf0cfe438a29bc5810a6d16de24485428b6b16d42db86789a3f14442a24d1d8762451c0da8053050209fc667867f1a310f4e1e983d10cf10a6e045829b225534661da86ba9a27006c8cf464b836a192a3c5c2810f1534460ec91eb22be0872684c2e5061134162ab81d49a0336440504cfd82c6073267cc5f30bd50e4e1d383928c97056c0e646438c96190c35d4cf58aca162a678c0d3006e01da676c55703a533a62fc86ba99cb0d9c14d80bd178e3374007826c99c305ec2ae86a90a1d33761b381bb031133661cb839919af0bb41bc4cd3854e09aa667c133027603ac1844b898c5618a45c1c5790bd52dfe1dd840c96e7186c0684b63a33e2d5e018841295e31dac200432b892e20fa192c32b064a19e2575c2af21f1124e249841895bf15cc2f549f18bde17aa4f7c0bd031527b624388b6939304fc88186e4866b0cd4491c6450c821aea46cc16323850a0e14186ba916f0f1c20948b580660ffa459c2e106d922c609f87170e1d22be263810c907f0abc315483b827e46f40c5483383ba46345e3821d04da0c4c417c36307251dc613980370ee107960f28218904705443f6c04b21a91f7e3b485e88f1b02c428b81d28f1711c405947898bea0a1a3c3c1b901c204fa3c2c5f30d751e0601780f1061608623bfc2af01a11df61be83a08ef71b7c03b477788de02ca3bac3c708011dc6134919d00ed16e6045827103b616e23b5c3cd079619e2239c055050611cc0594769855e0e623b0c2d905f51d760fb872b0e851d6e149874181aa010413b87408eab0f8c22c475381ce467a3a8c4ad07c2132219ac4a70a2e128a196c32d0cd60cd23a2c0e10285002604680088b730a442dc4741810e46da0f0c08703c10f1603383c4885f019c21745a980e216a239fc2930ed51cee03491a28e73023445843c3853e0f0a39bc47b23911cce0438dd08e630a644f7472f8042389a03dc06300f501de031807680fb018c03e407980c601e20c4c08903110876033821c8147021c05140a5810e0292134c08b04d1062e044818a831f02240c7440f80d2103a04fc087013d10ce0468432881b01a4206441180d21042111c067044508860338220828701940a1413f80ca04fa0a0c065028104f6032813c886302342184435811a10d2050c087014109b6045826c886f023421b46e18f121b82395c7890e611c4e3c487128e531e2c90147258f161da2391c7550f0d1c763aa877e8e371d543bb47118eaa1d6a385c7850ee91b763c686dc8dd31e3439740158dd20052372c6e500291b8637080148dbb1b7400a438986ce06ec14d838886d3019c1b4470980b24452383c07121a1112e049844a816f023c05b40b3811e02ca186c68106190c3e340830e889b024c2264451812611422f3c6ad0bcd08c6037823089b719fc26d45298d5e14a22f5c6ad0bd514ae357852a8a5b1abc29645278d5e149a0a7c06d029d02c604780b0815f023c05740b5811e02d22ccc67d0b31137e33f84de89b319fc26c44dd8cfe13722f4c6ad0bd117b635685ec8bcb1ab42f2430b8d020c2a188c68106210c2634083088d5719ec355437b8d620dea1bac6b106e903de04880f6833702440cd41998122066220bc071082d10660388418817f109405f47058d024402381c3cf21fd1c0602890f28df7008468446eb80423412373c0211a011b6e0108cfc8d83008467c46bf804233d232ec02119d1184e0108cd68c1f008466945d7804233c22dcc9c904d1168634786588b3f17f435d414780da058c0a3459d80da056c8b645378afe00d229ac0e7029701b40a5451788e2438a229c3b30d7617f41a68218829b01b40a6442d80da05840a3441b8c020a1a20ad1b30e810b8e2ae81d084a7008c0188414849b157425342418abe1aea11bc07108350686354850c833f154c2a141818bea0a22085c77d0ea5038e8a5873a818b1d543b840bfa2f601ca05ec78b0e4501ce1208dfb00e609046f8407380e645dc0d79195011a05fc3388665229a0904198810b0d66038c1db82530a6e10b421580bd0e72356403281bf017e08dc3718d8f1a7a347402280d503c102fe07182411bb102f6039817f0ce219948a682410662042c35980e3076e14dc21682530d5e1ac404881a101b2006c8bb9195011a197435a80bf033e) (ReplayFast.packedGroup 6 0x22fc3dd87fb073618a440988e284bb1fdc0e487dd05c2060c12e916511c5097624f809315be17cc2f585790b9d061e049808f012221d404e818704c6238c56f825d06e222fa12ec8d510ea031c047802d00321eec443840307360f9c1c38f30830f023c788409b90360b8440b83b11156024c3d487f7103e1eec45f827910ea026c40288e28137205c3d488ab0762206c170881f04f221d43dd88bf0fee1e44049808f010a0064015809115be23543fc87dd036e04b4408821903e63ee47818fff1fd206140c3809b012e097412f84268ff321d40478091013a0dc60c18efa84f3032413c88e30be61fe213cc7f704c61eec45f867f011e02448a0837106fa20a40c187dd036e1aec1db812d0bfa0acc40888d503e609e240fc8170f521fdc40d82e1110e207c434886f10c6238a437c0930be617ac2b185790cb21a3c46d48698126024425584ad0a5a22fa431c2e110b30e1c8a0483584ee3c4240fc0c909411ea61d88869103e20d444988790a96139c0e287a8906b032404780910f761fa429e8f2d1fb2412c1b3827320fa0eac82f481f90d20ec440f87bb106a1f3240fc81f0f9920d60648091111a14f441a481f8762023c01680190fd221e442c881f10c602741f083fd1e4d21a604980910a5e14ac4468531112520d60c18fd8904b18ec253481f8192024c047802d0032207c200847510431904253481f8192171c25348178f4a206a3fdc09315be023c01680190be61fea409c3871be1202e1f38586900b098c21590468f7f17dc35d47ad8bd617b42f7862a87630d6c45383b10f5a1efc3f44803820a0bf23fdc40108e91fe633f86bb0daa129a3dfc2cd011e0a140f6834d0d3a1a2464b87f88f5b0d6c45388130f4b1a2434e479f811e0b448b3479b85b21e6a3cec2d905f91dbe0478091036d0ec61ad88a70762204c1ac834d0f3e1fec16c876f0f7e1e6e08082fc8edf1e7c0e4869f10690ec61ad88a71156453c1a6876f07621fe4401819c87630d341d883a90f3a023c3cd87a504861eb413b8ee9062a3c223d6cf8b062a40523d2c08f207e09dc789479b86b20d341d883a90f3a1e6c1218f448f371e9464b869f0f351e96049826f003200ac10c8adf0cfa08d40e483a9011e00a40488453036e21a409b87bb103d1e761378093011e006401582630f4a0d9c782879d11851e96131826f012600640158ef91de61e7610c8adf192e202a3b7c34d06b209bc455914f0126023c01480190056024409883b107521f343b782630f3a1e9477a8ef90f2e3bcc33f82350432114c7728adf013a21ba3d2c029003204c4047818306ce1eb476b82731ec11e76131826f0126023c00c802b0ff21e74412810115be3bd410c882106ce07cc461476f87520ec40148019026209bc047802b0ede1fe43ce81011a6a3b447ae809d04ee205c2298f508edf00a400c8131011e02443b781831e1e1eb476882770f491eb63cb87bb0f5a040440247a58f4a3d7c7a88315046a3d5a3b7cef71ee63f147e4831504ee3efc11a8fb4885307cc64b4427884e10a43b74ef5811e0244765827304ea3d3c1238f4c9dcb3b9477a83151df93c3e0478f0f034a3d72782c27504e23c8277cc08f012209d41388ef891873c141398ff49157031c049839b00e5207e049881f11563e34461505189ca35ca7f1c42b0bb13d167f58f7d062a3f8a7a1c4e72299200e04780910f9303ec0db47bb812602448b447a59e860ea47a447978f2e1eec3cd81070f491eee081810110051e5e3cb87bb020a1f227a1cf4506ce3d0a80cc10705f93e36131842b20a23e3418a9018a2e306dc7dbc0fb05f93bce04780911de63ed41398fb6a2db07b464b5169896e14b22d3c5a70cf120a63688828a2cf17ec144516584c60dc2414c3871051457e2b38588a2b312b429890cea2af1a0435d51558a62146a8a9c03700f23644399515186fe0e828a7c029029d453625684caa2973dac7eb81a51e55451e8b4813ca28b015c05951438c2244e28a0c26306d510de23c83c1082248bc21b513d88fa0f042d18410a26b023423d8728a2570a7c0e191cca25307640fb5115869e444e091831088cf119c35d510b89ae44262ae8506a20f125420c51018c9243fe24384a2809f013c86a50f987ca1632870c4ad0a3543462b3858aa17f0344837c09106f141b615d839ea0d73b7c0ab8ec89fbb054c0ac8f8e9f4714542184b3f84e62cfa7bdc059026d2cfe04f8b3f1ab53dde2ea84328ef71dec37e4eb79b22027a457c047115d3a462f985e69c77131c27b4e358846131c03c9107021938ce07a91329c5b01949084e2b837206248de813e9c4f076c13a8d5a9c4715ec710c6950cf1105614882c1082a356a70ec29103b609c41344e1181de053a6e1c48d1b85382e349833f0d55382604e845e9bf70df41ba4df7872e0dcc66c4df184c6182482a4def871637ae17683749bd3159432c4de58aca16226f1c3550615377e08f830a9bb708141844dd9824e0d3c1854dd58da21aea09dc0e9033104d609d801b0269374e30486c69ba30224046851c9b9b12dc26c4dcb8bde1aea6e4c6d11b8b0d743554dc3879e08da6dfc6af0d7536f636686ba9b77021c045840583e609f21fdc3fb003e10126dbc465095136d602b846907920ff26d8c6750b3136b625b84da9b4f0b9c1bc4da3896e13726d0c38106dd))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8a3d9c4e100da3e4c7a586a902ea1eca205c07508161aa4270878f8d42228a371c70d0e3a14e236dc1d90439183e13190c088a7182c1c19138881701ac15e8ebd00ea15747af4317862e3a8c2119080862f108420e8ea0857f107c842407580da0afc01086e3062e107c21090b700ea3d847d340759c520c5c36d82bf0042114c371841f08421e3c0e08421083e42dc01080cd00c2248c25188a108aa183c69780d70d7e01d4127900d066a102c79b478fa16e0334037878f20610c5e36d82bf08a61b8c01080cd00e201bc18b90351b66108c3c7902e862f0afc371802100e201b418b8d611f56108c7b08fa4862f1b6c15f84530dc600840668071062e34c46f0878f9e1a1aec32284a30c1e228218bce2903820afc3718021019a01c40308293062e055c71290e31e1a42cc19a91b31e7642e423d8d3704e6416218bc293057e035c71481c108a645ac18b87a706be1a7445146e38042033403884a71ffe1b8c71289228dc73ffc06684a70042107c85b89228d7f11fc03081c10f1e000606b82930e5238b4376800100ed114e0668453094e20947ff807100de423481290990b46170c44c4453857e01c401090b4857f01c403582bf057a3a8c7538ceb083a3a8478690e31ffd0afe15f84530d7e05bc7df46bf80d633fc3738f5e88a71b6c066806b002e009435f86e719fe3a6449184a30dc6180423891bf0fce114c72446e380d633fc37390e28d7f0afc36d80cd00d6009c35f863b02de46dc49191f100e6331432e46bf819a01c40358017004a128c35f86c119ee3a542b086bb0c0211c43f391bf08a6391235fc0cd094601ac20e88a10c1e4704749856100d61afc00b80250d76180423887e7237e390c229c4531cf9183e0358ebd1e1a093c237828d0fce183c35d86e30cb9183e36b90c310910afe36d8e29019a01c4037806d00d601843078e531cb639546688e4d1ca2397423f81c10526107472c8f0d238a21247ff8e5f0946228422a846f057e0aec71e81e1049e01047274e5f80d601bc72880711cb6009c00b849f0c760ffc72f85bd23753ffe06684a7111e18bc2778fff1145471606690dd1ead46ee2d188988db71b6c066807100d609548dd8ea31d4e33ac20e86431d423d8425351bb8db603340388649094e42d685a908d1bea108c7b09080a16b107c21090b7210a3d8678690e29d3738942118e149c533a6c7148f61237642d28dec1dd0789465e0f98300a16b107c21090b70ac242d285bcebd1c3142d6210841f00421aec7868557216d411e14c88dc9c533d848dd8e9b0aae38a27f3d19709453c36066846d208e128a3bdc0d700e201bc7f38f0d007609dc3bd87329c53158401080cd00e242ec7148423237a42d274dcf612376155c74d51c38bf61aea205c29303b209dc0f080a308161bf446b8082a38301c40358cff19ee10746794e7d84e609dc73e51bf9142212415d87e69d7b009c00b867f0cfa100274dc0cd00e201ac7638ea91d86107475e824f237e1adc36b86d304aa212425188a11d3611bc15d828d0fcd46fe03580711d863b1c20e8ebd0dd6340c06691bd92461aec23684a2a37715747b051b78046005c34091b6a373455c01180171aaa04da8dbc67f026d1b6e066806b004e47c405fc0bf0db546ce066864108c6128a8d5c67d0b3d469e32882fc9ec3223c2a38f60a34735d40ea519d8daa221a8c5cd7522f53d867b0918b0a91452601b9148a333191435d4f219e42003420847b38d421eca8cbc5c907fd465634286c4a323110c2f2518b89de228a8c1c5230a8146060ba84d70a1d45ee0bd81d4a2e70f042185169895a1322468c7f3101a07cc468516783e61632823c027002e17e42c983fe80f7004c001807aa02b0f942674fff8b9a22827fac027002e164c2004fc98bfe1aea7e3c105099d3f1644784e310ad3efe3d3888f09e2215a7b0c06b1f1a3d827dcc68b1f6b182c3624f8d819a150a7b9c8210d753d86375867b019a129c6de8821819a20827afc0cd1eaf248c2534f4fa11e168c84d47c5870644723c9c7c50f253d162ff82131b6336c41844825819a2092790c29300151cee39d80829e1f19cc33b81ea9dfb0bb41bd4ef9877610742064ef583b23bce15080829dcb136409b4d35892a08da5c1c16503a92cfe155920091b711a41e4844a917f0a5c06a91cc915714540c7489f85222cfa3a2c1b90e89224e0d880ae8fff0f5c33c415b82b6467a3d0c29904451e66079814e8f271e4c3d081070f311f163ff87b7020a1f123ffc10302021ffa446c09d0359221e35886ba90f31a4c1a486aa90eb0f94437c5670b0d21a619e9122905b0f8c2c348298c9a1a7240fc8050ca6176240dc44308e9205e2b2858690270bac08d830e900b14c428c47f98c0202b414447e987060e823eec09317051f361db87a9856618ca3c8d0891d56107c84844279d0e407c20f90208807405c81185d520510ec607d82fe84bf097c04d4371811e17fc109828a84bf023c1668205050909761028310830f1b4428086aa813720b440d809b030e1fa40e487cd07621b5c12e81830aba1aac13c825f04c6227a12fc0911f8d09761d886d7070e0974131889f04f2097c35542798192031c04986670d221eb212fc88d012602442a9852a84bb0b841b541878136072440d88170762032406387f70fba061c24f88e904ba) (ReplayFast.packedGroup 6 0x25944b483e712cd1afe25b85288c4b15f401a462381a63adc03b4613891e460a0bac5f30afe11042f2410d8da6470a051c623019e1892036c60b0d8d01ae374873480c30b6432c40178b463bca000c0cd00de01b4035800100c2028c00b8613021a05d42108039083e3e247d388a104aa3bc47c780d30d7e128441284551f66168c1278f830f1e27ec77a46bf821a005c030800102ea1084036841f1f4e3c346b3806b0c26438a0bac06d00d6184c07d8cd51cde10747348cc51e1a39b47ff81751ce21afc451871d8d9e1aea35fc06d00d639bc01184e909ea1f9c3d388890a2a071c0cd8e6082eb01b40358cd50c261552086c06d00d6005c30980a300c215740868cd51131043620f810d00da01ac3098f5e821b01b475e8d5c802f043400b81750145167e0d880b082f71cd4041410d802e05ec05140178002005c0a980a3021a005c03084210d410436451835f0f4d005e000801702aa028c07d806f00da1e9c08681cb10920d7c45184e910ee136c334867707420df419b83831031043644784ef06be228a00bc10d00d633fc37380610002033400b84a70b3e1b547b9459f80d60184000810d002e074c06684a10b3e39240d184550d7e150c76346bf800200fc06d86c110921c6468780a101aa0e922cfc06b19fe1b9c410401781b601ac01180170a8e155c76381c108fe1b043d38721038e1c743e585390a22066c73d81a50a2a3924762853d88ca02c2086c06b19fe1b9c051800101f605440868ebb0a7a07542b084df10ee0f841f2885f0b3e225229ec0fb07663dcc26f8792821b05440358cff0dce3c348718f0d019a0432051c00100d6028c29e86bf02a6055475346bf8a7a0184036806b1cca10847cc453d8146054403582bd00da1afc6ab853c8d7f01ac051800102a633ac0a882bd0a7b033435f855d021b468c25340a380d6043467580a2821b043406b80d300c2107c03582bd0a7a416c4508f1e8a7b04340698061083e108406686490946129c29e846f0aba421229ec55d1e550436000803900ee043475e806b01470af4066853d01451e4684d90950baa412a051c06b000203ec03680a28d83070409f410d80c2107c21090850aba018420f806f203e1bb48c680cd00e201ac25388250c921e4482d85a3052e23748224061819a01c403586c100c237d4086853d8aba3d5a086c10d000201b403880611f2a054c03580fb014705f43d34061821a0004066806d004e005c12a853d0f6601847ee8fe700e201ac36088a11e46034c01c845501461bbc03b40a381a601c401c8d0f0146093c7fb8275208101863d9853d00020434038806b0d8222840304cc5804e005c458c46121a61dee6d683fc80c322c40668027002e3f9c230845502a6035c75e803900e201ac36080770dda1bbc687824f0ef60a4c662806119c3248c8754cc580e2028c3c782731fd9018603880611e7a3ce40e091349163035c01c807100d61b040368fab02b201dc37786f51a1e1d3c4508eef116211540518277049e3e02458c06d00e201bc7c38293019a009c00b84a307fe18bc2cb82c304ee3e02450cebd1043033419a47b38a7a3af4038806b0d822262395c27703b20a4c3a087b3073a1bf439588d72252087417b831306c11ece13b809e827b070409e453d821a14f40004713849e0c3a29ec25500e201ac36080fb019a1ecc44c8d310e26137c29e8641094618048df8793839607241a687928a7b1c4c038806b0d821ecc86e853c8e2701c43d980cd1042129c32287129133033435f855d2316129a3d9c67f19c23a6a389c07100d61b0435d453d80e201ac360853d1d3603343899199094d1c4e038806b0d82438a29ec55d22f50436038806b0002043475144738116077436e410d80e201ac0868ec119ee1b04239917b07663dca239c06b00e204342ae8ec0834315740e7410d80d601c408684c3098e13a475c81a11fea01ac0388cf70d821aec1d981d30d9e228a0d0c10d00e201ac0368e6b02aa1e9c0e38fc4821b01ac038806d1cd6055407d80230fce0684722810d1cf206c40cd410d80d601c40368e6b02aa03ec3f381a11c8a138406d8cf70d82033400b81b9027e1c648c3810d016202bc30087cb10ee222426f818311b63afc45586bb0a7a3b0a086c06b00e201b4735815501b606e409f8719225e461c0d08e45019a068c086818b008e011475c8e7f11b63afc28a8ec308e601ac0388cf70d82033435d853d8ab214f20d0c06b00e201b473580db034239e40dc88b10f65068601f806b00e201b473580db0046066c0d1810d0e1e1c4c38b86fd027e02ec04f81a11d191f9e2708dad10ed1ece01f81a50219102e2fc8d8480eb19cc26e400180ea102c44c80cd0816129c000806b057a33ac491455b810e0a4c06a870c834309cc13a8e95048e39fa0bac55d03410006000802100ea01c43d987e70ab605d46fa86ba82eb156c010807102ea350435d4175804205d48dc47e780ea1f9c44cc17b03411f9e000802100e237d47af47b38d7e01d23c7c27701451afe2ae882080030004205c55d00e900060008151083e102c03a81a1004237cc7af4001883e38a423f840b00ea0334038806f00d601843d981c10d7e407c3c784a7104a19243c8905b0b46035c79080008f1f13843d385030f1d1afe71480750816107c3d9806f0f4e05d47ad82550d7e)) (q (ReplayFast.packedGroup 6 0x30ac8df897aa38307cc3b051bfa3762a644da51bb933a07cc8cb86a1098e43424bdcc2b12ca46cc4b44971884a258c4bd89710b7a3adc4bc4971884a25ec4b8897715330f9c6a4845d04ea217a3aec5c910a61d7454c842523751ffe1ea87fea377041c51891bb013a11741f38c80a377465c6124a99884a2a644ec809d08ba0f84544475d8b921d72893ceb714a51d763ae88532192449c083888d084a3adc8cb91b798521704611512b9cb227ea893c425224e46cc5278eb70b822922893c425142e3adc2e08a1497a7041c34d830109d207cc5e94a078d360bf42748657099a0f9c503475d8b921d7275bc56b0c221762542c45d07c22a1204cc0991a911d762128eb706c62acc893809987ce456c14e845d10be027404c81db0eba389a893cab314f721d453d50b38b82270a6b9c5c115a52ef6176838b06f52e5e34a888e9527071c09b4a7d93b22b4454c83e71347027422e48538b9a214a4c9c2d922f5214e6158853134642cc61588532376264c8648ba313830e8c1d282d70566466417d4993932629ca4cacaa50ace20b453e499387460bb43f48a5c931f1e745a14853a16630ac549898f10a6264c4dc4853a16630ac8dd8093084a214c5cb8bbd22d619f45e083e7225612146b24993985646fc2128c7922d6198c33e837506fa264c0838d73198230bc1f391272255264e5688a9907ce0b3c895498f952642cc61591bb138246dc4c7899322d619f48d98994a36f26cc8b586630efa0dd24e0d0b3138245ac4fd867d02fe46dc6ac8095208935ce6b984e9090a215c85f51b7884a46dc6bb84e914fd27068598c2b23762702549d0b3185646ec2a389c1952627028dfc0cf05921134144801f016146ee1688e99850e0a24657c05501612a4e167909487470de41ba817f06fa06a41d1809505660a224e0d0b31856109474c8a93195e270460f8ac907ce469e0838dba952726cc549810706020bf40f682d705160de404a817f1ab12a4e56391a715253a6674c90b31856109472991bb138a469c4d051bba3762f148d38b9aa37746dc08381a7035a05fc04a8377051246e61be9126a36f2b4c54e91a787ce11748d390d0a367159c40551a783da025414551a3859e46660f68286a31718448ad518387ae160a8bdc1ed05f545ae3698886a2ab12fc0cb8528a257117404a828d225307b42c64dbb9b761332878c3e7099142de35882ed1c4542d61e7848d089942ce615902ea12b08241434e5b8792396a82dc3830d9141668638a60a0a3066c1bc502fa05e127c0e95045859e0a22820cd65006a02ac14450359aca0a1c14480ab03f600d2817c2d108ca0a227ffc089010e35627fbc461090a136425c84b723a13fd62dd85ce9fdb12142534fe79b7a14327eec093218a136426d83c9023200d27e2c6b112453efe24291d09a5f024c01a81311a5d0ad604984d909b60f2415a4d6d87ea35b27d9c34106593eae33f8dbe902b217400090c710292176000885c9f4b03ec0d34f8f8062007c09b4db39b662b627c4c61119393e1e7628acc86d70e041b54f83a26606da7c0c4e518e93dce1be86c88e3b19ec38e4f6382fe147a7b0c68d1ebf0e0c3634f5b87b621ba763c6b11d8d3d2e2748d769e77041c0ce4f3789d22faa791c4e518f13c861be86c694cf431c5334e5f9cbe394c7628caa9e1b469c34e4f05895a13322d0c56505b21682631cc630c163172600c6090c22300262fc6090c22317a779c531186539162738e449de313bc5ec4eef8a6231aa763c67d12453b1625688049d83041c0d64dbd8cf636f275ec4ad22a9375633d8dd49d770f6c2664eb98c12465275bcd4915653a6e166828c9d33394c6474e959032300a749c10720a13a368648c649cff43246474e7d89c62faa73dc3f71ce308542cc4e6f8caa0bf2734c60b2271216e000885a9cc307b41804e5fa19232d272ec1070601396e10485989cb305fc0d34e5389ca35da728c4e309ca3012727c3e521a139362718a7e9c93138c2728bee9c8b138c4974e43820e133a715c38121e138a62658dbb8cae0bf26d9c5df0ace2b4a6c3c4e309ca2a326b3c4e509ce242a14dc1bb05351e060738780913f035444f48c39e0a230a45fc087117d35861f188169abb019c8954d3f838234fa39fc0d70e7d1e3e020878e8ab7019c2ad447380ce11ca40fc609103d22ae0de88aa807700ec8944d57854e034239cc0e11c551cde23c873886bb01a439b418786ba061a6a8c34d1b0d1cce06987329a830b9c1ba4869823e21a2451c0b100ae228a69bc055043134c62e182369a5f0f2426e4cc58b4601ea616c1950a5530ae0ca89fb8a52237633b8378919b02240458b5c9147007c0298da308a122860f985888fdf1fbc3fe489987ce11723f7cd530fdd225607d830090e3065435f47ef811a022c3f785f10bee17f4435c86d0bba21c23f7c7ef10d617e42f988cf119a2226046808b0bb91fbe6dd87ef0bea180444447ef8fc617cc3f7488f85da0cba3f7cd510fdd22266a8886c8ffb354c3fe480989fa1aaa403c4d90cd21aaa3fec7fd0bfa17cc4048d51100d21de33b83328e770b9c1bd407b80f61cea3d0c1dd0f41217e1f390d090930f9c70448258d2a105a410cde50b12159c61548198c1618245ff47e798c20f9c6164623806e188a3e5d16f02811ece0b487ec8f4f076414f821c8f27) (q (ReplayFast.packedGroup 6 0x21541d187b7084a0ad45cd89ff013a11741f18b94856b026425b887122aa14a415a885507461edc212885b148e308404e845d07c62fea42dc4b70a5205fc53e48558f6e3212428c17f084a276c4bf8ad31b66069c0d480fb04ea1374406c3db21a11f6686883b106011ede04c88710f6e1f644da47b7813212dc3db85288fb312dc6c48f5b09b11ede0bf81a701f6362426d42b5890a11340198027003e34bc27f82b48c8f027422e81ab07630f6c07d84dc8747191c1d8843b087e02648aa887101260e8c3ec8bc510aa1eda3ecc093138227143ec87b79aca25aa1d1c5fb101a29e41d1897e8c8f0ec421d843f013212dc294817f22aa21c43db885b0bf619fc44388510c8e25ae2fd896a93330bb41c8837490a317ec04988512069216e2fd867f087645ac25b887110b627046bb84ef1331216e2fd80931aee138426c846910b6359414449c18bf627023dbc43b087e17ec0498a4b0f6e40d24b5c287114707b48af43a3a0820bcc1d143b18bf6026433f916b096e14a40bf915510e210944b588a313962f148ad861123462f248688a2107b62bfc26e82d90761272e25b842513962a1453e87e913112a165a18761070607b48c7839e94fb069c07d84db09c2152c642915b0d860e824e5c42505da28841d18eb7139529ee75b8cb294430bb425b867f0d621a5485b8679089a15f451081e6914725ac451809894971a1434d84e11f4a36b2451c5fb0d0a21c434d84e11b5a03ec18081ed11460a2a4b5c425219225aa510c8a30516285625b89e580ba016426e40998b9a026474685cd0b92279404c90c9084a456c30885c318c1281e1cc837493cb02648648c5a93c7431c0f989e485f312b4639409981320be42fc896292ef35dc4bb49d787ce45a24e8c56700c2278217cc5cd05f202644d042f981320be42128e5e9387138c4e142f98b9a026417c89a1890a26824e1c3e5099126ae4b68971138925ae56985c31442456a4b4c17f06f11e4e30886bd8d161b1217cc5c905f1177e1f084e322d113161168b9685f325a404c84250f26131425682f912d6159c8ad85190a3e1af42ef42f9895a1a144d585671e1a0be46bb49ab9f0235da262c425098a28fc4b8896a898b1a144d585671e1a35dc26282f98cb2131c17c90d09357394c649479393563e1c25686851d8a2b1c2b3865905ae1e4a4d5cabd1ca62b124b4c0991356109486489c3196225a461049c393863b144b48c1c938732848ac8c28935740bc16787f89343127c227499f87ce13324cec17f06ed25de8a68ca092d732c47628ca092cb0bb48284963890a113a3c9cf6306f1177e32c817f05ae0de204cc0990bbe17e42fd8c2b0f2630344d58a23013a27ec0bf81a88f2743243c985df013217dc212896312e217dc2fd842512d6289a4b1cc5b1d6e2a3a3c9c5df0bf202642fb8793155102662ef8425185602644dc85f90bee17ec4b18a7d020e465c5184963984a2b444bb8a4a813310944b189651532177c2fb85f91856267404c8963084a3adc4e1899f0b8227124cfc425237d26764b2809912c625de04e8ec092cb258c04c85df185625942fb85f9133a10944bb91bb0b8226824bbd18b133d259604c89630bbe17e42fb8acf084a3adc8db868517a5258e4b18965084a25a61f3845892cb177c2fd85f9185602644b281072255258e2ef85fb0bf230ac04c89630bee25a450989770b82293a4bbc1070d0a281a4b1c42512c646cc2fc85fb231628524b1c5f70bf63adc52440998132177c615842512c62a642fc8a7a92c717e42fb8a9512ee02742fc85f7152a109454240999856177c2fd842506c617dc2fc896313ae02644e849958d260d1419745df8b9217342ef496b943e456c308899490a70b4c1db45df90a6177c54f8c3b143243244b88c5a8bbf17242ef49678d2a0cca3aec4e917c91a6629286788bbf1a6435885df1b7a323a2efc6990bbe214c3ae8c2b084a259c4b8896a91db0414476496b92da456c30885c112d5259e4bf915b0c2217044bc475d8d6236f464246998bbe1d7424f8c2b0d4213944d945df8eba214c34c85df13c6259c5438acf83e63972543c5cd14a9278e749849f18f1177e429875d0d32041c2128a870bbe2b3c8cb810718aa1e7475b85c113c52b3e2ef8107084a1e745a58eb70b822d122efc107084a2b3c6f785df232e17344ff45df85da177c2e68c5590ea283a567c107159e315472c8bbc98ab17345e24acf85da109456785df820e0c0417e86550bbe09d41388d59073e2b560bf8d80959f17345274a878eba1a640838f0c8d331a6455b4a218c222b5234cc4250d3228848ad8a8710ea17045464a878c2221d45434a219ca6127c5584699884a3adc5678d730d32127c5104aa5845a0992510cad31ca62b1a4bdc1f305f525ce0f98cf492cf1734660475d9856214c3ae897b12e626ac4b384251d6e26a451085bd134d28864b889aa92f71d744bd8a210b8e3a32510c8530eba25ec5118c0d013a109462b845d07c62f724bdc5c90eba214c21290c912f6109475b8a2112e2316c547c5c118a9288651389958b8228824bdcaa5155a456c30885c1154d25c60f9915e8f272654547475d98561d744dc85c910a630ac3ae8971084a25ec859879284930b6412450b3884a470c54c89c51d6e42ca8e1c42513423adc2e0899e8f2725a43c9886e92f7) (ReplayFast.packedGroup 6 0x308204bcf4b085632cc04b8a7a8b7b2f441bc817f237d12c64d585cb004e177c25885bd17ba20e463245bd917a16f42158839181d16f640f8eb7107231842de8c668bbf172c45d8e510bbe35dc65545df9ca235dc60285df185d22ee2e588c71176138c6bb8c72919744bc3af48c78b9614c446384e30a95231e8ac8e5317ad12c66248bdb09de431c2588869162d22f67468bce9177394c5f9461589d625022e9c4f11265032e173906f006a032c2b7c3991a8115b62718bec8a67015c0db44b197b6360449a44af973e182462b445f8c123d8222ec2d722f506263458be881ff172c01385c9032a06245de8c2b0a5e03fc2a68cb5196e2d0c22cc68d03df182436240ff804e30ac297854d004e06542e48189177a03fc0f78c2b0a5e3ae4342869b09da07144a941ef9682431c27681c512a903fe01389ab0b92313c62880ff185506260c48027185614bc2a6418d8c121b2a0c4d0c9177e009c2e48cb7196a0654615852f0c121f143658ad116850426247844c81ff18242979194812f16f465b4027804e025c4d58a8301fe2a745468aad0ea22b1207fc097004e26ac72f8a8301fe41640848751218e2962084d0c714b503fe04b89ab1cbe2a0c8638a5c812f397c01389ab1c4203fc729818917e62cf465588bb117a28fc60e84e307c20b6426484cf08be152422c8653095e12c4084809708f614cc17d81ef04ea1b842ed86152399062675e81890bbe45646024189985e2c4c402868d0a620b640c685d30d8903fe4d58e2103460d8c5828b4318422fec46588c72316326c65a91a305b20f8434690cf0cb210ac22e8ef1037a15bc2b6803f01fe06248c986e4960b2c142748f2317a22fc42158d731d6e2fe42de8bf4960b431c5878b050ea22cca710cbd31c422f6c41c8c489c4338848e14e5f804e46ec72f51a39842462c64d90cb1969397e4d591c52346397a8e4c0b3036d468e17686b106f20dd40bf837d1d7a30745f991a307c2138c2b884ab0991397e6108bfb196a0f8472f51c59892314c8e1cc651d1a303a8dfc4ad219546ee4d591b68ae319f42b84e219aee13bc5e78bdb1d1a2f722b8c5711c4146de1fb8d76a3670fbc2cc51a39956450c653518f98ca450c630518b993612b46294ef1899a314a541ca83151a2b342718aac95072a0c6c3cd87153d2a0e54184e9154501be18e806e804f009c724c5b718551d7606484a6804f31547638027075e06bc1bb43f78eba39247788c3e804f3b1c62a83b3004e165c3b7867d0bfa3b1c1fb83ef18aa1ac40e28d19075e435412d806f80de45567c08374819b03343aecc350eba31f2895c091018e0e641bb4ec798aa172436c40cd9c923f9c61f40279d8e033462a86d90bfa0ebc013847503620dda013c5fd0aea16642df80a3049608e4013802d08720ac406840cd9d8e315436c85fd1ec6023c05480cd1f020ebc1ba5127a33e0cb2066c0cd094d42de2bb81ff0b31215e0008856a16704848a281b6a08b29fc2778abaa08315ac30385daa06b14c45574a9b95362b0c7468ad6a05f143426f4ff781220dda7f3c4f309de24ba7dfcf81006a3e960c883789f0f250427a8be49cbf397c64d4f8185e60bd401a4f5b9eb61a6a7b1cfbf08e93d6e3448b26935726ac438c4b710e20654786c52d1d83123c2a14e9387921132746c42b1009397e610842b08b13966215881e9b0313c42a74d2f9aee13bc5f14cad8c2237ec89c49ab9a5e43244d58c6f19ea172c65649ab8cfa1ac42fb85bd1b0246746538cab22860df46f589aa9a5f43dc6974db38c9e0df44ce851a9b1310ac75b4d818bee36f2552c695154934be63c8ec71a5d35ce304842b0f9217641be865306ee35960bf90ca9a5f31ec67ac6090c6132ce215837506fa1f22658c60b0c61324e8648c2098af3d8458b4c558cfa17f44434c0d86fa37aa5e9d0c918a52e5e8648c72939714044e547c98c12176432686c684fb0bfc13e80950f912b4e302863295a30df477e4ac78c162a5615d8632951f07cc6f24a878a623ee2542ca3b193e470459c4a7d80a602ba525c5310d91026604c85cd1cfd272e09084de938329544d0d1c1169d258e2778bea856b07cc51c40998b9a0ad44d082b50132258a428c1f3076102668648abb10a2026415a89c093572cf41c18bba931f2cf48e08a3e92cb1a542be867890a3026486482b5084a272c53e89ab10a2137407d89651496263c402c531100a1474327817f12d61b2253ec42512e2170c8934a4b8f3a2cf2510c53118f9272e86485c919092596176896501d20de24e0c6b10bf212148698ff723a20f5426e81211fcd26d62fc919c935719dc25d905092d70df41bb48518bf211a482246478cea0dd215ac0990cfe109425b88710a5205fc15a919d0bf617e4864885112fe2a7432389da90a3432404c84b7056a19fc8ce85f70bf621c4428896d138a07cc2b383b105b237bc4c44851a192026415a885112d619fc8ce85fb0bf2285c2128755141d25ae04c82b5219225c442843b185fe0ec42c5485587b61372428c67f233a17e42fb85fb149e30a404e8c29084a116a3ecc10103551ede1e4805b07fd0e8e07d879c856b172404c8871074612dc29487b710a2215415a89ab096e14a424f817f12d6291c0f984b70fb125ae0d380fb09b6216e270854e856b026443883a3096e14a43db88511356)))) (q (q (ReplayFast.packedGroup 6 0x35da34fc73b012d032e0c68a35019609f42b3809705ae19dc42840cb812e0b9c4024097812e31e404b8a2b1192032c34f89111aed18962bd8624901b203426f48c9831a025c63e48a38d4209f234fc18d236e09f2065c09701962ac2258c9650069032e258812d06160d3434f84b1025a0c2c342830f1f4a1a6c27084db0972032a438c19506f512c604b8ab109621a7c04b8871128230d2438cd770d3d1b261f684dc8d3f025c0c68acd012e063413e812d061e0c2c464906f0d3d025e451899d012e21c429886c9153313bc50146c98d0a07cc364837d06f60bec548c17f151b195c28d491189c207cc18090d101f62442508d0c713b9025e4ce8097031a41124cecd771145214e36a885290e326744388d2f11452676451868510721a6c2728c3292d7139450c496983e60c0417d80fb0caa249e0f784dc91472fc4451491187b6137a451c27d031a21c463940978ea209f47298096819707f4105833b01951d4609687508d3f0d4c10581fd218a143426d44f383fa082c01a409784fa13cc04b8def114624e434f8b1e914713cc451911089e720e413e84f310d225ac6bb44f39aee13cc493891107061a145258a1084fb09f41d8c18d004e321213ec18d04fa291c1d88acd03e6457c65a4805831a2aea13ec18d146a39240c68a99076225a416b82ed13422a4475e817f095a159c32c8805133a1a342ea827d14d125a60c68c8f031a2a641d88e4906f205fc75e897115891cee33b8a8c87630b9c340818d07621cec45d837902fe25a465b89b5234525a60c68cb5148e25463048a448e7706341d88cb515322efc3f48b43153607b486883e517f50ec654c82e712d2063454c873b11760b9c58282e7012e254407d83b0960b0d34185473b95321cec173818d18e625a64b48ebc959705fc75e4a9b86761c1239dc18d032a1cec1be83a117612a660c68c3e9343268456c4a91931e2b1252fd1c116251c9639286f8948b457c3198271135528c6105830e922312c448849278962249a508cb17218e13cc2588934941707cc86884c7060127d64b88a18928313b44a0496b89e624ca289c5f9110d0ec67a18c72831b06340138c750762063463c445993ea456a1d8ce490ace06344b58def08b2282c6348a2b164e2ac460981f30d1a0b642158659153212ac1d88c3488b30634724896b1bde282c3588ad118d2159c5938ab118f61a3416c860908b21964289915a94172a6c4b5c18d141625ac5158ab1182607cc86883e317c925ae0c68a0b12d637ac1be86b115a22e9c63d906d145525ae3588ad1174e29144b586091ec22c9a505c2e71416063472482e7142231a44b48c35237e304a508c6b115a206345d38a31142229164f0845f148928c6173911f0d260cfc1bc830903222fd2508c18d174e35043588ad106fa41b463d496b968247045654793a3822c620c6c0270f263204013818d1bde1e4c724896b1dde31ac3588e8d0d8a182460a8ad119051e4e0c687931c9237bc5088a3123822cb2508cdef0d62297c5a38e8d15222b4450891c116152a4651991c1165d297e6f78a2923822c923c9c18d0d622c14724903514be2b4455b8a910f2617045604a919d1a2a4252fcdef14be1b1455b860915712c3e29786c8960b063454dc2e706a22a5e6d381af06151f16708814b05ea0de20c3c1870cd22c3a0c6ce49004e06343e28c6b182a3a3464047c5831a39245e78bd10f8a2a5c74685cd19192a5e2988a11182e1e4c4b88a9b0b822a5a3e2cbcf1c922c145ed87c5164a1df63be8dea960b2ee45db8b050f2617045da4bf988562a625fbc11717eb467c5f9c23906652f6e2e68afc97a3447c0ea4bcf9c922f3c5ed8bd097e314c41ba837906fa05fc3648bdd8c9e146a5edd0c3168e28c25e8ce49179e28a454a860918dd2f3e5d28bad168f14c430486cb1b661b12273c4e7020a38a24cec5310d963af41be899c9667041418049f5a17a175454a41ef87b6162a0c6c6b115a239240c689f514662f4451886090f8a1b2c60689dc831b06340bf8e490d622b440f790c315fa1f14638851b165e193c7b98dea95fb14c463841ef8d622b445d78b05174a146c5d6864f03dd06360138e490d622b440c68eef1752335c4b58afd0d920e0c5a34afd9dde25ac36483830d8a18245a4496b8d1a2ca20c6ccd712d6392429f81d516661ac45688027031a2f6c0f98bcf15fa1f145964bdb9c922f44364868d13b92f462988a28979f2ccc3588ad1031a047488f81f306f20bcc10c8afd1fe21f1459288050baa1b2a57ec5310ec22c920c6cb05175e063488e8afc831b2c140c64b3399ae25ac88f8a5f206a1b2252fc68d14bd09f60f9827c961f048428084da960f159c32c4b058a622e92568c5f91b792a360ca8f0d1af52a261a586aa823b047405481b694f7146c32b82fa94bb35b41f68f8094b707cc52cc2fb0caa1622505c12d1bc526ae2b385da92ab17343014953960e282c8e08a88918f0f948b448bd820a1e7242fc76b07fd174e0f9885e81ff174c5ec4027804e03fa30ac61517c9009e01388bb85ce20e60ca83788ea31c4c18545df895a0c3c2cc80fb1d7516f619d830a89630d4c6ef4097869e377a013c5cb004e0b9c89b85cb1d8e26ac2588c350962172c2de8097196a307c5fb8f230ea116f65f88f4b1935025e25885cb004e0b9c2de80971e96) (ReplayFast.packedGroup 6 0x13844ce800084fb09f461d465989c2009c32c873b14691e4e61f894b09d62fba39dc4e1004e196464890c3176119663678e0a8003009c24f90c90001174e27484f51265119e50c84ed11f1075e79b8c3a8003075c00088a108ce27fc52b845f13d1119e45088a3238225445a8409788c61aea000c06f08ce196427080010ba619dc26c912b012d174e01386b10ba61c7232cc46700de009c0e3873b1431119e01386b10e3a075c03784e108ce19644e0885d09be0f6c8b389628cb3138401386b10e3a27042b384e110ba35c426f4467804e075c03784670cb2071c13e465992e22ae48618a7488cf24444b8846684fb09f44a341d780de19641738027038e21741858355187e252c0eb827c8e7723e42758a0284fb13ac5f541d789d62e4c5f6845f160101be01381c90d4201ba000c0010fc101be39d827d0cfe009c4aa806f0da6144c0eb867705e60bb426d84d9024204ac1ed85cd04320d8480088d10f263f7484987f3107229540f98ad8907310ac5628851147d1fce0ca852c83af09f44aa873b0fe6323c55d8567118e21740eb480d897201741ff47f38b9a01ba3e2c2770c4501be4b28c8f04fa1f14176806f1072259439d8955131e231c406873b12ca01bc3e282ed1072263c463889483df19a426c41d783de137a037c27d12ca1f144aa806f05da41bc0d1836319ae06bc0d884db09be3dac79584b907ea00fc1ba87f307223efc16a904903ae227c82e406f85da41bc4e884db09be19cc25c83f500de1fcc7df824f03d52746176885c931f2b6c5628cb3153921760d783788f8b09f439d895512ca1f1433b82d709b63edc55d47c584fa1cec4aa89650f8a228441c8abb131e0de40bf81af09b612ac8658c1a8f8b009c42e81c706c21f1242ec67709b235b41f6885d22563e023e2c027038e1f147cc8379035e137c7b583f521aa3a9c0a9894a92cb255413e80270d621c743018965138319dc23684d8934314b42a2499d804e25ae367887892cb009c13e86b10e3a255430185d38ba60de24b1cad714ee430c4ec49558e76009c13e84fd1576231c47dd15f191d2396301824091bf0aac12d48c783e628d2451cadb12a2276a3f9c8e511be25443f948a1934229522e9c1af0ba520161ec8f808f27285c0f98a9c8ea3127485f473b84fa196617387508ba711b426f427d8d4209f217fc4f3061109f613e82ff0ba6196234fc3e70e75174e01386630da6144c17682e70f261a7c40289c10ace174c25688a1049227a22e9ca3f0ba63072450d16907ce297a32cc27d05fe1962402ca9d15b2276c5fc8ac48d3f289c34f8aac8cb3009c0e482ed05ce0b5c40288a10cb2159c6474659931e0ec43278658914319dc01385571af5201653c8ad915b6117c534479385ce0bd433b8027032a35ec296853b089a007c54991c885ff0bfc3c94467955629cc86189d285ff0bfc17682e71222201445084671509228601386b10e3a0b5c33b81950a5a11ac8b8480585ce2ada233c4ad11f50bfe01381c9004e0bb417388a105fe119c463880512c5119e4aa8a2903e6393c0f9876116050bfe33186cf0a261ac438e82e705ea19ac16b8677032a35ec296842508ce11ac0db80fb038e154c7bd86ab04aa0bfc2b388751146176217fc94107ca25940f982fe92cb2a2c8618a7092c745a41f28a02918f231c53f495590ea2a02450c2e71432159c4508a9e92a7295c0f98ada9283445c80648fb89920f944a948a38c12283213ec27d0f26228a464c1c9004d228e61f883918e6275c60d4793804e1ac44aa871c84fb09f464780270f261b4c35885f922ae2aec4b88a348f2732443048a451469193e3468b3084fb09f43278c3b118e2faa327c6b115a209f43c9864f118e2fb23c9c64f10ea18245228a028c9f1ac45688c3d0c12291450c427d804e072413e44af8b8a310a13ec6b115a209f46f5837d10721e4c514906d18e109f6358883915a21e4c13e8a3b167232a422cc38320d909f63588ad110721e4c257827d08b247047b08609147911664ef8b3b03e6182422c427d8d622b4432789df167609f42e28b368c9f1ac456887931146193c63883831ba5228e3588ad1099603ec6f1845f15851e4e5dc8bb712a227da257c6b115a212bc6f5837d1072311c50d906d173d12be41c8c47095e311239dc3e517ad1a7e8e08b228b7b37945e443b1895a30fa13ec6071489032e24c80d0812f19dc52e4027812e009c63a80cb012e009c6bb84ef17cd063609685bc81970ec404bc09705ae0b9c0c680cb159225ec52140cb831a025c33b827d01961a7c27084db09b204841ed873b10a223ec27a8a048e77025c0c682e715611a7e065818d012e0bb47ad427d8e76228c13e818d012e0bb434f8793143a278451b8689095a27423c9ca0b0f251cee13e8567031a025c17682e705ae298c55186890d3e38c455e418d812e19dc0c6873b1282232427084db0242258c4af84f11809232604b873b1192259417682d713c60bea4b2c8c90e76063452a8941012e19dc4b448c98e76025c173818d11922b624a0c73b012e0bb4173827d11461394488caa9163e470451148c985da299a428c1f321a1201616b897a8e771cec0658567012e0bb416b8677100a214454c8a10900b032c04b82e7031a41146bb473b8e76032c04b82ed12e225ac508473b8196025c173818d1b0e)) (q (ReplayFast.packedGroup 6 0x2c165828aaca06b1e7c04d4b0587ce2a72162d1ed0589250e32a82fa905345fc3b94149a06a2c1426390c7020a052433e89431052161a0a4c67b129501f603e81491b05433e23284850945431e33d868115761a042768902960b40d433d867f160a30fa85fc23f076d42f60ec90598526020a822c5470949350e2378d42a08706fc533503fa19231f281ad00d0cf61a048649034a07b40f470a8df308420964679503d883a108c6fa825919ed40d60e38abb0cf619fc61f81071379403633d867f07ed3fe6340867b0cfe2a0c33e89d703e632127f8c67d0cfe1dd27f7c9af020a25fa7f5c5790bcd3fa61a688529fcf0d6c6a74337878a0cda7eec2632179282e1998a0b233d3efe09d852c916b007445a4fb781ae47aa735c3f309b12e7e24b8b9e985b110c6164abd80c62af216ec2dd05f92af603280691cd50096019802b004a00748aa4699809602ca2b4c05b09b10f7e358869906f107e62bc8abc800b09dc00980050e6a343c374878f03f215a41ef85869f4b0cec68446198c3234ea5adc29f04412bee5ad838715f533162408cc49f43121c20c4f8d8a622f743624f8791aa1fdc0f988109ef700b41ff409f806e027a7b9c0e103153dc6288819a9eb7165c73d4f37806e01e2792c68916013c8e2428e929de7006c7794f198062006c2f985f107fd3c1e04580891ded10560ed8271082905ee14c817a9de700c41ff4ef185220b12777c5f50e3920164028374878b03bc8cf400d801a004c1e24d2f87920422239c5f11a5d05ee239817a9d8f17ec1434ebb8a763ae624285269d1b049c1884e7b80ba086272fc9d9006a044c1854e5b8206133a729c12d22450f5e33985290a5a0f5c0844e518d5e36f2566c48f08951de63408acc8a7314e40c591870ef1393e35685f31ba9305e60b8dd29c9b182c3e68e68982f0df460b4e49859a1e22722c4490a4d1f361be87cc9c6b0ce48914e3186723422710c6af22ad385e02e8a709c2317ec8ce4de3812246ba372c3bd00921b926d9c1c114cd361e23f8ef89b0711e41e0840c9b0300e471a4d7b875e1aea6b9c1c1028535c624284650162007c2254d2f8ae6179a694d025062a41ea65bc5e3089932d607d8da2996715e43d34c9b868e0cb2637d07f0b4641e262bc4250bc930ae0f68de4984319d43338332983f3a1c2d18ea2983b0b841bf8318982f0acc1db4c158bfe01d42cc4c138c8e1e9e2fa85e686cb07641b287a6957b17bc55e4bfb815a34a25fcc6011cf52fc62fe8d828f1f03543c7481b8be6206a0adc0e702b50d2e34986cf06962ed2395c0d30e5520ce14c883297b7168c89e91a10441000e03b800301052f4633f8bcf8a1637f25dbc04d21a92ed628186aa87fb016c1fe4ba785d60c2a5cfc2a901a12e0e7b58ea702a63e623add05d20023cac3ad9024968f023c049847496830244049852c828b05141994b2d8122031c66c8ff6963f15dc0ff822705de07aa198c6750cce0cc2582c93309ea2f62486c381121903e67c080f8931f0fe44c74b03896e12ec8994ae38ede04840ea40f9a18a03e401a4add80b604da088c193022206da56cc03503220dda133c11104cd2b5e8a08c8e959b0b947114ac9973a13a45c9465d9c2e1972562c3f10972137255ec6190bcd20d681e88351fd12aa6824905d04e63caa54dd077210e1b0c84448c3918640fc78982771fd529c60498a7095332a648218f2504ea3fe254cca9904e209dc78c4a999e0e09cc7f7436d87020db2549c65d1c2e01ca545c5b70a552a1608f81d49073064c41c4a818a8614aa53bc2a90bcd29d6173830a94e703bc0a54a71879200d2533c0db027d0b46168828c94c747c40394a5f87aa112a52ec4dd09be19a433b84bb218a13fc0f18a45a33e0cca521ca2118e5201633b8675100918b6157862c947f0e041d04a3b897e064c51d81090a5928ee2938529089a064c0f340f992aa04640c88b8301f123464688f7093831a544e98678918f231c4e04a3787022b72515c3c713b1288e7f38f869423419c804827120a528365d1838116e1282e19989fb81e619e24fbca6f04c62b624f1c1170069278650284e51401276617482eb0069263e1f8898e93a70bbc4e9477780ae1dda4ebca0f148e138c51349d385e200d24e8c4890941263e096898e93832d7c1c38afe933b3bcc61a498f90260c3c174803492cb04b418849639c9a2a7a4aad0c5006a046426d49519d4e188c7954911823e0c4247cc38115c523467d081531d6503fe72280fe91931a5c33c48c787060e0457648a38d26227a450c0eb01da19e2327c6850c9d227e178832e912b0e047344839897e14a232cc5730bea179c32c8839032a0ddc428c2af19b120e641c873b8bea02b4104828a8cb315cc2fa85e70bd6024c33e86590e7620e433e86590ae617d42f585e7092226d425348398ae617d42f585e70922396c22547e1871a034239dc19513f60ddc7c68aea8cb317d435690dc831b30cc276893e80032324013849f219201bc2708001031a2674647418da19201bc2708001031a267451a418d831a00043f0885100dd063632c800105da063232cc06f004e196439d8c8f038e20e232cd0c900de000432c8a3510a313844ce4659800201bc39d8658907330ec27689468cb319643f0c9711145196643486590fc213b44a889488fc3254461e473b80de) (q (ReplayFast.packedGroup 6 0x148c76e808d0172031477182af1dae06fc0ef40c580263b2c0068ee10a463b7428880231d9e087476d85a3086e175476840b9819e003477080e31d92036405d91db1da608d415481431dc63b4438c922d0171008e0068ee100463b441568ee3011608ec1528ed323b6038c764806505563b5c0df870d018a458405cc0131d96087476d85110a461cdc76e4023801a3b84007c023005209aa006d1bf001a3b4c10e8edb01723b8c2d180e501c63b24007829906260c541c98ed681cb038c76480d9054e3b4476b831502ce35ca007c0b91dc6003476980131d96064400782a723ad003e0068ed3043a3b6c05c8ee30b46038c76481c100263b2c11d802305320c546f18ed71daa3b741d3835d039a054400740b9801a3b4c1548d98801b00348ec400b8b46002a006d1db001a022c768400d81c63b2411d81c11daa004c76580f501b238b405c815120d60c4c18a86a91dae0ea438983608017002c0068410802700a40098ed301ca008c0b1401380263b8c01180290552058e068801309163b8a072d1db00263b8c0b58ecf01c63b240dc821d1db608ec06c80cf055e3b5c768831506ce058c129818f08fe14442a28ee0802705ac76780e31d9206e410e8edb0476168c240801301ca3b4c8ed831d062a08dc76b40e58026087476d816b1d9e168c0718ec904463b42009c21d1db605ac76785a301c63b2406c802300520a6c00991db0532034476983150912121476b8ed51dc23b741d3882f01c9004e10e8edb090205ac76785a301c63b240dc808900ca08ec378870d22ba1d9c00b801308210c7610e8edb0902038c76481b9047602240b58ecf0b4610ba14dc21d1db605ac76785a306260a6610e8edb01c63b2406c80230052034424484851dc234fc76e425381c63b2404481b901b208ec05c4237854e3b4c76891db237908d60718ec9004600a46698ed7234a0c54767421d890e2d5a0b3d16f0f41058e39388d703ba03c618a821c81c700c40b38ee301c6473c76a8163063a059c77182ad1d9e03c4768836906260532078c31d02ce3b8c1568ecf00ce03bc76582af1dae3b441b381dd05523b4c8ed88d9019e022411d80d900621cd446b89c7230e4734136818f08f2174411a40e3863a059c77182ad1d9e3b440ee82a91da6476c1578ed7019e03bc76580f301e208ec6868d0b0b3616d476d91d501c6020a0b3c31d02ce3b4c1528ed11d9e08dc39a82530b36411a129c2370e6a0c740b38ed3054a3b3c76881dd1efe0c740678252846f03bc765831d02ce3b4c1538ed71da20d9c1528ecf03ba2364067823b01b200c44e3918704da063c2e885d5046b14448e88edc82cf08d476d81671d9e0c740678031045608da11ac1671d9e3bac71e806301de3b2c18e82ab1dae3b441b391db01b2120414d81a3046a0e7467e8ed4846b476c20a823482cf00c414c91db11b2019c0778ecb011208ec8e6831d019e00c42098edb0b46103c217831302cd236618e80cf01de3b2c07980f1047600c40118029017606f40dd8ee11dae2bac77582ab1dc638f476788d91db6331420f91cb1db2274423089a091b3343468585a8863b0c7476b88d91da947560dd823b01b200c40ee8367237a411c0c784790e6a144476e89c723a2174413651cf9a6a3b6a18ec31d1b33008c0148d98863b008c0148ee301a212248ea429989021c1c76d423b851e473c771802f053208ec2d7823084770a6411d8ed3052a0c728e7d1cf05333b3c14c8ed0a3cf0aa46cc51e182ca2e2a5adc3150f962d6a8efd15d0f4118fe31f84a6a3b7035c8ec431d863a3b5a8ecceeb1c79475e3618ed6a3ab1b0c77051d3890211f476d87031db9473e14b91ce847708ec76a51cf847e3b4a4fdced30e8b095476a4223851e0a941538ecf1dae077418a822322de1d123b2c0f113f50e4e1c98ed4846b3b5411a8ecc801f1d8c3b2910322ba04fc0078082a39710842a88edea38f05948cf431d863a3b528e2c7031db546f604591bc881f168c24091c711ae103c00980169e47118479151c384e21cc28dfcecf02d7090c76a4167829a3b540b3816b1c7a108476f4f7f802e3b6a775c2591da916ae2d183bb090210422d3c5ab0b4d2bee184912300b204ca57cc2e122810b7e2fd82cf05bd2b9e5738af9070e2d62573c38307022b9a574cafb07060e045744ee79dce09d41388eea9dcf3b9c1398f7ea2a72e8c4cb810714f11f9e3f38cbc9fe3034c8a949a980a604e24bcc05b0271243e02b8ff091e723cc4d4810512f12436486890ea3770f8c70445418a822a040684a37870628da8dbc01d006610027f1c56b1fc546be096876ea347047c3b751a18bfa0fcc5a3479f8f3e41bc013867503f307e43d6519d811e0602540c0c901260244540519584c626aa8c5c08f0d6e0a2a7a9c27504e63d4a8b8c5f50fb9097e6d3825ea2d307b41424b89971217a27b2c1531ec945660488cd6a26f024c04886690a59392e13188348f5b032406380930f5938fe71f85151c95369e0488da681cb0d7407288aa924f12ac32989269b7b17ec6de407587e601d45f8512f806212f4895c1990a59065e2b9803105ea1e9c56f83790922065c225511f81262b7a738c5ff07f239c288ec0b105150b7e102828681fb0b7c07e82fca22f19f432f865b0cf6173c11f85baa18f0abc2f34d91892220fa399cd910e65) (ReplayFast.packedGroup 6 0x12f401a4ee78c1242ba771c18509221e9a770cb91147e2f32605c5f50b02179a4becf651d3d1f2e0a9897c81e306fc18a87cb01e12f565ea8c0b07ca308a662c0d31989281604c8d6889cb13a42728a049dbf295c76ece6914a53b6e2bf84490bd9242638185ba91eb0a6c47a810712113b667a9800a9daf0e547c083789dab1b5c1db4ed380aa02ba768d1050f0d3b3e04580871e2931f619d9122944719dc25c84bb09e6358a278ca2312962fbc2788c7c9d9b02b43008f629d9708240ef4ec9906616ea72ace6b0ce62fc2721c0d51c5938f604a91689c3b1e3c8da91e29b8b122c2534db380323dea6ccc49108952d6e0c1910c94d7395c0ab8f48921700a409849058062007c09c48ff80ba165c3ba48f78112145423d86e283f707ec103803485330a6449a8107120923ae47b88eb11fd23de080810314d522ce4598fef0206040455648b3927a23dc083890a86ff0dfc459498b837e2d6a401c2db1005247e1f28e4291d7247c4c5810511d5247e0838101123d35ce11f828488e7076400280f0855b08c4156847299d319fc6744d3f822a049401a4af5920e2bd2078c29f01e1343621f912e926f00bc49b40018b0a0002037c58500dd342e23c91728b57197c2d54a2b8da228aa313c6d50c4d1bc635686f08f3f07243cf4cfd8d5a3bba669c0d31e6d33260b081d4993f05546d942d18bf60b4261ac1b50c2530760d786168c3317bc30c4bdb810e3c1a5c1c2f303d52a5e2fd828a94770a845ed4937803628ea3c9c2e7152d1e0600d87808ba7174c3c9409f84e6027a43bc057079211a41ff40c5890a03121d6c3ad0d7519b633488768b57199c33a866d0b5518363688936856f0adc306863296e70acc31a4b578bf6355257aca09004d2a262808a888f7f19f43df422f845e07aa555c4fd09b51e668cf834b029d16763cc859d09b52a9e27f8d5e954308b47d94a2b8d223712504c601110d280633e8fc88e63307439890c093f719fc6c249c78bfe0b3484a49ada09a3cbc139906093432684664861119952686304860b198d26562fe843f07de11d24bec08700c6034c8a4463f891618fa002c1d900ce09dc02080870e6a001468786e90dba101c07e81f6867b0cf472f81232245206e2218fbf097e04cc02d80531035185636b91568ba7174c49784ed17b103fe07f8615186920ee41d8ee71dd125d612d833f855608c20eec33f1a1105ee0ee817a926f0d44486c3090cd61aaa483c5f3110d02e62f880b891e7241c27288f3121a28d248ec45313d124362e28cb11411241e50088f389c6286246dc53713e101c60388a2a80f711f403d48d980b63e3c200483b812a3b9c7be82771f1520de04a8273106920ce1e98412905f007401781328c4b04a408b86248f43016c578477991e61de40818107120d1de649b8101154d1d161a783088e6f23e45ce472781ba3602391c47b1f451c4e13190408e1b065c32c90508de317d46ea463786aa376a258c2e50ef212c2313c5fb1f5518766b5821303bd185e074819a8c27014c05845b5867e448a2d5c3d3082d15163698368886f23e457a44358bd60a2c24888da885f17cc8c8441582e62eda207c35312210e9e2fa828a87273e2464f43698d5a372a1b2c61d16e50d764ec830e863b0fd426e430d85ca0cf4091830c857308147d242a98c020a32152c2e51c620ce415c83b685370a6c081810512f90a6e4d6810115550a6614c89a502022a8214cc103020a25d2136c48508ca113a129c093091e0342126c6b7076d08ee5c1823b1e8e0564732423b82ae055472a423790a6173a11ac5790ae6173a111c6d1217e265210ec5fb0c02128a108c6b122c60e5a0efc5ff0b31067e070883a831f0f6c2128bfa830b17d42f5416b888633e20b3c211025e0c3a0b1c5f30c02009a0a3c6b7015e11d20a1c0a907ea11d207ac6b11aa9039633a8667065d038e4868383070e2472061c0db062a0d9203dc3bd1eed008e051862b092217aa009c0cd1ed500362a986128017004c0058edb01c6030c76e8ee300163b6c24380e51da217540b58ecf03ba01ec4fd8293001a411c39a873d138e48b4391826d0c2e0d8c31784a308aa10d428881850045039603d89fb02d63b3c14991db01ca46f476840e580163b6c071c59b1f41030e00591c480f7474c071400b80f6030c005407b82d63b3c0728eeb1c7a27ec149800b23b601ec2108edf001a471c76481c11dc212240cf40e58b46038a005c00b01c7004c771400b93f605ac767829323b6120400540d98c7218da062c461094502e62b9859880271d147698ed500fe3b7c8ed863b0916004c76886ed178e031476782ad017101fe31d848b0499004e7758e3d0916003427080d9002601fa06cc42308423b6476d85ad21b10316006918d208e0da42cd8313028e3b2418a8ed7055e0ea431385d1106502e62d782390c4e3b4476685d11c39008e8998eca802705448cf906a801b087476d80131d96003423f84791dc23b74007c52321ad00360068ee1001e008c767821d1db602e406c80c51dc6168c76890470e7a1d9c89e85ab1dba434c76c40d9819e008c767800d1dc2087476d80e31d92036405d91db1da608d415481431dc63b4438f85a323bd03160118ecf01c63b2411d80d9055e3b5c76881bf062a20da05cc0231d9e003477080131d96038c764823b01b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23d65b38132853723d414d893a92df028c84c49018a1e37f2476c90111da25ba516c6811b09183e516860f16ed204e8e68f628c3b3c3c8624217841a085a0b3c8130c3a077c33a81669f67105c1e884d8863b19dc18e4f6585ce3eca490c6b11ec9027e069809e842f24848d782169ef71ab47bd49378da23f9a21ac031126d088e21a85e681870d14111406780ce030a395c0370e552bee1728afaa2ab023c6ab48059fee201229cc1bd0a7120de15988368e4f05643934d818bea44725acd1e919151b9604686e493af05646c044e589ca275a30ec3710c3927867fb9154857f0afc75344e593c213942778a1c8d130d345ac8688a3bf016c6674ba78a6a2e9c0a5498f859a48248ef4921a35e263a276cb6b09da2482906c2550551482e029804d1ae6096a8efc2cd238a0d341028965025e477c0588d72a413081420d52038cee0c0c90151df840a435412d4a23a3b6113409d91de80d701ac04143fd8cf21dac26a83fc8d93288c36491f8946302a402f47a18d021e845188af09ddf031c77752078416016c18852058cee480e364831c982f12c42798310863b0ba4258831d13b118ce3048c170c6547de1a989d923ed48061a68677097612e417f51f79cbe00bc17f4217825a382426e821723ed44560a585350976136a7d9c3531f6629d2495c20b2229245648a8383125547fe7c881571d3d47f60c88034813302642954c6d98da14c463b4b8594922e144318cb88bef17dc33e8d74a3f347ec10581fd23f147ee1848311025227628fcc9e313b20c2a417c2e9105d35966b28378a3ef080c86251f587e200d2207c20d081d2f061f882e909612d661068e8c93f327e45e0886316b138862fe8e20a3e704d400551f184c6132432985daa3d712ec8f551ef841a3e928f6c2ed195947ae10781ff00693dfe1c7832c984b17fc7bf40bf817e01ca611c49b01a12d9e88c88a09427308c5098c250c2215ac65685db04c62d9a8f4d1e91871451e3589146a3d313b44a251e79e1e215a8efc6bf091e476e25b8fbe863f0c7c19951d9a18a19e205fc0bf0cb9475e02684dca3ab0e44068431f85ca0c7c8cf80e7061512c609784b0a3a7474c26d84d907da34fa8e9c4b9218a34fc1fa84de8ad315a426d49d393a60cba0f2c4b703c9285624388328963046c01a41458d2a08b41a381450d020c34258414585e205120f2c67f0d5e28540f244c587160d04262430d84160c328e8c2e722220d34105837914ea473e074813297cb11240c24b659e4a2d945ca915116112f8e5f1853117c947368d78a22a39704b48d78a2309b547161a6825ca37f3c945f74b53a1922fba577c61f0c42034251bca3715de28dc1c38b529213242469d51bd9de6215a7b2cb570cfe3d92344c1270d113c96792869ca377431426d51b5858e03428d8cdad09b612ec7c14d638a6e17b2406c12d1ac6137c40684daa34b04b453a4eeb825a31f2764c6730cee3b2242fc85f10ad23b648088ec905f20bc187485790ae3baa783c8571e0d3ba642b8ee8897f215c25f4a2390ae288a0fdc85703f534fe42b8d3e9daf215c76b433d90ae0cf246dc85711b50d7642b835c8c3b215c30e425390ae094a312c8570c4912c642b84b086cb215c1b2519190ae46c270bc8571c2d45ce42b91e68eff215c3bf49c190ae27026b5c8571ad5150642b8540a2ab215c8aa480590ae20126f1c8571bc5397e42b8e5e973f215c5cf4ad990ae2b6207cc85701f129c642b8a7094bb215c52e47e190ae1f824aac85712a9276642b89d8931f215c4c740cb90ae032a3a8c8570ea1274e42b89d289e7215c2794f8190ae3e026abc8571aad351642b8d4495d7215c575426b90ae09aa068c85701a100d642b8034a18b215c8624901820e040c480516f8a6e1e9a8b4ca09120e00028b1cc07172a41b4507497192e2280a8b0c68106d1456e13185daa29318046ea51478d02102a89fc681219944be30080ad05154436215915aa1b319ec2e74d7d90ae35f422185ef15d617a2323c647030943061a98704a12b17cc221816b0bd215e4195506b9afa19cc0b54fef892e150a7e4cbe10d3e2ff2722c857097e391401a453790ae14da7d9c11305ff215c17f4fab90ae07f4279857f1dd13e8e2fa86ba9a2306bc0e640c181a634448f580c1228d3e2e1f684d893c7215c09489e28ecb1d948cf4b0f86fa2c3a662c2a119890fa61dd83e89f130eac1964f7f84260a327bec5fd0c293dee2f986149e8f3d1c1854f778daa3552704c12d1c11358e0968f471ac53d961b480269ec704b426e4f538c2226aa7a4c511089538266b1867709b937662ff8d549b1704b426f42a9815a0aa2694c0bb00f12c2e6948f9893bb04b44c1c4dd0cee0c2a42ac6910d5514ce02d8532902b0de41bb867505da1da43d3468986b237646c58f491ea6448c17584e10a021a2440a84f28d130d6412e8dd90cee1b240e28f490a021a244c18c29149e271442a8e089307376433b86c906b209740e28f490a0226f451a8bef2376306a344c35904ba376433b86c9038a448c7b1868916522c0458589dd2376260a7b1d13f1e913d4e093834f2246097a7a4c1271bb23d1e33b84da9e6f08e47fa4f15819e0e6a544c69315113c1e04880d09e0709c47814ac995922ec2290c521091e297a777cda7072d3bae86284dc9dd31abc33c84bf897e) (ReplayFast.packedGroup 6 0x39c344898e858b276416243578da22152073c34d01ce2bec12880e6862f024c22091f684571dfc2f640e781ce1a0411582ad8daa0da2115c357055a0d34073822b062e38c44178a971c4202e42e7433f841a173a18bc2ad2212039c106820b040a08ac2d780b70952128c24585cf06ae0d3436b83b7041a039c156820b03fa16ac18b822b06722f7c152833f125e1c4c7438ea31d56168c5f447138c7e1c4c0ab8f951dda33147ce47139e56423466290988c7f40940ab8f848b5f3dec0e745ab87f610041e4839b8be615fc2f543398e06441c2d585ec862f18fc1a6855d04563e8418b871284570d5c156834d01ce1ab42bc83390e8a1c1412d822b0b5e3fac1cd824c8e8b081415680e70af21ab419c85bf0b8a174c285834d0c7e3dec1fd84a3090e1c4c7928bfd13362f84507884917ad18fe15681ce86af0d3415680e705a6092c7188a9706120c4405c866b0cea333c00f83570b9e4424306435784be08fc5bb42ad869a0d5c718874505d20ab436a8c16855b24ac1ab8e3104be1d144ec82e9069a1c14073863f04b638846e282ad0b9d37161158dc501a23c541264e218da217144ba463f81ce24ac1ab87451c62097c4ec81cb0c7d37fe38185ad0bd937261fd8a7119f10d5e07383570daa45826e2caef045634ec22280d09ac7128c24591910192358a6b5d1070bd918fe254863f02e90d5e0e58357041a173c49580e7095232062f987dd23ee31e6577817486af0d341ab4c3b8046179a617c2a121ce008c2bf81e68543179c2f480930a6d039e15080e7069a2bea60bc2d30b8625d21a7c05b08010a86150804f01cf0d3c15080e70b9a174c37386810c82437a1a7c2a101ce173428542a1869e0a84128816d06210a861a780e70daa0b4c2e182a11c620c2417489748543039c4958205015e08e42e681cb0a0a0fdc169834f02a20e74317863b054124e683e8f9b062a409a498d10707b109f663283e1185d075e0eb8c8e81cf0e7417b80e704f915b6498893921f2256219cc3390ad930062678c6484fb432413e4bf18bfa0fbc6d846df8d02369c1738ee881cf4324073400381ae0a4c160874d0dbe235c00142418482032c30140e7873a039a5efcba705ca25ba132c69504c92eb624384a696ef45cc38385ba863f0b9434a832f05ca1a5418f4b17944e21d4527483387a6079c41948a1924a23f4431891a8adb1a0445043578b8a3e8436881cb12560d5c25484a70d56032424286690cca199c8fb856d07b125d64ba83b686af0d5c125817106210d5e36883b702e20d5c2da82be95fb013c86a812f06212bee877831095e7135c515c3ed23990c7690084d909b60fb408d831d05fd26e60ec800520b1251e2368d54903320645f646918d12073a303cafd18f512c633a83d8858b12c418540e7858a073c36b80e709c2174c705860d06a22e9c3558691014609443038c011f3a3aac0ab892e8c0f1dc43038eaa8ee318243088c8881cf039c5f7834d01ce142c3b88636914338d457d869511411dc62df8947187d1c4e3b8908481cf17140738a2b10320d442e589b923a22f9c5b091951405039e51585c50b96039c8e8871310ea2ca45bb8c7f070e450a389d1d116d60d442e289b918721c4c50c4a1f96de098c50f4a2b97da30f42e588751905251e43a8c84858b072c162463384c6289a162c34f058a324428283f71b8a182484c42c5869e1b444a38dc90d060b143198c7a8c0f108c210908921b64242162c34f128e18346e4866b061628ac05186830cca0b1430388192132048c1a78205049602bc4d688f28c0f18340f686d115e6138c61c86071bca1b1461b84a91c422672579caf3095215b62368dd4858b0d3c3068dc90cd60c2c0b6812314560b145ef8c010ada4262162c34f02a20b14102824b047202bc15042c589c630f2150d0991d4e41748128f2b0542035c1628cf084fb09f455b496f86120c2c02c90ec8c6f26844b7427d975a09f431b868903962b8661d8e7d18f118de6478ae10c6d2bce84282511f421dc6753841f211918de1a78dc90cd60c2c091860d02a218dc125823904a202bc82e90251d4e3cac3b8904895c3140c4a3c6d1069e05c41ab85b50622092c1db82bf9e2a129a13ecbad057e323c27083510da21aac13e8665128d0afe5d682bf191d0a9634982e51c621b441a882a504720c7a15fc2bf0a9e31e254bd1df062126e616691c5040a482c667498187ca0dc626486530b0d0afe368835106e218346ff86ab0cd61a4418580a32132251c15f8e94928f0d4436886ab0cd60c2c334860d2242136408d91570b2e097c4c781fd182e0fb430142bf80b204cc0188417211a172c1288401057d0dc627e8c3b0b9626e45f5894706e23202073c3511c6238d4172869315f6039c5f9437187ca396a1b6c19300690d760588a96824b2bcc4c08ae1162e060c1b64115a34201d45f88115024a35aa109c35d06e2084c7a28309024647a28d9c5870ca61332860c08f05150d761098601061e0d7433a91b286bb084c1b8830f06ba19d45fc4ac586a62b143388dda9b3708348604ac58d0217ec12e8205059e102c09180b10519059e1b8821302ce366c56283f913b1185e30b8378a3d30fbc4ec51cd863a0c2a7f3cd4b0fad3d8e1f889d89ea701d45f88d85825604646b54b7396e60aa25b3c2631ea524ee65f84531971)) (q (ReplayFast.packedGroup 6 0x2f046e28e210b8a36c404d8b6506fe049434f830b02262e9a34fc67705d6333a092c1ed1b92162432a812509d21a7c2c6437f813637142e28b65178238846d88311061203ec089867705ae333c718812509d21a7c17cc2f90999049604d812501362b245b587a506fe31240c189ae9c630fec5b283951aee231c6a8909e9c43049c7a34dc581362f04655850316ca13fc2708dc503da37266bb8d510b19371604d8bc11956140c5b284ff09c20c4407d8d771aa225f26e1c3e5236536c6105911297c72f8c40c90b0998b43244d08bc91ec22d32170cb87169633041708cc49b1700c422484bf2255358e4e28d0d0052397a13ed09f04fa414a50fcde521a2331a13ec27d1aa2358c50f4d6b9aa232126b1c3e107ca30a26a8c3e307ca303a69ac86319812b5e5bd8ad71469333e8958093089247da662cb872282293a5f0cbe1144d29c605c85f114e217aa655c09b03a5329e32786c6982f47fc83d4c07819a41ea602c6730f5a4312601c25106112e5648c8e69122d2c267928b9507062c225ffc6cf0d552dde2e990c916ed2ff685590530baa42ba5f0cc6522822dc25efd0c9118d1e16356878497af231c4d0907e8d0b1a1434dc4f50d352436367890c9783026c0e64ba78946033c6b14b77918e41ea5acc5cd0a192cf66f28ae8962f34d46e185e88f031e040a54afd8062263a57dceb3083e4292579d15f1bca331a56fc2f909952a5e33a885513b128ae665915f198527166868a81006920868af858d104237941f38c5c93370eac12d498f889244aa32ecb590cb9260e0e08fd892fb133c61f495d8476246a49ec0b31f0524be284882f8a7e20ba495c53f219220ba195cedb06563912450c6ad0146092c00341e78afe0a840f3862a90ab110467c4849836a11d2419cf0d0a5120be52190968d130f9c633465d994e4534630461597fe39a4601460d92fa3e422d7c44115bd15b64e28ca1170e2d6c5a544678b66096a1a8c82f169d0d366028cf5180d0c768c0850f24060c3a15fc4670407289c27588fc83c700c420040e7809e2bea04dc1e3069a026c0738311038a013a0f1d0ef0137039c04d82bf06a2071410181e3235e2bcc4ee42bf8136039c0e485050d12143204dc0e701360d440e486d11c16183432e868104960edc1018af5057d097e8d7812d1455026e04d865d01ce0d340e4820304be165c1f7875d23f5097e10180e7038a0d340e484f10136481c1ed865d0b9e0c7c5d3825f063a47e43ba83cd079216bc0f682050c2a15b4348c3cd006200cc6e4456da192009c450856c8c2b1974073809b07b60d340e281c909e2080c2e7831f174e481c12f831d0eea47e41e583cd079216bc11c86e70d0208ec0d780fb0a5a432423681c91af62c2c59e8b231e862d0a2d7c6e70b5d17b64af895d10ea24f22d7c3090cd60c4438291bf04be0c742e781b50b5e18042f990c906d22a6411f83ab0b762c2c3028aed169e47c459145af8d02346474d85eb21922a641b4cb1714a90a96340811702520c0c0f588328137039c0e4809b069a197425485fd041a36c204dc0e7038a197404d85cf069a039c18f825f23f215ec5d38d8b0dae0fdc25482a50472081463c802721920afc5858b30854b1b5c8888677046a2eb41ec4235895210e4253409b81ce072407382031b1607142e986e722ae44fc32e85cf069a0c7c04d91f90b9e15ec1a684a70b5e121c24586690cee3cdc184420381ce072432e84a883c7072428340e7869a039a041cef501060a4c83a40e781ce1a2457e868103c60ab4101422b878a0cb2101c1e301ce0da49038203045638c418487050622097c33582e900e22f0416285cf046a215412d42358b9e08d411f8aef0b7508ae07381e306d2080c1158689041a1a4412f920109b60da490380e703c6080c344820d0d22097c0fe82c5079248042e782350d5a1a0418285a70bd908ae11a86ad0d12143426b8f7b0dae18541888e3514ea35446d98f1903fa092c70b83b71e2a08aa101c36901ce080c18884d70c19080e1b492070b96039c0f18e4f1de636cc29b9201116a29c436886890496080c1db82a50d5619ac18584a904563aec78a8c1d06f10da60f180e706d208d44248309017219dc2e784d906120ba4188812f1c62097c162866b0cee1c1435686890a1a185442a8dff07b2178c2dd4855847e3712424c36901ce1a24106869104be480426c80e70d121574286436983c6039c72783690c1a13f425445ab8e0635aa1b4c0e70d12081410581fd0406026c86284d9054b13f40e742038d120a920f1c0e706d216ac36b81e31c620c24188809b0ce20ba40978615058a080c1f68bc1182e180a101c1e30b56039c1848677040520be4e68b8f16b632aa0f1c1e30cbb3fa4169865d0e8b1a044914713a192252a101c55d09b1078e1b480e703c601743a2809b04060da43a2809b01ce16ac0f1805d0e2607f418e82c50c060f2430a8073075619723a2c1e30b2e039c0f183690b56017438986d71c161a24348431f845a0c7a389c4d71c6a0c2c04d867113b22bcc30a83f10c05078e07385ab06d21c4c26c81e32402026e6d3809a83c71b5c26c86690d5612e4339866f13060c1408d812f0d121a0450581e303ce128c7be86908e2715742d546918b9e08e418f45af8952129c231848707b116ae34880e68407080c1f882c486d3) (q (ReplayFast.packedGroup 6 0x26c1ca907f103208d42c6898103da1622109cc650c662dc207fc0b70952047c0ba857b06ba026c20785cb0c1e0ba404d839520ee03fc1e880b70426047c1ae84a902ea2774174809b072a124c29382f907ca2f8a17cc56f046b317c63140ff81360e5405b89dd05d20d74018823509620c246ef82510472052c28380ff06a10ba61ae809b2192231c2e582f907b60ba217cc09b016e43244638a370b962b9c1ae89dd05f21cda2bdc205225d0d7625485bf016e026c08f817521920e542e28b65118e0d7410983c717f627741fb85050ada2ff484f83e518c90d7604d80b7095243242e288c70db20e541ae83c900e611b48ab435d8b8a15ec00f802d0066277430a83d9097e0d7230ac5c5087e0d722f0c6690cce0f62258c6770961103e04d90c9072a231c2e789a1042e103c28780cd215d162648880fe823f02dc04d811f092b47e421bd1a303a9047e08f8437092a171420c4437816e047c1e389dd07a2084c04d83952192231c21b835c897b083405c446b8b5a173a109c093079e47e208fc09b072a084c2358073023e17e425e456d970e2d2c69a8a4e823f11ac10980b7023e15b42e280a28adf2674365456d8b9615b4903825f08020f3467c456d8be62d1c8fc85518afe215208fc09b072a11ac03982130db2455c86488c708da02dc2a88ddf023e19dc33a876f07b247e22a8c0b713ba1424603446b842611ac2e680b7042611ac34085511bbe19c406c4551816e026c109809323f243241e489dd118e11ac2fc83950a1e033470784bd8c72455a235c0b70136024c8fc8441219210fc01880a308d6171404d8395118e1b6425e915688d711ac27fca851f0512f63388c030bad10de7f7852683cf028c29b85e1018e079a1c3c6770cea0e1a1e9c58d11050e1e1ec87ad23f10dfe2bf89f086a32c2c60b8b94842718ec2544125886e0e1c47c8b54816f02dc109837e816f0d4409280b71b4e2f047b2803105ce36c404d837f228e414425e852707a613fc0ba852f0aa21b3c2e286ab0d061b143b88c870c1632322a8d0c91b36173c2978da71eca12f453a80fb0e0a07b40198d9b223615ec36f83d90d060f6c362856d0aa2075a2b6cc010aa3182451544ff8ed20dd21e9c37f06a202dc6d38bc11eca00c41739051097a1544293437f86a202dc6d38bc11eca026c01882e720a212f42938543019e15ba1a8c125016e369c5e08f6500620b9c21f9050842702dc17386b10d02369c5e08f6507a60f4401885b108323aec8284125824a02dc0fbc6811f89049605b8bc11b4e3d9401882e720a212f48758eb9094502de5e080b7024a36c410282130bfe4472092cbc1016e081409281f719550be61f282e995ce205c57441f78a062432092cbc1016e08147468681024a376c33881f7081644fc6d8918b23ee3434174809b219215b4463825d01f60e545b2837f06a241fc17c839b8c12319a17cc3e505f10dfe86488c704790ba604d8bc1016e0814746825d01f6376c33881f7227e36c48c591f716ca0b840ba823d8c0a329a0fbc125016e2f0456280b704ba03ec5e082051d1a026c1ca83fb16ca0b848648d6b0b9e09741028db102a20bdc2cd823d03ee401a11ec613050907de13780b11e62413c02081db03ee1cb4374918d0dde411c678902b047a3ab2092c0b704ba03ec5e082051d1a376c174809b072a36c40928d6316ca0dfc04d82e086ff43241aec50507ee14fc52190ac85c32b9c39b8ac9202904965e080b7040a36c41ae84a8816f04942e685c9024a32ac24f809b178236c4655837f07362d941fd80b7072a13fc86482e1118e354479888211aa20c2480382d717c2413c13a887514a913fe65581250d0215121cdc5c302490b8686488c705c104965e08cab013636c4092839b219213fc2e5820d17e2231c18491f705ae238c42291410fed13fe5e08cab024a0e6c1bf809b09fe1a7c281890d03da1624307cb2913f2183c49d4589967a457c2c685890c2a0f942b28c5c8d3f026c5b5439b86fe36c418b87fb073647da27fc5c501362f0409284ff219232ac46382e106fe43244638b650d3e07b447d469f86220c2407d82d71b862f8227fcdb1190104965e0809b072a36c405b81250b9608341888309022619d41748a712192231c2df80a313423cd482a900b04ea44ea092cbc119560dfc6d881250d3e13fc3678503121a1aac0fe87a507f6026c3aa8ba88f4b1b3c3408dbf226e1e9430147558d0619ac04d8ae70d8e1d5446a839312762e146c48a1291ab199c33482790b5647dc1ec84450945220e5c38cc3178a225465e4755968a39a45a4469f8b8a13fe04d812515ce13fc86482e089ff026c5b28bc11b620494655837f0d3e07f427f87a511aa3d2c44144ff92ee13fc6bb856c8d3f2f04655837f1b620494188830901f61a7c3aa897796de269c6208b5b16351d564bb84ff89d23212092cbc119560dfc04d84ff024a1d545b5890d104307b44104b6ba1922684463913919891e966c591f68eab049427f8bc11b6232ac1bf83fb0f4a1b3c48686ab03da19a433382790b5647dc1ec84250b1a16242b28be90eaa2f52564c8c709d21cda3d2c5cf024b2f04655837f013604942e290c9118e2d946a8912906220c2407d82d723662f8227fcbc119560dfc04d850309fe04942e744ff96ca43246a8886f191d0dfe27f8e20824b) (ReplayFast.packedGroup 6 0x1c48648bcd0fd22d42038c0b706aa00ec2df811f219201c40968a95016e0d5401d85bf023e43240388205923a294a096c60b025901c604d80b706aa0d4c01d85bf097a08342b982e700e2432488f85f117921a2c30582051176085c5dd85df174508166c7805b05ce1b1c1be837b01d247d48e742039356331a096cb4d08b2294a08fc2e7013608143c482c7140d01c60f58225140d01ae5398378807702dc1aa85cf016e096401d806b06a2081408f830f0cd6363c05b809b06aa432446386750ede09541218285014e01c411e85ba823f01ac102803b06a202dc096920d07f501ae01d830506a202dc1a9835501361a0412a824f048601ac3b78d8f061e19c408f91cb240a2394270866b06ba18143508368823f19c434083fb023e0e1c871411f85d619d43b78cf90886097a035c681060604b4094834f07960f2454986910b4e142c2e990c910ba0e544638bfd1422295201dc09b016e0d5408f820500d6363c5b2839506a209bc409859b05ee095412182a9219200ea035c351013602dc08f90c9040a09bc409859b06aa0bdc12a82430552080c1ca8b650077231c6b58ead200e40ac831803b03b20a4c0354203816e0d44181885c823f0d44182811f0ede026c10990c9102602dc1a983550d02095412782431b1e0c3c1ca8b65118e19c42f68203048227642ae859b04f24024833902d20a616b41e78bfd238509063b7825d1462033c120827c823f0d4405b83030136084c864835510260d4c121834d10ba0e5408f88c70c4a142c2eb830704f216c41524213842615e41a880b7049e090c187866b05c2187c24385ba85c30c3c3b7825d152e128a12ec05f0152128a109c351016e0c0c18380fb01360d54409825d0d5a0d4c34082550486084c1ca850b06120b8413c43098b622852109c12904ba15e46d3853503d6278c28585d31aee0f640ba8d6b061202cc188821287b31814653837d06f606cc63c8d6b06210976792825c870f11b43014203840613ac63390c317450da64638ca686bb15e42dd85791bfd0d4604d80b706a6073219fc46d21c50c764af860912c10c4681889411f4e0c544f4430985d2128a182c0b704b20c1212fc25f00ae3e0a182c0b706aa026c36c83530d020954127824309520c141848a090db21a0418283091b1e0b9c3c286d915ea033428790c906f2473c0298a9906d2283a184c0cd0a1e1b9c36c839503a2068c8ab90c9118e40b483390091d661cac2388f32860b1b6434081d115ea38248e582a90db21a043c2811f0639039e2c080e684f30c1413c8afa860b42747568421213d0be61fc8f6285631354464411fa192031c064811e84f3108c20e8eae8427142c2e9909e83cf2e1c1318a4e81ff3fb423a40e783ce0a8205bc0b70f2603fc073849f01fe02dc34080e70a8a09e41068205038e1e04105809b0b9a0e5486488c7042604b44ee880d0616472438082d702fe1834492895f22ca23f213cc09b072a02dc07f868101ce151486481c70da60c244b28671021a102c3df85cd118e084e1fd8b650a16174c13e40e781ce0b9c53a885d016d039e05b80ff04f247e48a781c701360e5410980e7024a0c142ae8c1684f303fc05b81c704263e8407f82f90622026c1ca86cf01ce084c13c85cb1bb60c2409285d70e3a180c12580a304720ac419f855d0d5619a4333846d07b10cfe016843901a10c4607f82f90d9e19ac1a842f9842609e4051809b21920e545eb427981fe02dc18886cf05f247e413c835085f3026c1ca80b705f20c2c09680ff06220c2410686ad0e3a084c2bf85ab0afe17cc1fd86cf049608e419f83d90cd20d462ae86aa867f00b422285e305620342188c2f90612083418843058f6239a43d742f9816e084c33a87ad23f2007c33b80ff06a2083418282f9152e112419f8aab0b560fec1c3433f84260cfc1a8c0ff06a215744864351816e084c33a87ad23f20c4405c85f1079217aa188c2130b9d0be6182820504bf0bac54b893c842702dc3c9821284bb2c248b14213816e084c185812d1bb60c242df8ddf0f02026c1ca85c504a208e42e9850b161643241ca88c7182e246a109c677016e03fc04d85bf0b8a071c10991f90032031c06491af1682100425187fb1d9a432408fc629023d084e00f85c505d6026c1ca80b70296084c1e385b30b5a27742e9850b161609740ba8ba684bb0e5486488c7169e3b9c5a8421385d6052c01685c50b7e19d4335809b072a03fc05b821304ba0c4412882391e6e097c86482f906a21b242e9850b161625721a8c6810c0615846df42f9816e0974175801f0ce203fc34091331f06145c8e4425f805a2bba109c0b70b8a026c09683950a162dda07fc0b70d0203fc3588da705ce47e46ed80270afe084c12f85ef0bca1ffc2e185cd0d2d0ba6067839884bf03fc05b82e71bb6009c6d391f9042605d4254421381361da405b80ff05ce29d40d7837a81ff02dc04d80ff0929047e1ca88e30fee211447488c71be103fe07f809b072a1a0417c80ff016e0b7c04d811f05d2432412f85c90b9a2d942e183950d0227742b6821306a20f94703892286a331943088c608427428482a83e504250be61e4807312450ba600f803102ea0dfc22480b309fd097e04d85cd17bd03fe25480b7023e05d42bd835d013603fc1f7860f023e12a40ba80b701fe0d7412f83db05d2)))) (q (q (ReplayFast.packedGroup 6 0xea05bc057051501c605b835500e200ec172869310d231f45fb81dc80e300ec07281170226069c05b8693061a173417282b906aa172c038809b0d023424199832f03fa057c77788a1067a1e8470587ff028d044e01d80e5022e044c05b4117816e1a4c17283550236049c522823903b9044e3498355034e0c22072c0b70b6a00ea05bc0b700760cec15c8da700e21a0407291470226144c8fc80270c7a05d2089c03b067602dc0728071228e3e9410581fd22460b9c6d3861706f212fc074813b05fd039601d91ef0b9d02de089807101ca432404d803b05720cec4348c7d23de3e9407d8129022e07b40fe8241016e048c21b80cd23f204bc0b3c4bf027710fc13c412f95be086a091c5f918fa045c7d2886905ca0cec51682390cca291205bc9a1016e2e4452b8cc3232a332a05bc0b71342048c0978de5040504be0b383811dbe39a41318cc682472e1c5278fdd1981044e09d80e58246044c04d803b0572432403880e5060a03ec24f83f716f6086c5d883810996195c56b40e58246044c01d833b00e2432434086ad060a085c20583f701ca206c4974123822601c4340821703fa082c182811b02461abc20589c482470c140898071093e049c01d833b219213c4286882e82274324089809b042e07b41068af31105044e03885f3013600ec15c90c9060a04bc0f381130246039c3d6885523ed079e07d881b192219743058a35152a2ec2097c07100760cec04d8127023604bc12081fd1f49059e5c68de5170d02de2de8bc480e3047c05b879300e102de038811f016e0b944348c7d1f4a045c11580712192059c08f80b7057247bc4348eeb1f4a07b40f3421b941a463a0f3c3fb0ba60d4c2859057143e079a0b3c071023e432404d8167047a02dc8f7886918fa3e9407d811703da086c8fc84a90b9a0dfc066844915be31846f28c5a847b059c038811f2192026c3408545016e0b948f7886918fa3e9407d811703da0bac115c69317e9069e11c8fa482cf01c409dc11f1ca600ea038c11f027629d407d82e7219201c41bc817f034e17340b38cad1915069e0d384a88427062436341a780e2047c09d870505ce376c05b8d410722083435887510c061c742e740718276069c08f87050416083453a82e71b4e1a04109822b0bde01c47b2811308923eac150861b07f610642f040718456026c038422b8426047c09d87050416369c0fe81a705ce29d41158f6502260cac6a0422ba39e0de2109c11f02761c141058da703fa069c53a86810236084c2a2825e8427069c08f813b0e0a082c6d381fd058a446c53a811b05ce02dc19582390455081630286ca834f04ec173811f0c2e29d209dc11f016e04ec34985cb034e1abc172868104260be4170821703fa082c47a834b150212fc1028ee88427047c05b813b034e026c1828213061e07f41058350842702dc25b87bb15fa046c2798fa48277432408f80b70276084c8f78353047a085c0f68316847b04ec18281132192047c05b81a7042647bc186809b042e07b40fe8311114e08f218bca1f1909084e09383048277432409d85d3062e0d4c18280fb12f904ee0d386af023e02dc1728681060a046c097821305c21a0c10b8239096e04ec8938b0f0a51084e3dd80b704263e9218bc11f23de02da184c0b705ca25bc19941a78612047c05b81a70b9a0c5c1a584a8862f0d340ee4309823e02dc0d38693060a0b9408d8127148a08e410b41a7a1920c2410b820d03da0c5c0d38bef07c6306a1a9cd6b1f910c5e50f81a685d70bac4414309860a0c2408f80b70136085c0fe820b062e0d461a6823902261a4c35682e50d020ccc197815f1dde21e419e85370d6e1ffc2f5434d8d260b944b78bf2862f0c1410b81ed01f60c2408f80b723de026c8648311062e1b4c52183f715be152c62943178d02047c05b86ad013643248f78309042e07b46e5831187a61f9c6f2888286131ab404d8305024e0c242f789fb03a10c26182812f0136047c05b81270236086c29b91ef0d5a0b94340830f03fa30141848678861f3e9405b43098d26173a183c22918750c1608f82f9a24602da175c2eb05f10c0e3448c3085f3162c3298565099a31820f3c1e719810bae6f287e685c3288c3ff91da85bf289c607809d135d0ac62f385e90afe112a152cd8100a60e9a13eced91ea109e62db85268483086c120422b84560dea12fc5ef0542391430d854281cb082c0fe809b0472448c0898317048227c477780e484bb0d942f342418a6e215401a423d806a112446d421b9dde1eb48cf8330842f3e9401d421383fa12fc4c784f2840b460c7df41f7843615942d2411f867600ee01d809b016e0d5408f90c9118e0e8201dc09b016e0d5408f81f7219200ec5e5820505be27fa102c8c715fe2be45af41f78d5a1d1401d41a7998230a465e8d891941059e0d389cc823f07dc01d40718d0215140e8403b807602dc1aa809b00e2432408f8bcd16a226847b0411f8136059c05b835500e24324463811e82cf0b9c6fd80b700e2026c1aa811f807639a4662403b8b7e00ea038c09b016e0d54038811f025b4324770411f813602dc1aa80712192231c01d85bf097a15cc12a911f025a084c17c811f02ce0812109c12d118e15cc2f88213184a36d42f54213a0da3b72102d06d040904b64638e691791047e3568681056101c604d80b706aa) (ReplayFast.packedGroup 6 0xc01182650b96271c2df85c9039212fc05a805f03fe083c12585910b2a165c42b81750521017e1a085bf0b92072405a85cb04b60b2c10b82108047091400185cb0442432400182650392000c011805e8423028c4d0904d200a08dc7974023868209944e385cb045a08a42e4823f047212fc05a82ef0b26163c0ba802304210bbe05c829181460842132c5cb0a1a12f42e484a880bf000c2e5805f0443174c35085cb0ba6142c11682290682172431b82178ae617c461d4075859a0824154405f8006085c0e48003138e089c11f822106460ca433e823900ea02d402f858f07f2476202fc05f10ad08861a080031daa085e2e583410a1a13c46d6892a800b001436d4211934226b451a41998cd20f4a0b3d0c9134104a68648a42824743244b64003852208b4132838b02ce04a41a0839d03920eac00187ed009e43bc86a821f0036467c0cc866d09ba142c2e98122800709941c7816701a20eac0e4834105221a54177822d0b3604a41ce825b07da09bc205821112ce19b438484db0476174c753905d00064092108c38b06820f140ad919f01e63aec26d85d31fae3dac110821703060842205c55d02cd0fb61a081c907163b4c10c8f5b003601648cf81990cda137428585d322960882148c265071e059c0688129093a173a132c34104ca0a421ecd02108fe409a148c12905220b0616985ce8523059c36b8d4c846f09d451a416782520d0428684f1039e068c0b382370b9e166c34a822d05de08861a09025073a0c4c1d5905d0526088446b874d05221fb4027875a8523409482e82931d4e096c06b82c104de34dc5544237871e068c1a0839d05a6417406882371d4e1fb40278f2b20021d041489048846f11dc82e862f07160e7482480d700c6068c189808b0e7e0a4477890250e961d2459f8d0f0e523e6404f81b91e5606c47eb41678682059c11b436da19222ca0b3c34104c904a60b38128850b0a6c305877882cf1574890414591da2f62094c3410d2617342e286d1224219ec283842f02ce0f640e78d5504360a14051843f028a04a4254414586824484283821b018605142054285a242141c1a080c30bea05144cd421ba1aa087c8eb4167885e448428383410d260bbc2e685c501861b4433d8323048a08e411f81cf0a2e028c0b38129050a086c053885e82cf028c6aa839d02ce180c29f83ed0cf2460c1b68ea920be035c28945178b9a393c25445138f22144a217c341085d144e82f904b0b72400a27fcd6f051113ce28286d91bb1134e29889b089a319cc73890c4899b1abc8a4412787e6049a265c69306cd05d63a98174897f172c2df84bf134218c464844bf8bfa0fcc2b980b902ea083c3a98a5c860f07b405c4175860e3dfc61d41158b7e15cc1f98115216e083c862885702ea34fa25ec2411caa47ac73541e589c630da0a2c69303ca0bbc10c8d37028912c653b8c2e892b15fc24a41b38366060224acbe50c2d124e513810712d911d60f98b3286cf1b3c404418f90de063c2ec40ff81fe12a20b3cdbf02ce180a005c00b1db209dc7ae4331811e006401580911f0e1fdc10c8f511e9a3b641b383ab1ea90936198832d049a17aa222c2ed06ea0de41c881e703f715fc0c8853703f6029c1d3444192da040447e4129926e04a48a4443f8eca44648cf424d847e0932061c2ed0716030a217c6d1217e10ba21cc7ff08a110de095853309b910be4519126881f0f1441943ed89761344269840e86db31b4658860682cf12dc6b6816710660fb41b6440f90ae02a47c1440b9f12096a1ecc6930cf60f4e33986771415059e6d184b71ada04640b3803481f335b407c4387848225541fa812b09bd0dfe38189ed08e90da625c817486cb07ec30e435d90de163440b8ab703e629420afc2ed02bd0d565778e9086a30a842f584910efd0a663568298869b0a6c7348778867b023c144433b8d5a3e8a19bc25704a20aa2132c22d0d2a0992197c019005a10045a3417587da05d422089308657457c55b421b836a086a177c02f05de089c522431f80a2100218bc44100690c16184867306090c462f9830f887a122c2f4430d861a260c7ba430d837206f47cd430988861fca182c42f1fde30b2101c2031c49052e539814b05ea0dea17fc789074e154405589e105f30ba48aa42eb85ae07b415242e5950208ae22181850c8e19cc11542e186ea0b1677187e0857332cc3108a0684bf0bcc12f42a586ea46e43c442998af2270213cc37d149509762f7825c84cb2a8444f919e84c7136c2b484d91de604c212fc58103d504ee2be813a848312e47c5423d8ede0342117c1bd11ed019e0228066845735f484a906a843708e46b94217834623aa108c1a305310836331864121c5082e26e805f23cd080e20f8e1883fb360408d82a50036007c6d181fd0cea41420fec1851dc6112a0f3c5f50f4e2bbc61d41df8daa24820eec2ed066e0dea0d3c60518ad057e11381ea828f19cc6c284dc828b006c0958f8282770bbc117412f8be21ab433e90dc82530b34003412783be361460a4123a2961d6a08fc73319e1046e6c08057074d045e0a7817c802f07640028016822731b4305860681cb15e448440718ce6179201dc07101ca0b9c01d833b045a259c0ad912281cb01c404d868101ca00ec1728695045a09947778211072e051406782af1d91039608f8071063e)) (q (ReplayFast.packedGroup 6 0x9fc02d8c1d1b9a04cc0b68e87007a072c1b1851107d240842a380091b5236ac24385611e0e0a3c02c878d21c63c2c0438cd301a61bb489a86e32046120c1e78097196e40a202cc28f0012014c02c8f0b1fca334c3768bc71c4e405a25fc557007904ce09a813300b21c121f4c05b07d109fe03689ed2042016c13f9024882b3a1c0b684be881b121c2d4405b8aba00f2021c04300b5027e80b809f2035010e021901f034600f40d78fc1048200240dc8557204e1e1c38c91871ee6144428a90d3204506d681482972035010e01e804301a63a1c026819f838e4352021c03d008615748124043848200f402181a3001210343b186ff036a0284810845508ae408c8728511035e3f040dc819e881b00248818787035e3f020dacd870aae409a0b8ccd301a6340209fc62f0c9218ec80d9029052e478a02dc1b51e1500468bf8717081a004409f403d807a05c4812805b203e43bc7438331884601b202dc05b20420cc41f4d02500da09fe210827e866300f40b8c1710a0d016e01e805b0eea17245d6427fa1de3a1a120c15b1f09054e41484fa807b152c01e8153204209043834153807a054c6d58947204a002480f8dcd21ae30740ad90271f823e147688d86807b054c22a84c3001236ac20a84d71d0e407c01e81710662408421383e90e221bdc66980791e16035c13f901a8663121c67484a682a7054c0b8902504820cc428b901e8ad3432427d45178e0e4084249c41d00d90cc6812815308de1184811816d1e1600246d48dab1d0e0cc4810840f88420f0423c8cd30dda45fc2064331890e3d5a0a9c00902a61184811833109aa149c8138c1d1f82145449f43319a0a1b5487541538d6e36a46d58f57090a21240e74009881e3a1c24981510aba073c0d1855d02a236a46d58153035e3f04885901f12460024785840f1d0e00dc06990e9094e409c242833082a715742078e871b5236ac7ac81531f0a478428b84a1094e17e46ba4517881e3a1c7ac81531f0a05446d580c90a2700ec001814c88f71574279847b01de06da207c00902a236a410f840f082a157487981a18036068423d84f3a05e143a23dc55d0b9a075487484a709521b4424281b715ea44cc6b48506881f40940a88bb721aa3d6400d8155233e3e120accd1321a904c609a813101da1362004c1510a2615a4232902308e2115428b84f303623f040da8f5901ba068c0a88da91b56054c0ac8f85204a478420780f31af63464813901d203611ec28a829501ae00222b4c5170a9736a46d58535924612a228bc4f3036a3d640a8855d204a0564289c7ed1d0d13ce0a888231d0e073c2ae90250c7e05642798f58881f05440de902701e7471c079840f0a7d13ce02981b50c96026c88742a7854e0eac1cc44bf807604d2198c3312045124e81281510c7e056424942739fe209cc80b44938ea63d620c7c567031d0fbe2e28c4c8523065440a4127a2e61fe2088c381052101d639d85cb02220cdc03a41118412483203ac493038e17243ae83ef02a201d405681a304de044409382bd09e60fdc4a84111815a165c18481111d990fbe1f785751d95124e05685ff0cfa124c01d84bf0062007c1f7899517f6438c2ae83d50d623b947c144bf892602b42ff867d0932438c8c48a62892701d40ea42138cb2084a21fc6c30a9910be64b81ed073e0acc76341a78a623b140d386c4881739bc2ed43ff8fba2bba1f6cd2d038e1fb21e9c59707f50e3e2918acc86630ef422b87230e4a028213ec4d715b907a611281e9140d002e005827c849b43245a840138a1e004a0fcc03b0d5a072c00181cb049a00ec6f78019005200b40e4911f026245e48ce838f0b9a127c0fc83ff219219cc26e88450f2e0cc21c7c24d071e0f4c2f980c909450f4e0648093171109360e5834100761ab400180290126467c12642e18926276a11cc12b2189088e3678bb4842715cc5fc867d04561e9c0c285af13c23e046c8837905c20ae407b8298823717fc2b986590172088c0b5811a83130d24265406d87da0f4c5f4806d22622fba036c06d0b962f9a036c3d317d206241098b61047201b42058bec80db0e04036440ba19217345f7423987a606245c9840b07a606245f486d10b9a2fb43058de503e60d6c5018f211a9d084e11c8beb12e208e42178b9317d643245f7893706fa0f4c5f48611042510be11c8beb07a62fa43088189085e3d7c580442f87a647b45f4423987a6062411c840b8d3a2fba11cc5cd04722e4c1e98be917da182c54a8a030f520f4c5f4878903da1d847348c0d160108e61e98be921922fbc2e68de503da07cc5018def04721e221f6c03b14fd077655281dc87a717145a943198d1a0c621b9c01921a90c6e18d8360864743742504309842a080401a413d81b604f2149c2930db502de02e80b685df3a9475485151ced0a4630487c90d96145471542658d5e17cc1848c2d0cc2155211cc5f5058e0b3461d8675140d08860f98220846f1b5c8d54221807629a210bc15919e108461b98e32841f2344535815902aa399a0f1c01b03c507fe11d919f003600c407984db080105d63498bfe800b417480082930009017e245862a80470754001d0c90682000c0ba85cb0046142c2e981c9026a22cc7b540238682000c33e80230332086c02f41758b960d0428684f10b7e1724254882f0c6e15cc0b5405f8682) (q (ReplayFast.packedGroup 6 0x234004819b003643cc8128273203e095c6a1800f2036390c785404ba042003481183c108f23e14008804b0822015c38c922d086615ac2e88d0b0a221c7c0858d0f230e166c02e901700c633b403c901d01763f040cd9175003600c44f040bb873a18141c4868f0b4901e624b862c80c7068c03c8fc100c607246ca4079834600f47ac809103622e7c785901b007e03540504063a02e00f47ac80db00121ce466e8363225a407202ed021001a408c1e084791f0a0044025841100ae1c6491684330c2240a202bc00d204640847c28011078211e4021803d1eb2036c034808d00121b043c39043204e3f0480e82511fca011402b84330eda1b840ed901680af0244575800d0805012e01e8f5901b6003481183c108f200243af8763245a440c21986c10f0e410c8138fc1203a0244575840280873e14810800d204600f47ac80091d0e00e4021804b1b05010e01e8f591d0e00447c280db001a408c81083c108f20024210902500fe010c81386c10e3248b42018432808736a46d58ce0802300f47ac8f8501b60034811902108f2002422a8043203e115c7858011084e017481385570b6d012e3b1876722061bdc6948a66802300f47ac80db001a408c23c8009009634b42cf90f303463f0481281b9083a22bc008870e80873e1422a902100ae3c2c03c8e870166409c0e0804301aa018a059c55713a1010e03c8e87007a3d6406d800d204611e4034808d0012299c71691ad04ae010c80d84a3117e122c8144079801a408c0048079081e409203cc0d3007a3d6406d800d204611e404680090aba12a44e890270382010c71640579f0a11540069023204211e401e8f59001236a46d58d4303623f040dc8057203602cc743803901ae01e4812855d0a6901e6210807900221bb2059c3ed0a69015e02b878b0c86438c25440b188e2087405940778b821412021c6490c7606d2007c091051e03442459029053a405a006c00f001a3c2c242846523c9003604a8043001e00f46d48059001a1c0c213400d9b5200f40078043012a3d640068fc1034a0164743901f008e00240b88455026501662ae90f302f20682006c087001e00f47ac800900b23e1406d800d204e07046f1828f0e060f6471680d301aa3a1c031c2572035017636087210ece2dfa02cc0ef238d010e00784850271003e01e800f1e160164025804300ba407c23483e880bb01740d18043079e123403b8fc100c6409c0de803d1eb203740078f0b204a0024457870f017a062c2888465089501760078f0b00b2012c29e4043801e3c2c02c804b0a7a018c81390252042016401e8f5900ee3f0406e80090346010c075405980c6409c03b8fc1001e3c2c81284251b5236ac743805d01ae406c24284650e064084210809f034601643219044813f00f47ac80091a86432480f84c702a6361a031c00f1e161194247803d1eb201dc7e080dd001e3c2c8128009013e407c03180b501661a640d1801f1d0e22bc393844b0e1e02ec28889ee80c700f47ac809f203e011c03b8fc101ba02240078f0b04de02c400f804b00aa04247438fe50ba2018c129828f202e076c13487430dc20eec13f40b1813e407c290848f007a3d6403b8fc101ba003c7859025001236a46d580b1034622bc38780bd02b2113c21a83d70a22062c05d81b90376275c7c2901d1d0e0c9421641598bea17440d18521091e3f040498da90676156480b8ce5203a2bac41982b0813f123c0078f0b1b524514697833b0ab2150a03bc00f1e1610946d48dab090a119403b9027013e068c69680b1016a3a1c02e801f01ae113480d85f51a32438c0e9409f813e00f46d68dab001e3c2c2328485204a3d640ac80b1016a350c00f901f2192113426389af0bea1c746de84a482b3003c0d88f0a813f003c78581b11ae101de2328523071e09b400f857f016617d43d385551b29003e8128093007a3d6400481591d0e034c38190210842334c0078fc1034a1c9c04f8097203d003e0ac842500ee003c81341598e0600f40ac80eb81d6407a0acd021204a05647c2803d1eb2002420e82730586409c77c90eb090218ec814415982c20562161c4c70ec61c2c2a684f684e7327c8828d8680ef3a1c069805da0464094743848500ba128401e8f59007200246d48dab08aa119423084631e16407c21181710346074c68c827320350176812803d1eb23a1c01c800900ee1bb48bf805d203e361c13f405d818a3a1c02e8fe5001218bc324849f0c76406c81480d7052e3edc37a874f23c60b0c785826f228901762cb805d007a0cfc1fd8db3116a4314206c55d09b50cfe6d48dab067d0fa61e4877b21c909fe381902084833a1c7f280090f8a406a09cc46123c9027e01e8f59034a037437686ef017a343c04f818a826700f47ac8fc1034a3a1c069901f0e4e409424291e4813f00f47ac81a5037a06ec813901d091e355c04f40ed8b863e82075c3c900a222c204bc51121a5016e361901c80b300f47ac80dd08fe002429c851121a6407c021cd87119622ba01ec241007a03b4075803107d240846d48dab081900f61f4902104fe407c02d9025008600f42118e87009a00ec09c84d909721c1a01ec0591f82016c8128043007a151c00487870e42440c38d86f309ee130c20a8043007a00246d58cd31e16158453e8613227e26a202cc065097e409c0e080431a4e) (ReplayFast.packedGroup 6 0x1ab42f3865f0645002e0a885cd028a004c005821f0a1a0132009c13506da004a0a2c5cd0daa001c35685ef0392054411786ba800f0b4c1ce862f02a217342e480070472094c18981450392214c0ff83f70a1e08ec82e8ea7064e002439f904883ff07240ff414582a2173400382390b92051412e81ff82a214340ff425d828a05442e68007047217242ae825c84c343244de425d82a207fe0ff84de828b05442e68007047205142e981510a163daa0a2c5c30b9a05444598779028a1a1c34d42538b9a40d40a880070472094c12e855d0475097615e851284a740d40a885cd000e08e415e82530a2608ea129c15116b1002e005822f8cfe08ba11cc239001509060018019121508e633f8135039208be1fb890080170af44914007845e091400481510fda09442e682d321aa007c6988007093e13c431d850d1e564004846905d002e4262003c25102a21fb4168821f21de08bc2e685c9000e46fc16982392192090400589db142e293c22083e31ecd002e41a800b020227da120c9cd12da392c4c6423983921282117c1510b9a09443f68373048a0b4c1ce821f176e08bc0d181c909e606e4066875a845f12740e740078c76214c1b982d3000e000a0c5c18b1561088604980c701922e2210ac0ad01fd0826254860101fd06ee01985f50b0206ea0f8cf8106f1076e36a8b56809f013c15e41bd81260c5a0ddc5e71b3217aa0dcc4df09b23c3c11c405189be01448dd4131a19228d2026c4df009a04c20aac00b1532055441d40fb86b6173407d41a98b962aca0d2cfa1217503ee0dc80fb00762ae207dc5cd037203ec0d281a900da30f42e58c8307ca1594782919718e2202c51984cd183106a60d486d1100d06a62e681a90372172c64141a9837203ec89081a90b9a06ec8cb89e6837706942b2858507b606ec0f6858a83771b44355866522920b3436886ab0cd20d5c89083fb116a25d487784da837306e40d2860b0f5106e636881a50c161aac3418f210da20eda0dac46d095100a60148ef2835303ec3ce41a586ae069489080fb0f3a2caa0d2c357034300ec55a40fb83421b4435580fb0cd20d5c0d284db1871069636886ab0cd603ec185835703422ad40838105136e07144a241a18b9a1b440d086ab0cd603ec185866909b61b4454f85cb187a30dc734837d1a9e2a3c50c41a18da21aac33580fb061606842e68cb11571068608381050b9a06640e28cb1137506666588948832f29940838986831f1a54072418d807603da0c5c19d16e9060e0828dba805300bc01491d303c505c601d836082bf00ec01141318262137a0acc39f192e0acc8cc41538a621b2a01ed11f007904fe2c0815e82730bc41334133818e0972087c2650609042e8d084bc81ef432456d408383b2020a073c57901cd03ce83791fd06f103ae1a08d4e81bf132400740dd85920a2201ec03d023502f6270898081770e045e640a591fa276c0828a26813f06c40e6407d884a176202dc05b13d101e671e81a880ef276c51382e11b75018e7e383e100d901862ba859880bb0354117405b84422d2a02cc49f0b6d015e304818e80972bbc6594047916647ca021c52501ed00fe104811a807b15cc0c28201042a065c224803480730e341bb4011983e3aaa007cbd3001e2e842e68038801f0e7401e8bd30022313401d800f154500f62e28bd28073314436883ef06b6393200dc56b0c22456a008c5cb1895003e0078c5122621734629400f974229640f681f3143a004458c889516da0bb4152800e802329640fa81f103e607b440b856510fa21fc34780610f3a0efc06f86e10e8600448a88b6c80230adc50e83631ab6410462782a50f1219d41598ad30f4d003e6568c4e801b2964195400980da003c008841307a21064006901f00123a1c01e8423204a157425384dd00ed0046243800e801b27b40074009807a36a400481790e021fb402c4009801e27b4007848700123e140b08b628013409480f800f090e36a46d582511fca002419a8f0a801300f47ac80db00ca003481183bd008e023400480150dba1d3c38c80108013003481183bd08ae00f47ac84c7008e00e41f580db001207c4087870f00361c5201cc03d1eb21d643ab801b8e9e1c5c008cc9f204e04fc875400f807a3d640048da9001e004400d8161043e407c01c902509be131c499403982c2087c3d9847a8037003c8108da91b563a1c00d8421084e40940b2855d171601fc814803908da03cc6bd805b204d00e66d58da900223a1c00d842720421084812855d00723c2c0d184a90c8219243228d5507a6090201cc55d08de14d200dc03d1eb200e400690232042002403e4011801e40840069023007a3d64004801b0a8e15748128011029a0584743840f08423c2c6c18d430ec6407c3858e3a8023006c2ae800f1b5236ac008801b0aae409c2ae9025001e4084006902300120584743840f0842027c785401b801e00348119021007a3d6400490f5039e3a1c0b29025081e10847858d831a861d8c80f870b098e15a2008c199007a136c812800d1eb200240e6814d078a2ef48908e351f8214b445988ef031a060c276400f8086004401e8f591f0a036c006902320420f0423c8069011a015c38c922d1a1e342c21985110096409c28a8fc1001e068c0d88f0b007e029436e8261202d003e0e0803d1eb2036c006902308f2))))) (q (q (q (ReplayFast.packedGroup 6 0x445a00cc67d0cfe1a040158019005a023c20082f104320c1418582751a410c2e33f867d0d720cbc33d801284eb364c13a8dc6860b0bc433f867d0d72197c04985eb00da1fac3f888750fc90bc635c824b21810bae5c88609171d0b9633d812885a3184416842e19972182465d42d18c1632fa164c03b000508f6090823c8587071c4a542b795aa292a15ac09319f10a96179837884d313a4134429d970e07cc5374127906a049c7818f1e8517122c251427f89a626ca0d0c27b00470a7413d82a5004630e40d08945069631dc0c9c19300d906861528349004630e401d8ab509ce31dc0ba80bd00d9008e152802315121b34644834b18ee09fc5d5804f874210fc3184023854a00ec0d0889d0692132c01186b5009e0af43f6828a854b09fc5d587e9165506860d08a2f054a296c63f42a58b9609ea14ec5cb18fd09fe13f8c7704f60a4642d80fa84ff09ec01d80fb0a06251427e8c39156a041417e803b156a09ec16c82db1656030c5bc427ba192322a139c35b000d01861f88060827704ec2684201988a1824623413b840204ea134c4ef001d099e32f867d1fe9021604289c880cf02140334265810a357212ec0851c59094e04286dc847302143944015810a005211bc3f5218908ae05180c50bd5084664890c3146908367f58c8a8413140407d41ff856a2b020fdc5cb1299064e271898082b313f407d41458b8a2b02093c835106e09d47f9410f939e18244e641039286162a053c65105ae02666fd8dd2811b0e040ac408ba0320bac72e4089953a25fc04e89da810b432404240878be610f424585e4807b00f438640859a96029c0a28099014e1f0404287b50112021405387b5010e022c2e484050fa502266cf87d6810b0214448810f19fa040a042c085014e02240468d4b0a3a1f3a042cd4b021e029c042808d010e049c115845b0f85051601d87b8824f029c04c808901161ef46d087c0821f029c0878d531a961f0a087c103014e08dc568810f1112352c3ea410f814e3f9a081c0a71a961f6a053c8a50132040c08780a70326049c40e85c50b9a226c22988b8824f3744448410f824e0d241768379010e022c0d88f10814f00ec09380a7004e043c1a48144821f049c0538027021e064c0fd8d530fc507ee3f78e51010e022c13d87e9104d064e0538127004e064c426810f1aa6211a0c9cdd1109d05161768089011a021c438819507223f5477d84471a89049e41581ff0112022c1b740a7814e07ec0a280a7024e021c045912d03fe3c4a093c0a717b6021c0458d15028a049c33d81931ade0e5410887f903021a4c21c4193810e029c0458f1d0326049c29f4145814e05143588ad103f6118410441fb811a021c0fd4145828a023404380a703f7022c78b41939e361b0c78941458d62049c053819303f636f40a241fb810a3b8c0fd8bda8327021422791b50301049e0538089010e022c09381951ded049e01d8193014e049c04680870116110c78b4127832608340538126841b0224045883d16ba2ada093c0850d5e36f4093860100ea13fc0468087011607fc79a86091a92233a0c9c0a70112021c0458ef70d5e36f40c9814483ff212c1c0882a8327021405386af1b7a064c00f81ff0f4e17d4043808b0af2226c1458289162e3b3c78e82330b463c220ffc5f5011a021c04583ff1e2e17d422390e70511064e2fa819301ce07fc01a8289181629dc1ff8c3a83ff17d40c980e717c9029e0d8919b015a022404680a70d9a17ec5ab8e510b8e07fc433851d10c907fe0ff8089011a0834454851f001d083604680871ba2226443d41ff8112083446040a78112022c12980a7047207fc42740a78362094c12e80a7015a2244042826506f217d433a82f506a20dda132c08d1aa6219440f886c84bb022404688c50a3a22e2129c1b11b6e2a2a11cc089011637444268da1106108be0738184828b354c0a2420d91023af445641ff9b422dd20ddc0a7015a0a440c88789009606ec07384b0828b0234045886a8207021c04581030f06466a081c03b03fd026604c81c90132229404d8145046e040c3fe8dd4820708dc08180fb0136140c27086d704724524117820c847302240438d590f6908de8bb919a845f19ec3f78dbf00c635e43d5420d8112021c6ac87c2828b026445280fb0a0613f404d8089010e20040a287a2820703ec04d84fd0a060224043810310021e8c0e481458fb21f1a081c0fb0136140c081814503921ee20a2c0fb0a06026c081814503921e520a2c087011610140a241ff8fde1c720a2c0fb09c235e433d86d700c605120efc6b1046d0516445889710c217f46df41038112021c6ac81ab0206240a04cc891013237444454099828a00ec40781ff041a238401d81df0fb602240468027032a00e444488e71c2202646bf848f0a8108360ef87db041a043c6a98872841b00ec0ff880e83bf077c01d880e83bf0224043820d0fea356444281ab03be32d2106cfff110a0234043808b0c4e239c22d8873041a1774470420d8112022c1728b5d108507fe466884283bf0f6c04680870116101446989a307e621ca0a2c03b0fde1abc6ea404d801621dc70b83a6801717d43ef8646800f0544003800b10a60e340e7879f03be1724611850707f603ec0669085002743241a9400b800e214c1c686b1041a1d42003c0070bde002c31d849d093e) (ReplayFast.packedGroup 6 0xec10382ff0293374c55b40bd8fd22e5c2e68c7102922c9405e815f074a0aec52c81ed172e0d2c0368cb10312161c329818b138631a20c5c4af172d062600183e307ca30245b98a1a82bf2e5c00189cb07b6171440b8023172d052605e8a5b02920e740ea414982be052451c80d7196228f20afcb970b8a004c0af80bd02d62e5c367833b0b9a01b45cb86cf10f232a427e8875188d05ae009806d172e1b3c19d887909fa32c465188751885057e0098b970d9e0cec2e687e9167633d459c415d870210ba05ec0bd172d05262e28b96828f172c5cb411f845a1a5417681dc81cb0f8c036407f8ca21b1a03cc6050c160832001d0c918e601fc00180790696035c0728635167501fe03f800300f20d2c06b80e516761b3c15d89df0b962cd42e2806d166e358444a8b0d00b22b9206bd0c90b9a31ca001c0d72192252c0fd800301ae24a408f87e91225047e06b90c900f2252c0c480d7126a23c401d8903234e04561f2806c81af01b43428c73136201e408a80d712d61e6c592411582a2000c1714079972e173403c81151702000c51f8bb8822b000c5d2804f000601e45ba8a3f176503ce2f8811480f301e4072c0030fd22e9203cc0f301ca000c01d8a6115ee2cec86183a1074a277c1be82b306ea0ddc16b817f00f20bea079c0e5130a000c3f4899081cb1df403fc003174901660098a0880072e5c01d8aaf0006039402c80c300fe0a444df8f3b16e903b628380fa81cb016406b800301f613840618345127e14fc07687d104fe0392076c03b0202153c0c540e59c02057a001c0d700b203ec27084fd069601b42e685cb01da17140fc80a3007604d41a280e51a7a3db400183930402247c3e840ed8076240c4a68935123e23c2072c101020a269202cd0c900b231ca06bc03b155d016602c80bd8b9631aa03fc2091865016602c8209186601b405e80fa80b300ec5578b2513621e6c49f40418b0200bc152816b033500b60a385750aee0fe4079401980ae0002009c04100da01fc0168013003219f433f8e031bae0a5c06b8df5083a37cc02c825107f618bc6c684551c3a09d206bc013005a380c03f865b0cf619fc35c82451f421c0c0728df903ae17546e04059805a016203fc01304b20864009825902f237f202cc0130cb619ec1228266805b00b4020c259002500b624580130c7600646eb867d0cf6128c128802d0b9e36346fa82450b3600244dc90bd1a3609d439e90cf07761d9c6fc84790821004e076805900fe010424f801280b3403408f80ed00b2004e036867d0cfe0fec0a4867b0a0a154c0094059802601640204013808219f433f866100fe01b400980d701da05241fd8461093e149c1724149a07a080a076c0ed0081004e009807f008201b433e867b0cfe0afc71b842307ee127c1fd8e1a8027010433d867f00260fdc02080130cf619fc2828dfc802719f433f849f07f619ec0098df280ff035c67f815d029201fc668415d8cf619fc2e9411f8cf619fc67f81e119d5020e8648bcc80ff05bc675407ba192291a020c04100fe006433e867b00da035c2e7859b0106339c67f8cdb023e33cc20e8cf7090e16b42d98d0719be42f44dc8735199a48b486784a319f6115403d8ce2823f336c67f801919ce19f433f86b907f611bc22a832f051a3334134878f09321bf446b80d1217a0aac66f40838cfa19ec03f80d70b9e166c036811f090e057433e867b00fe035c2e7859b023e121c45b806d01ae19f433d807f0b9e166c08f85ad0b66020c211865f0d72085c6d7830b217a433c8c685e50dda0c12041c4870032379c71c8db9010626e439a8d2b245a433c48784a31c5e386422a807b1b9d047e03680190cfa19fc18b811f0385010606b8040857f19ec33f81e18aba43f206bc67b0cfe0bc2020c0d70586166c03f80190cfa19fc0368317008233fc0e1cde71c4a107c70c83fb08de34ac6fe89b9048636e2020c06d00fe006433e867f023e339c6778cf7052a01a420e8cf307f61184237845519f6333423c804101aa09dc0f081c321d6340a08fc06d003219f433d867f0d72108c2108e151bc20fec2378455051a349413b811f02a20afa18bccdb1b2e10846ce40d780fe121c03680d719b605766ce8423116e364a06bc2c30b6616b424380d702ba128a10bc01919ce108c6ee415d80da0b0c2cd80190cfa19fc0ae8ce71bda36942118ef51bba463423783c7069e1bb468b82171a71057622a82c30d7205741bf430b9b5e26e4690415d803201fc233806d219e243c0ae8daf0846337a0aec6b90cbe17942cd81d920b21cd48c6922d0dda0c146798cef1a0e33ec1de847d0866432433d867f0736131c2758cd1063a262c0ae8cd4860b19ec33f84231f6e387c27a84eb04cb0e6c63240d780320b0c2d685b30b3633fc6f38e0d1c7236e406b8ef513721cd446b8d2b245a433c48790ff1c5e386422a83bd08fa10c4132851121ae38da134c06d0cfe09a47fc42c38cfa436203fc24f060a37cc675867f11fe0b0c0368df5084201fc6fe430599d619ec33f806d084637f4178c55d0a090b0e33e865f0cb619ec79b40af883e01b2016c67d0cf611aa00cc02d015e006424391b484eb37cc2378d1a843319ec5e840af805a1c1c00f867b0cfe1ae412a864922022eb41bf80af043205442e98bce843319ec047d0c9058500b600c864922e6)) (q (ReplayFast.packedGroup 6 0x226142808900760d4403980570f3a0bf418082d3049a0b5c32881ed01320ec202dc30105fa016c0ef82c6857f00ec1a8412f833a0b84171888d055d022601d828500ae0b3415f812f03920a6404481ac825f0a14166812f00ae1e7402b819d060216fc1cd805b232e131417042cb9cca3e641ff8f94857f0eac165803b050a0afc06542d3858e0bf215fc05706de3fdc0ce82be8583015c3ce429b8f3a0a5a097c29b050a0b4c160834d025e059a1a6c34d05a609542fe82570b2643fc7559089015e42421a6ce1302d50b0605186ad0be2051214dc2c1050b157407d405780ae072401d81cb06da17340e4803b00ae072c1b685c506b61b5c142829b0f9a072401d805703960db42e2834c883b140c07d409b996209ea02bc15903961c4c0e4809b00ad10561a0831c88271ab4791872e8823416c06c440f85d2129a204c27f09b50eb68498ea502ae056c7cb433b80760eb419d8a5b067d10160d38ec50d16109430c827a880709fc139406d881201b21ffc42100d90f761ee806c87fb13ac03643f589c601b21f7c51109810fb6288844e87d7144422843e98a2244ca001c52900050f96295800287c714b400143e18876000a1efc44300050f66223800287af14ec0014195832a000a1e5c6af000503ce88f80f286d315fc1b4404ba2e2012a133c3cb04cd001e01d800681bb17ec06e408580ca02120f4c22703d107960f28be68427447c10943d398560e6a1e8ccad04f50f3e8f683a4845b14341c3418f845a063a1e3cac704f50f1669d827a811b0234157439fa0ca3f2c28a906885b313942a4807a858f0b6c16c82c683fb32bc0fe41ab86fa0bb41bc839f02fe0ac41c481aa87830e845ce432b87420caa167c86f1cfd044e1678113049e3b1a1dfcde504f5044e1df82bd02250efe1288ec687631e2473f40738daa17ec03980c2825314bc502812885cb1fa417243ad905a01b21d4c5c914b60e6a1d2c5bf04f509968648264873743246424079a19201e2175d0c905d5015e8648056853b432414e4089a1920222108d0c904210b7e86482de821f432408740bba19202ea02dd0c900b5029686480a4808f43240234077a19201da1c9d0c90c6d0e468648952871f43245824303a1920c0a1c6d0c907350e26864915286ff43241d84373a19228821b7d0c910210dae86484f886c3432461f4357a19232421aad0c916610d4e8648b7a86a3432455d434fa1922d7a1a5d0c9177d0d168648b12867f432450b433ba1922a7219ad0c918350cae8648b9a864b432453c4323a19229ba18ed0c914d10c5e8648aac8617432457f4305a1922c8a17fd0c9144d0bc686489fe85cb43245a142e3a1922da2170d0c913e50b468648b90858f432457642c3a1922dc215fd0c910890aee8648840856b43244f442b1a192265a157d0c913190ab686489da853343244bf4297a1922622146d0c90002315464242879072000a141c2d105c109fe25b8002837b1ac417680bc830b1ab405e8ee3030a297c0de8184841315e415a835482931ab40a4820884eb368c00141db80e6076a139c527000509b635f800280e701cc35a82cd050d01ce12882bd0d5e1ab41d4807304da0b348c242718bf21b54061426f805e46f2134c53117ba292a09dd15905da1ac409d857084cf13541a74219a10e420c28a8fd0842f02b41d38181088a154410382c71f02281a06cc217175e173406c421781b21714106ccb1034103668648bb08027004c06c420980260a62101c0130675080600982ac83ff004c1fe41fb80261e120fbc01322d10436009810c83c3004c48341dd80262bd20ebc0130759070e0098544837b004c1ef419b802643320c5c01315e10626009916a830f004c4da416b802643720afc013110d05260098e22828f004c141414580263462089c01312450406009876a81af004c87140c380261aea05ec0130cf1015e55d81011379008e176803c8017348c138836a8007000c005401b924212a2001c003172e026c2e28273004632c463840038006071400d8b9700da17144a78d6103f5006e00181c900062e5c00d80fb038a141a00dc013172e1b44001801b15ea304200dcb970006061c6088e4f0b9617142e680c3229231ac02b8b811952329400d8a3c80af026c05e805701ae3ee459b8a3919462df416c885881af31b46f281f31451030e001866f1ada14fc05190d50dd6044c37d4057817a015c53040bd972e002c061803b0b8a172c05e8c9d15822df406b81ff192d035e0058b970b8a02f42e68ca50b96327407d84e102d6153c64a40bd972e002c2e680fb09c2000c05e81c90a9e326205ec00b172e172c368803b155e31ac7348a8f06fa03ac514400b974a02f401d800b028e2afa005c03b017a2e5c2e68ac30016182c0a2400b817a2e5c0a2868b03ee02f40058a61172e173456183491cd22e5c34980bd06fa0e044478a6c80af275455b886314d9002e01d80bd01ae2b0c005845913a9002e01d80bd01ae2b0c1c1868d029200ec05e800b14da035c561826f0d1a1744229873080170c4c1ce800b00ae057c33a87a70c0a3d820afc5f506ea281c17482af0561015e01d80bd01ae2b0c22f8ab68017062417982f5000602f406b803b15860e0c3468313073a057c02b8ab7037a002a0c4c003015a02f406b803b15860c4c1ce8057156e281c163818082bf) (q (ReplayFast.packedGroup 6 0x1594009807b07220c0c2c5407b81d609ec1cd80c7151e430c1924013800201ec075800103ba1b6424d800101d6077436c8019004e1ac407c858100263a4207cc0190002009c084836901d607740b186d900fe0e1c07c850d0ce604cc11e410980020064104802681d737bc1aa839b018e470415f40e5838a1c4a03dc16300f5007e5588d67062d000600c81c90002039400f81c300dd02f61f780bc800303ac01d80190736062408e8001018e082408480190002082413d8a8f018d0476358816b064a0e6c52d80c6821b0a842f584911e9104261e380f681d7007c0e181c9003201be10880d8803f0e6c00c806f09c204340ca80eb023a19dc173800307c6042400f91c9038e3e3a08ec19506f1043619a839b1cfe031c15f81f305f6195c16b8d6481d709fc13683e309b20f5c74940e58d6e00642f9828c818f006409840a580320bdc2618071095a02b419f899f21e202940e384e48133158c32681a68123006435882ff00760c5c0638c3d013209ec048816b173a03941cd81f30ec20c141768dfb003241b417f40e5874a026600c82ff018e30f4358868b0c1602640b58a951739031e00c82ff00760c5c03881890b92003c1cd8531018e2a444bd40918032009c2bc8071001e14c400c8027012210942f286050d8a1b2c7c6868d06fa05fc77e8304812301c400785310121026600780710a623ed203dc09900f200640af80930db217241cd807b0032057c36c85c9073602640498071018e039429882d881cb0064013815f0db2006403f85c9073601c423a8713023a12b420286730ac614dc124813906a9031e00c807105fe25ec16b865104f20dea04cc15f01260064038817f01321b642e4839b00f6031c17f897b0a622a32063c09d00e101ee03d800f015b07cc08a8102813305fc0388099001e02761b990e08133061c0bf8071045a01c42988019004e37bc0bf8099060a1a34362851d0c0a182c21283c481332b2c038c19500e1024e01d8ab1062e024c0bf8ebd0329024e038803b156214c4541854880f3024c00c86b1018612145de839d004e01e4152807103460d8c1d781c5028a0ecc1bd814b0cea179430f849704620dcc7cd905f20fa3f6449c80e1052a45f2049c019004e01e403f80d081230dfc28c407f8d622cb40b5879f0442009a038c6b100e2024c06380c9165a03ac0b5854080e31ac4061807111ba156400140718032009c03c80d107b203ac1f1849700e101e61bc83770cea431a03ac2f1151e0c9201cc24d01ee0e443b0401980720df400c81c9009b0e8406c40399bd600640e4807f0d62043401c8195009a0d5c03c8e7f0c1201d41cd84ab154e036425984b50cae0d540b88383234a39a44d5831906a205ec0fa876080f300640e486b1021a00e46f58d4100f20d544c98350809b00640e4807f0072064459686b1021a01d41cd8375004a19dc16b867505da193c5838e7f1dc601e402689e510ae46d40d9407f86ea00e40ca801903920bb403f84ad173a1fa4182407f80ea0b9c1a8803905da0b5c0ca817f073601fc73f856705f6432c0f6912f04920d1203fc01905ce0d4416b803903921ac4086917b00f317d459681bb074d00e601c837680b30d5c06c845f06a900e600c81c900b200e466b82e91a3d016600c81c9165a01d41cd88dd00b210dc04c8079012239fc03f80e506690246596885122dd01fe00c88dd00b22a9c0e48b2d086e01d404c807900761c4c01c85d100fe43bc1bc82ed06360ba419a83ed08560eb413e821880ff1ac400c88dd00b22a9c0e4803b036e136c3f6855f02be051c140837919b20c6c46f4079823209ba02cc0190d6201fc1be8019039201641e0801900ea07241cd83e70655016666b801903922cb403a839b06f20ba433a877f0f4e0b3a01cc3770032072401c881500f100e604c80198032024430081dd00b21b641da833d0071024608984a880f339fc0ca83790cee19ac33a82ed07c6109485a81ad0ed23adc15585bb04f5006608983570c5e00640ee812f0db1006603a839b003239fc3048079221a324a03cc1f11cfd006631780190bea0de4110837700f219d4176837d058a054c04e4019a07e044c0ef81f903ba1b6408981df03f202b430086b1003200940eb8288803301d41cd817f0226077c73f81f9012207ec00c822d8a62438461e41fb838a08b20fcce7f06ae07c672c833483bf05fc0ef817f06fa09a20efc647084a1472097c0ad03ba18041da82888073065401c826b01a20f8407540758b7e04bc2e486591cfe01d413d81671fc60cd20d6c3791bee0dda097c5c9138e1ac40978a010ab21b62097c19501d60a1c00180930ce60f542ff81f1061214cc2cc40eb832a0f9206ec0e91ee1016602c86d5165a02b406e8c22813b0b941a540998d6201fe30080d680b7072c02bc057050a01fc0e4809900b606b404e80571bde04ba02dc28500760d44142807f01d60b0402d40eb850a03ac0e4803b00fe1c4c02b8341000e077c0b380a31eda381412041df9bde00ec02b8301033a0b842df829c80b7015c02d40eb8dae07ec07541ad850a0afa075c28500760d440fc828500fe072404c8057013b1e740d682b5013a0d1204cc28500760a6402b8099055e37bc14d409980ae0672044cbb7057901fe14286d7011207e4075838b06fa00ec1a8807300ae067417e82eb00fd) (ReplayFast.packedGroup 6 0x17dc138838f0735008e00380010682002c00a801105a500560038001007600541ac8134802b00ec0008007004600040038359002a00041ab800b0a1203346a3827080470d641b6401580020d5c03980b50076001c1a88359007600041ab807300160db402380cd1c520b7a005c00700f60002003c3570b86002c13d83d3000d002e2e48356800f00041ab80070e26072c00083570b920e6c01d800b062e01cc17f81f307ee1414800400b802a0fdc005401586ae0004003807080170d5c2e48049073500060008357006a008c17882bf00160ac45ce8015234e2b3c72e83db060e0e6a011c2bf05ee002c01a838900020674011834e806b002c15f8039006a00b40254035801600e415f80351cba0182026ca59073500e615f81ed00720134029c39b03e604c2026c00b002a0afc0f6803905ee02e41ed806f00ed00e615f8015001600b42fa808d057e00d408380151b760f6c05c804c806b00d40008038809304541b8401581b20004005805300aa0afc73f80750c12041c180807907020e1415d9019234e03f416e840b0caa01242ec83bd0dca00548c987471c4e19446ac88ab0d8901e63638651203101d673f82af021e0e0471581110f921b2c0bf842500f10186861812280ab000401190c30261014e73f8001071a00d40118b9d152a0bfa01cc02321860bfa01ac2c3147e2e72005c039018e0d4c51f8039018e00040058b9d05e20d3c01d832510061c4c01a8203038e1b6201cc0d92186002e000818d0002020c61e800b05a202ec1d0400b80220244047400180760d4406c80390002325c16d800b026100e6029803906a5014e0298361234e0982000c00100a6015403a802d00c22dd203ac15d01b101862e483f506e20e6a02ac02d00c20362000c0d90076000418b805505fe00b4030c15d05850156000803b062e17241cd805322cd000601d835101b228fc2e4839b00a60184000807500aa0b8203ac5c907361b4c10182ce80ab172402a406180a600ec8d38103055e07cc016807680ab459c1cd405380aa014c5ce40598b9201d202ac05300aa00ec17f83a9062d01560168053147e0b0a029c5c9009b04541cd404b992e01841804011802200640134043816e062a020d08f1fa61454845403f8a9e037a01ec03d005a01cc1ab403d805a392401accf51cfd00b60898023805a00d40c083a7048e00b401a8181004626641d385f5044200f40f38233184100f60168035074e008c1768379003203bc103803e806b00b40118deb0bea006404a803d006a448c02080ab03fa3a6415981aa808300b401182ed06f237ac2fa82210b3e0c3c8ea403f85da0de44cc85f5044214dc1178c3b0086052201ac2ed06f226642fa822101d2125402980350a6e010461d8695030900f601182ed06f20d1c04f4023807e0064011802d0bea08841cd803d0f123a640f680550aa23e0415c83be807b00fc17c803c807f00f401682a7030100f600c802d06ea0bd4609864709220ddc2fa804b1ee2439c1ef8e98805b0164176837506fa0132011c2bf007a00b401183cf1cfd00b60118e7f05ee172403f808a80470bdc2e48213004600b201ec5c905ee00fc73f802d05da04ec1e8402d86a20164109803d0cd600b202cc0591cfd022e61e8b9d08be0c1203fc01906a201fc083879d05fa093418580a7011639fa048c10507fa38a203fc2970fd20ac203dc35900ad01e629783e480eb10a41cd407183961c4a008c0010be20042030c2af020e0b0a016c573030a117408d40118d6200b40b580710022024403c817f013900b600080610ae600b40388011012201d4185868d034e0d2c01d8325117a023a03ac039005a01d43f4824c80eb0004063806f8b7e0f1a030c6b10032009c0b58e7f007200b402c40398b920002016c019000217246f7806e8023006403f8001007207b4030802d0b320fe403a801103222c7c01a40118002006403f803903da3d4c01685990b9201d403083f91f0200ec03886b123920dec85981190ea607fc13e871321de0434412869506520c8413d80a307260b2c0ab801080eb000401c81ed00c2006403f802d0b320fe47c08f5300e21ac403a91c906f60464086802702d63b5a03ac6b10032000401c81ed00c201fc016859907f23d4c0388191021a009c0b580351f0207a40f5402d8cea00b201cc03b0d6200e40b5807902fe01c41b98a7b06a100e607a80010b921b64009c6b101ad0006063839b000200e403a80710076004c03d809314b62ac2049c12b124e0dcc095851b02fe14cc89284de80f70e6c0f990f71561004e00c803b00ea01c40008027018e0e6c04880ad002602642c581f30125004e03a80910076004c1cd80a5071d01d600c80eb000201d4013403981d600640008027007201d62f7806e807303ac000807106e600e4327841106a900e600c8001004e00e40388373023e063c1be8204807300e40f683bf073500e613d800100260064013839b007600e42f7807100f601d404884ad0d1637a40568ebd05ae0ada056c0010736031c0568ab080f700bc0198581021901d61cd80c701d62cb41a890c512d100e6075800100f600e457182f301ed00e6063839b003203ac01d8001004e09ec03a906f01ee00cc09f89e106fa41b401c40f7803203ac01d827b018e0e6c03d90c500ea430c4b480f680f700ec00c839b04f6)))) (q (q (ReplayFast.packedGroup 6 0x76402281c1010a01b40d04069808e00bc01980010cd2071c2a3800d21d605447ca908f038201a4128808102da09147fe840d1ed200240ec804501b6327c042872107721c6c200836b098e4202034d08f008e003401d817d1d460cc48408029018a25e484584030a2a3dc47e94033838e029c06c802900623a8c19890808063124c1ff8ea0805f071c00690eb008e425c8468031005e029c06c8029002100be03480151f3207040d0806d005d00c600690eb212e011c01d90ef002200a406289792126100c28a8f711fad00be7cc815102fa3dac128824501b6299c80080090e320764022825280570ccc19682ed0121008e00684a70946027c03e86690cca008c26c846d01ad008e00684a7013e128c00a8419004600ac0448047002a00340af81f703c211b414190892122124c84c402b83c2028a011c02b001a129c076814d002a1064047802304a21fb412b80e91186026451f89ea8047023c02380150076008c46c808680570034253809f00fa199410e80d6804708ec0638034803f009c56c83c90bc90076076803b0112105c0188905022d004e023802f0056004c068800d003d004e009802f019e003404e84a28027027c02391b7006600bc015801d007601f40068015049e01c40268255048604dc20b801f019a004c7c0825f016201ac251821d03ee118c402802306fa05545248e69149903360198015082e027c03e804d011e096402391b7010d027604e86670cd6005402380cd013e00cc20b801f0056034406c822501ce07dc0f08b8306f209440e380df0476008a073c047013e02ac8db801d011e03a40cf8038819b011c00f84a6810f03a401c401f890e033c00e91b7003e12a404f81c7015643540458039004a03a200fd1b7090a033c019802b003a12645fd8087004e024400f809b009a089c4e9401f802a007401d91b717f6021c04c81a1003e153c57081e512c60fd44fa40878be6039c04340bb817604540664007800e103a079c007042d0006111800081df001c48a40ed82ea0002075c00705d103a6003812481cb001c0e940e3800e0b5206fc0071a2103663cc8000819b001c57340c7800e038a05dc0070e6d02e60038d04816f001c66440b5800e2cb2056c9cb000102ae43c8000814f001c87d40a58d4e000204fc6cf00010276351800081371a4c0004099800e036204ac0071739024e0038b988123001c1cb408f800e0e52046c0071785022e00383988113001c0e64083800e24b203fc6a9000101f6355800080f7001c4fe40798d4a000203bc501000101d627e800080e714c463a407186be0002037c00703a9018614181150469016e12280088083033c244804080b3436c7d940578002173402c8ab880ab001c0e8404f86ce0002007c00f009201361a48000801f0004026800f009215740ba404d800e00345ce804f187901260038b9d0fd22c52003c001000e016c0248291001d012600085cb00020034026804900b2015402b8c83022a21bc3788c8c80b3005410640579906465c5194055800e01244dd8107187900b601683e480a7045440b404d800207240e2800701d9012e7618ebf0a2a39e2024c0010076001c024841d15622a7c0c981a88093000400380fb00ae141a023c5cb0001001e00080fb000e14040ac81ce80834644201403d9ee20bba00dc1dd0035001e00086d101f614040ac85cd000e086c86a91dd16060774254400780021b4407d86a90b9a01046aa85c5007a05648748007008e01247d084a9094e11c40ee84631e2a0edc11f824b041606bc016c02d0431012600081590eb9011e00080fb0d521734020850102b21d7416440078002056401e800704e90106000803d01f61404337808909b900f600080fb0a0200f46ea86a9043e0af201ec00102b219040da4039807200f47578331214900f624980af1d6500e684f8ead07fe427201ace9f20f60ffc198907921b641da016c2ef015e0102011c95b19ea256200fcb2708a631ea00cc817034100562e28000801b1734000400b800205640e64001801616fc000800b0b920034016809b0259003600682110b92002e0058001005a003451f8352801b0364000c05b0001001e13f81af04da3b041f14001800e12a400085bf001900467539085015e4232006c0010016082401d82cd073600340f6841a80170e6c098803b14b60d42003c5c30003000400581db0262001c2e4800a800f00ec003805b001609ec73f839b00021a2c30886c516ce04a41a9400b800e059c02d8e7f04f6002c2b5800106e614bc03e84028017001c0b386bd04f5001e00585f1000d002e000800b0d5a3dda005c0010016016c008850d0216173a008c00b000203cc2e7400b801609ec6588356801717241cd827b0aca00040ed833a800f17bc2e7400180760d44003800100160d8413081071cc200f2003c35300020b6c1b0901904c10006005801906a645b40008011038a001c317871310060994318401180163924000400b801616fc04d80068017014c026400780020d5c039800b002a0044003801f05fe0164161401f800e007c00a8001020a0392003c007000200ec20a800b002a004401d832300020d5c03980350559007e1ab803b001600540088007000201cc01182ad0646007c1a1831d006b218c1008e7e803f00ec1ab800b00462ac418b80010e26007c7a184cf0796) (ReplayFast.packedGroup 6 0x42b428a8fda80470dac3b9871700460ffc8538f9f193e3dba011ceb51cce327c72b401f802a0164007801e804302643f48b26803f43bc01c40018002087a001c0050006182c0068b2e8007000c01d860b001a2ae2001c7e9003e168400884ab0006007c305811500460ff40104023899e0414010c007001a020a00fc60b001a011c641400182ee000200ec259000100660528000802f093c000401180fe0002007d0ef001e0fcc1f880110d5a0f2c1f580be8023003c00080a50b26030a007c001001e43bc26a816f08c211b405c80df07c61cbc05280c2801f0004877803b09aa056c0b78015186a1edc13181a3035e0f8c059841300de035c00c824f0c823474251828b08ee004c000804d0116004400780171c7e0a8c2a38abd003a3a14745805d1ce50076151804b1a662af400e8e63073e3a7418a8a3a803b03542ad82390ece1be4203913d1d05005e74b8e811d623a2472384731cd90046008801d002e14547d7907120723cfc85580d50785005e7e18fe11f9e3ef400b8f00803b404c7d89073215a3d04239903a8023008c85c400f87fe003c00f90331e723ea4851801d201d003e1ff800f1dfe3eec7bc82770021007e28a8fad202240dc79e90a7003b03840ab83150181006612a80008027090c000401182ae188a007ce7507fe3f32003c0710001001602680018002157400a800100de001403c8021001a05447d084a9000e0044009800e802312a422a803701a633c43778d0f0142068c072400f9e4e02bc7944007800201e401081b50185001600690e9000201bc0038165001a0014245883e800b00140068c9b0452017a003c00704a2001c0378ea91d56011c1258e8f001e05940004007800201bc003823f02ca0042009c47101850046002809b184219b419681bd22f1001e002800100de054418980071d56418484d900502d205cc7ce8f6d027a1c7c8ae829300b5001e0238005000e3aa412d8e8f001e0c9c3618e9e801f0034000806f00ee0544732800f1d4201842e88339000a3a840e0806509060c4c75184a9077611540a08719235a48b445f84331c82433c752400f83820194241800506260fec0a091ad117e11bc720400780de05e40004005808e001400a800f001a068404c801119062ca430583832352001c02f907e8023014c0d0400f8092000403b800500dd00260cc81a0800b15740004003812a0e8c26d4001808e00940068001000603b400a80ab0d6e033c0028009001e46dc0f180e50d66026c06490eb090a0044009801905da03cc08085830179006602380250006026c00680ab0d6e1acc00080ed01ca033c0028009001e43ac2428011002611bc0f1806f01220fa40db815b193608fc144401384e619dc021401180120034000800301da011c00a80ab0d6e033c002800f08de121424590eb004a46dc1ed803b01c639ec0088273095617a4093835d007e29044798a4c80230004067800d000603b4002801501561adc004800f07b6006400180ed001a011c01290eb18ea07940399096801f039410a90eb090a121c07f80a9112600b2004c00301da003425440058136091405b802a800700040678015001a017c00183db0002001407280eb004a011c00a800d090a121c2548bfb001e018401380090176124c854400f862212a2004c061004e02ec8574003800203ac006800321d6122c54d4003800600040678015008e00948db8231001203ac245848718de0682001c047004a078c0a780470002032401280eb000a01bc072800d21d6122c24383fb08da003c0678015236e08c4004815102fa0b2c0d78267062a262c5978b27150e000a007c3fb236e020418f8337079a007c0744005800203ac0028001004a011c00690eb091612641fd8a9a800b0004075800d000a124c875848b090e00ba002c001019e0054012800f0112004c1188009029a027c03e866b01d6011c23b907b1f322c2c05d829f037e0dec01e81b11ed63cac3e58ea704ae0944002400f800203ac01280470076071c018801102fa00d412882450012007483d8f6b1f3240045858067001e0f740cb401d8002124c24380688023071c0128047002a05840a7801d005200cc00840358062054400080eb02fa09441228009006a3e4c7fd907703b203c201ac001004a011c24c83fa806300ec0238025006243bc04f807d0cd619a400080eb002a00340e3801d007243ac24280e904e603741bc403183c623640e38978804b00040068025015603b435b806f01ca01146af80ad0ce603242458485095217940a1823708de089c8d884bb09720d94013402580020054075859d004a00d40748031008a013c02081ee808b01bc09080e4808300042ce803101d6011c027866b007a00a409083791ee2010201ec0df06f500c626d817d0cd2013c0374025800203ac064804721de095c128805109b6137c45a8669009e039401282a90eee46c2017d08f21221b0c83c4023834a14547ef40018046011c00a800d0076129c87584a3038e1064017803300d20ffc000817d006200a40628979007a100a000c069008e00bc01980010cce19a40e3800d21d6054400a825102da095c122840d00120114014846d018a11bc197822b04e6032c7b8828f061a01ac796905f1e9e26e4801406b88fe06842d18f6d20c23e7479780db01aa0972022c4931ece3fec7c9908701b6)) (q (ReplayFast.packedGroup 3 0x342b28003012a202c049400380063d82004ccb1001a0022005c00d00ae002c1fe800900160ff40238005000e014c0778e688013001400380091231002e000800d0032011c002859b012a32c462c8b212382289410182351ec100263f480828003002405a80008013001c00480550002002400c801a8013004400b8013001206e4003800a8013004400a8059001e0054003800d0012000400c80f50022137c0038005222a0054006801d08da128c075820f013206841c18cb1165d000600280010a8e001c037400181d2023c0108015098601d42ce80590aae007c20484df09b6025c58180250002083c0114025a156) (q (ReplayFast.packedGroup 2 0xc08a80090306245a004c7e9013100060008b1c80070004023800500ae004400c800d003a002c3738cb100062d245908565022a202c4b98b110336279a001ccb10022007400586e7001a006402380570012000c04691c1033601ea004c00100ae0024658800b001a011c0078c5900c6309a007c0011962) (ReplayFast.packedGroup 1 0x76011c00a80070006026400287e90001001e002800700ae000c0048957117a2d12004c00700ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34455 : (runProg 6 (evenMask 217) (s34455,get4 s34455 0) p34455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4275,(R Z7527 u28 28),(R u1 Z5 1)⟩,⟨Z897,(R Z5248 u100 100),Z897,Z897⟩,⟨(R Z1762 u100 100),(R Z5699 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2818 126),(R Z6560 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u84 Z181 84),Z4567,(R Z7741 u28 28),(R u84 Z181 84)⟩,⟨Z1118,(R Z5355 u100 100),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R (R Z5803 u43 43) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6800,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z452,(R Z4787 u100 100),Z452,Z452⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5445 u43 43) u100 100) u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2284,Z6016,Z2284,Z2284⟩,⟨Z3378,Z6928,Z3378,Z3378⟩⟩,⟨⟨Z602,Z4956,Z602,Z602⟩,⟨(R u63 Z1557 63),Z5563,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2551 121),Z6272,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3820,Z7208,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4348,(R Z7590 u28 28),(R u65 Z24 65)⟩,⟨(R Z942 u20 20),Z5272,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨Z2864,Z6628,Z2864,Z2864⟩⟩,⟨⟨Z269,(R (R Z4610 u43 43) u107 107),Z7775,Z269⟩,⟨(R u7 Z1148 7),Z5374,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z5826,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6840 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z479,(R (R Z4817 u43 43) u107 107),Z479,Z479⟩,⟨Z1374,Z5470,Z1374,Z1374⟩,⟨Z2332,Z6070,Z2332,Z2332⟩,⟨Z3430,Z6983,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u79 79),Z5010,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5610,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2631,Z6400,Z2631,Z2631⟩,⟨Z4010,Z7261,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4413,(R Z7636 u85 85),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),Z5292,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1903,Z5762,Z1903,Z1903⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z6721 u28 28),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4651,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),Z5392,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u107 107),Z5858,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 Z3230 63),Z6865,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4869 u43 43) u107 107),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1425 84),Z5491,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6142,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3519,Z7031,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),Z5038,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5639,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2697 116),(R (R Z6454 u28 28) u85 85),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4071,(R Z7322 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4519 u43 43) u107 107),(R Z7696 u28 28),Z88⟩,⟨Z1030,Z5319,Z1030,Z1030⟩,⟨(R u104 Z1951 104),Z5781,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2952 121),Z6748,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4715,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5421,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z577 80),Z4901,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1443,(R (R (R Z5523 u43 43) u100 100) u107 107),Z1443,Z1443⟩,⟨(R u104 (R u80 Z2500 80) 104),Z6206,(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,⟨Z3645,Z7119,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z830 1),Z5215,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1723,(R Z5670 u100 100),Z1723,Z1723⟩,⟨Z2746,Z6506,Z2746,Z2746⟩,⟨(R Z4206 u100 100),Z7394,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4299,Z7535,(R u1 Z11 1)⟩,⟨(R u84 Z903 84),(R Z5253 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1768,Z5709,Z1768,Z1768⟩,⟨(R u63 Z2827 63),Z6576,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4590 u43 43) u107 107),(R Z7747 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5359 u100 100),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5808 u43 43) u107 107),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3022 57),Z6812,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z460,Z4796,Z460,Z460⟩,⟨(R Z1336 u94 94),(R Z5452 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2291 u107 107),Z6028,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3386,(R Z6959 u85 85),Z3386,Z3386⟩⟩,⟨⟨Z620,Z4964,Z620,Z620⟩,⟨Z1574,Z5577,Z1574,Z1574⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6356 u85 85),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3854,Z7223,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,(R Z7596 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R (R Z5277 u43 43) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1876,Z5741,Z1876,Z1876⟩,⟨(R Z2875 u127 127),Z6642,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z291,Z4623,Z7781,Z291⟩,⟨(R u71 Z1165 71),Z5378,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z5832,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R u116 Z3117 116),(R Z6845 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z483,Z4830,Z483,Z483⟩,⟨Z1385,(R (R Z5475 u43 43) u107 107),Z1385,Z1385⟩,⟨(R Z2344 u110 110),Z6080,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3446,(R Z6994 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5016,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1638 80),(R (R Z5619 u43 43) u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2642 116),(R Z6410 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R (R Z4016 u43 43) u107 107),Z7272,(R (R Z4016 u43 43) u107 107),(R (R Z4016 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4434 u43 43) u107 107),(R (R Z7648 u28 28) u85 85),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),Z5298,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,Z5766,Z1914,Z1914⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6727,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4666,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,Z5399,Z1212,Z1212⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5866,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6884,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z4873 u43 43) u107 107),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u84 Z1429 84),Z5496,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6160,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3545,Z7044,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z800 80),Z5048,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1692 65),Z5645,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6464 u85 85),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z4084,(R Z7334 u85 85),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4528,Z7702,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5325,Z1046,Z1046⟩,⟨Z1957,(R (R Z5789 u43 43) u107 107),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6756,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4724,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5426,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2256,Z5988,Z2256,Z2256⟩,⟨Z3325,(R Z6905 u85 85),Z3325,Z3325⟩⟩,⟨⟨Z581,Z4931,Z581,Z581⟩,⟨Z1464,Z5540,Z1464,Z1464⟩,⟨(R u57 Z2515 57),Z6220,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,(R Z7130 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),Z5220,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R (R (R Z5675 u43 43) u100 100) u107 107),Z1734,Z1734⟩,⟨(R Z2769 u85 85),Z6520,(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨(R (R Z4220 u43 43) u107 107),(R (R Z7502 u28 28) u85 85),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4308,Z7549,(R u1 Z16 1)⟩,⟨Z907,(R (R Z5259 u43 43) u107 107),Z907,Z907⟩,⟨(R Z1791 u43 43),(R (R Z5717 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2836 63),Z6592,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4595 u43 43) u107 107),(R Z7753 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5364 u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R (R Z5814 u43 43) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z6830,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z467,Z4803,Z467,Z467⟩,⟨(R Z1340 u94 94),Z5461,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨Z3413,(R (R Z6972 u28 28) u85 85),Z3413,Z3413⟩⟩,⟨⟨Z631,Z4983,Z631,Z631⟩,⟨Z1590,Z5584,Z1590,Z1590⟩,⟨(R u116 Z2590 116),Z6368,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3966,(R Z7248 u28 28),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4391,Z7608,(R u65 Z32 65)⟩,⟨Z969,(R (R Z5281 u43 43) u107 107),Z969,Z969⟩,⟨Z1893,Z5750,Z1893,Z1893⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),Z6660,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z295 u72 72),Z4632,Z7795,(R Z295 u72 72)⟩,⟨(R Z1177 u85 85),(R (R Z5383 u43 43) u107 107),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u57 Z2093 57),Z5841,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6850,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z487,(R Z4845 u100 100),Z487,Z487⟩,⟨Z1390,(R (R Z5479 u43 43) u107 107),Z1390,Z1390⟩,⟨(R u63 Z2404 63),Z6104,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3491,Z7001,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5021 u43 43) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1649 80),(R (R Z5623 u43 43) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2647 116),Z6420,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4040,Z7287,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4446,(R Z7654 u85 85),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5303,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1922,Z5771,Z1922,Z1922⟩,⟨(R u57 Z2941 57),Z6735,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4686,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1223,Z5404,Z1223,Z1223⟩,⟨Z2164,Z5958,Z2164,Z2164⟩,⟨(R u126 Z3303 126),(R Z6889 u85 85),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z546,Z4881,Z546,Z546⟩,⟨Z1433,Z5506,Z1433,Z1433⟩,⟨(R u104 Z2485 104),Z6184,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3608,(R Z7083 u85 85),Z3608,Z3608⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5197,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u65 Z1700 65),(R Z5656 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,(R Z6480 u85 85),Z2719,Z2719⟩,⟨Z4092,(R Z7354 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4543,Z7719,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5340 u100 100),Z1077,Z1077⟩,⟨(R u104 Z1966 104),(R (R Z5793 u43 43) u107 107),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2960 121),Z6761,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4743,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5432,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,Z5996,Z2260,Z2260⟩,⟨Z3353,Z6913,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z585 80),Z4941,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5549,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),Z6244,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,Z7141,Z3670,Z3670⟩⟩,⟨⟨Z873,Z5231,Z873,Z873⟩,⟨Z1746,(R Z5680 u100 100),Z1746,Z1746⟩,⟨(R u126 Z2803 126),(R Z6536 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z4240,(R Z7509 u85 85),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4334 u43 43) u107 107),(R Z7572 u85 85),(R u65 Z20 65)⟩,⟨Z915,(R (R Z5268 u43 43) u107 107),Z915,Z915⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5722 u43 43) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2852,Z6614,Z2852,Z2852⟩⟩,⟨⟨Z265,(R (R Z4602 u43 43) u107 107),(R Z7765 u28 28),Z265⟩,⟨(R u7 Z1141 7),Z5369,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2058 104),Z5820,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3071,Z6835,Z3071,Z3071⟩⟩,⟨⟨Z473,Z4810,Z473,Z473⟩,⟨(R (R Z1363 u28 28) u155 155),Z5466,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6060,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3424,(R Z6978 u85 85),Z3424,Z3424⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4993 u43 43) u100 100) u107 107),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5605,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2611,Z6376,Z2611,Z2611⟩,⟨Z3986,(R Z7253 u28 28),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4405,Z7619,(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5287,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1898,(R (R Z5756 u43 43) u107 107),Z1898,Z1898⟩,⟨(R u116 Z2909 116),Z6698,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4639,Z7819,(R u7 Z302 7)⟩,⟨Z1196,(R (R Z5387 u43 43) u107 107),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z5853,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z6856,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z491,Z4864,Z491,Z491⟩,⟨Z1421,Z5484,Z1421,Z1421⟩,⟨(R Z2423 u43 43),Z6126,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,Z7016,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5025 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5629,Z1659,Z1659⟩,⟨Z2658,Z6434,Z2658,Z2658⟩,⟨Z4059,(R Z7310 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4480 u43 43) u100 100) u107 107),(R Z7669 u85 85),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5315 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5776,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6740,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z387,Z4695,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5413,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u110 110),Z5968,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3315 u127 127),Z6893,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z561,Z4890,Z561,Z561⟩,⟨(R u84 Z1437 84),Z5515,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u80 Z2490 80),(R Z6196 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3639,(R Z7097 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u1 Z814 1),Z5204,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1706,Z1706⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6496 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4114,(R Z7359 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4556 u43 43) u107 107),(R Z7734 u28 28),Z163⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5350,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R (R Z5798 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6772,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,(R (R Z4775 u43 43) u107 107),Z436,Z436⟩,⟨Z1296,Z5437,Z1296,Z1296⟩,⟨(R Z2265 u43 43),Z6004,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z590 80),Z4947,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5554 u43 43) u107 107),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2544 121),Z6260,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3752,Z7181,Z3752,Z3752⟩⟩,⟨⟨(R Z887 u20 20),Z5241,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,(R Z5690 u100 100),Z1758,Z1758⟩,⟨(R u126 Z2812 126),(R Z6546 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4256,Z7518,Z4256,Z4256⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4276,(R Z7528 u28 28),(R u1 Z6 1)⟩,⟨Z899,(R (R (R Z5249 u43 43) u100 100) u107 107),Z899,Z899⟩,⟨Z1763,(R Z5702 u100 100),Z1763,Z1763⟩,⟨Z2821,(R Z6566 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4568,(R Z7742 u28 28),(R (R Z189 u72 72) u100 100)⟩,⟨Z1121,(R Z5356 u100 100),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R (R Z5804 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6805,Z3018,Z3018⟩⟩,⟨⟨Z453,(R (R Z4790 u43 43) u107 107),Z453,Z453⟩,⟨Z1317,(R Z5446 u100 100),Z1317,Z1317⟩,⟨Z2287,Z6018,Z2287,Z2287⟩,⟨Z3382,(R Z6949 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z609,(R (R Z4957 u43 43) u107 107),Z609,Z609⟩,⟨(R u63 Z1560 63),Z5568,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2556,Z6284,Z2556,Z2556⟩,⟨Z3821,Z7211,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4354,(R Z7591 u28 28),(R u65 Z25 65)⟩,⟨Z943,Z5273,Z943,Z943⟩,⟨Z1833,Z5738,Z1833,Z1833⟩,⟨(R Z2872 u127 127),Z6632,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z270,(R (R Z4614 u43 43) u107 107),Z7776,Z270⟩,⟨(R u7 Z1149 7),Z5375,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z5828,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R u116 Z3106 116),(R Z6841 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z480,Z4822,Z480,Z480⟩,⟨Z1378,Z5471,Z1378,Z1378⟩,⟨Z2336,Z6072,Z2336,Z2336⟩,⟨Z3441,Z6985,Z3441,Z3441⟩⟩,⟨⟨Z652,(R (R Z5012 u43 43) u107 107),Z652,Z652⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5615,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2632,(R Z6404 u85 85),Z2632,Z2632⟩,⟨Z4011,Z7262,Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4415,(R Z7639 u85 85),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5294,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1905,Z5763,Z1905,Z1905⟩,⟨(R u104 Z2920 104),Z6723,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z315 7),Z4660,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),Z5394,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2136,Z5860,Z2136,Z2136⟩,⟨(R u63 Z3231 63),Z6866,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4870 u43 43) u107 107),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1426,Z5492,Z1426,Z1426⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6144,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3521,Z7037,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),Z5042,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1677 1),Z5640,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6456 u28 28) u85 85),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4079,Z7328,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4520 u43 43) u107 107),Z7697,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5320,Z1032,Z1032⟩,⟨(R u104 Z1953 104),Z5783,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2953 121),Z6753,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4716,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),(R (R Z5422 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2253,(R Z5982 u85 85),Z2253,Z2253⟩,⟨Z3322,Z6900,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z578 80),Z4921,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1447,(R Z5527 u100 100),Z1447,Z1447⟩,⟨Z2507,Z6208,Z2507,Z2507⟩,⟨Z3647,Z7120,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),Z5217,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1724,Z1724⟩,⟨Z2748,Z6508,Z2748,Z2748⟩,⟨Z4211,(R Z7489 u85 85),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4300,Z7538,(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R Z5254 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z5712,Z1771,Z1771⟩,⟨(R u63 Z2830 63),Z6580,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4591 u43 43) u107 107),(R Z7748 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5360 u100 100),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5809 u43 43) u107 107),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6815,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z461,Z4797,Z461,Z461⟩,⟨(R Z1337 u94 94),(R (R Z5455 u43 43) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6030,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3388,(R Z6961 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z621,Z4969,Z621,Z621⟩,⟨Z1580,Z5578,Z1580,Z1580⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6360,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3866,(R Z7227 u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4387 u43 43) u107 107),Z7597,(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R (R Z5278 u43 43) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,Z5743,Z1879,Z1879⟩,⟨(R Z2876 u127 127),Z6644,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z292,Z4624,Z7783,Z292⟩,⟨(R u71 Z1172 71),Z5379,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨Z3120,(R Z6847 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z484,Z4832,Z484,Z484⟩,⟨Z1386,(R (R Z5476 u43 43) u107 107),Z1386,Z1386⟩,⟨(R Z2345 u110 110),Z6086,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3447,(R Z6997 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5017,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1640 80),(R (R Z5620 u43 43) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2644 116),(R Z6412 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4019,Z7274,Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4435 u43 43) u107 107),(R (R Z7649 u28 28) u85 85),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5299,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1919,Z5768,Z1919,Z1919⟩,⟨(R u104 Z2924 104),Z6728,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z328 71),Z4667,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),Z5400,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5869,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z6885,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4874 u43 43) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1430,Z5497,Z1430,Z1430⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6168,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3546,Z7045,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z803 80),Z5049,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1694 65),Z5648,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6468 u85 85),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨(R (R Z4086 u43 43) u107 107),Z7344,(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4531,Z7705,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z5330,Z1047,Z1047⟩,⟨Z1960,(R (R Z5790 u43 43) u107 107),Z1960,Z1960⟩,⟨(R u121 Z2957 121),Z6757,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4737,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5427,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2257,(R Z5990 u28 28),Z2257,Z2257⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨Z582,Z4932,Z582,Z582⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5542 u43 43) u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R Z7133 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5226 u43 43) u107 107),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1737,(R (R (R Z5676 u43 43) u100 100) u107 107),Z1737,Z1737⟩,⟨(R Z2770 u85 85),Z6524,(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z4232,(R Z7503 u85 85),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4316,Z7561,(R u1 Z17 1)⟩,⟨Z908,Z5262,Z908,Z908⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5718 u43 43) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u63 Z2839 63),Z6600,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4596 u43 43) u107 107),(R Z7755 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5817,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z6831,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z469,Z4805,Z469,Z469⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨Z2306,Z6052,Z2306,Z2306⟩,⟨Z3415,(R Z6973 u85 85),Z3415,Z3415⟩⟩,⟨⟨Z632,Z4984,Z632,Z632⟩,⟨(R Z1600 u79 79),(R (R (R Z5589 u43 43) u100 100) u107 107),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u116 Z2598 116),Z6370,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3974,(R Z7249 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4392,Z7612,(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R (R Z5282 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1894,(R (R Z5753 u43 43) u107 107),Z1894,Z1894⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6664,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z296 u72 72),Z4633,Z7799,(R Z296 u72 72)⟩,⟨Z1182,(R (R Z5384 u43 43) u107 107),Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z5845,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),Z6852,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z488,(R (R Z4859 u43 43) u107 107),Z488,Z488⟩,⟨Z1391,Z5481,Z1391,Z1391⟩,⟨(R u63 Z2411 63),Z6120,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3498,Z7005,Z3498,Z3498⟩⟩,⟨⟨Z683,(R (R Z5022 u43 43) u107 107),Z683,Z683⟩,⟨(R u80 Z1651 80),Z5625,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2649 116),Z6422,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4042,Z7289,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4454,(R Z7656 u85 85),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),Z5305,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1923,Z5772,Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z6737,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4687,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),Z5406,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2166,Z5960,Z2166,Z2166⟩,⟨(R u126 Z3304 126),Z6890,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z548,Z4885,Z548,Z548⟩,⟨(R u84 Z1434 84),(R Z5509 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u80 Z2487 80),(R Z6188 u85 85),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3611,Z7084,Z3611,Z3611⟩⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),Z5198,(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨(R u65 Z1701 65),(R Z5657 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R Z6484 u85 85),Z2731,Z2731⟩,⟨Z4099,(R Z7355 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z141,Z4547,Z7727,Z141⟩,⟨Z1079,Z5342,Z1079,Z1079⟩,⟨Z1969,(R (R Z5794 u43 43) u107 107),Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z6766,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4746,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5433,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,Z5998,Z2261,Z2261⟩,⟨Z3355,Z6918,Z3355,Z3355⟩⟩,⟨⟨Z587,Z4942,Z587,Z587⟩,⟨Z1485,(R (R Z5551 u43 43) u107 107),Z1485,Z1485⟩,⟨(R u121 Z2538 121),(R Z6248 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3725,(R Z7176 u85 85),Z3725,Z3725⟩⟩,⟨⟨Z882,Z5233,Z882,Z882⟩,⟨Z1755,(R Z5685 u100 100),Z1755,Z1755⟩,⟨(R u126 Z2806 126),(R Z6538 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4246,(R Z7512 u28 28),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4336 u43 43) u107 107),(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨Z917,Z5269,Z917,Z917⟩,⟨(R Z1817 u107 107),(R (R Z5723 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2854,Z6618,Z2854,Z2854⟩⟩,⟨⟨Z266,(R (R Z4603 u43 43) u107 107),(R Z7767 u28 28),Z266⟩,⟨(R u7 Z1143 7),Z5370,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2059 104),Z5821,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6836,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z476,Z4811,Z476,Z476⟩,⟨Z1368,Z5467,Z1368,Z1368⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6062 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3425,(R Z6979 u85 85),Z3425,Z3425⟩⟩,⟨⟨(R Z647 u79 79),(R Z5000 u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5606,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2613,Z6380,Z2613,Z2613⟩,⟨Z3988,(R Z7254 u28 28),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4406,Z7627,(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z5288,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1899,(R (R Z5757 u43 43) u107 107),Z1899,Z1899⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6708,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4641,Z7827,(R u7 Z304 7)⟩,⟨Z1197,(R (R Z5388 u43 43) u107 107),Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5854,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6859,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z492,Z4865,Z492,Z492⟩,⟨(R u84 Z1422 84),Z5485,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2429,Z6128,Z2429,Z2429⟩,⟨Z3505,Z7018,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5026 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5630,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6440,Z2665,Z2665⟩,⟨Z4060,Z7313,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4486 u100 100),(R Z7689 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),Z5316,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z5777,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2949 121),Z6741,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5415,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u110 110),Z5974,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z573 80),Z4891,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u84 Z1438 84),Z5516,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2497 104),Z6200,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3641,Z7099,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),Z5206,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5664 u100 100),Z1712,Z1712⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6500,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4115,Z7366,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4559,(R Z7737 u28 28),(R Z164 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5352 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R (R Z5799 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6775,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4777,Z440,Z440⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5438,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2266 u43 43),Z6006,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z591 80),Z4948,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R Z1499 u85 85),(R (R Z5557 u43 43) u107 107),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2547 121),Z6264,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z7185,Z3754,Z3754⟩⟩,⟨⟨(R u84 Z891 84),Z5243,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1759 u100 100),(R Z5691 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2813 126),(R Z6548 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4260,(R Z7523 u28 28),Z4260,Z4260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4284,(R Z7530 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R Z5251 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1764 u100 100),(R Z5703 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2825,(R Z6568 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z194,Z4583,(R Z7744 u28 28),Z194⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5357 u100 100),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5805 u43 43) u107 107),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6807,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z456,Z4791,Z456,Z456⟩,⟨Z1322,(R Z5447 u100 100),Z1322,Z1322⟩,⟨(R (R Z2289 u100 100) u107 107),Z6020,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3384,Z6950,Z3384,Z3384⟩⟩,⟨⟨Z615,Z4958,Z615,Z615⟩,⟨(R u63 Z1562 63),Z5572,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2560,Z6292,Z2560,Z2560⟩,⟨Z3823,(R Z7217 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4356,(R Z7593 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z944 84),Z5274,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨(R Z2873 u127 127),Z6638,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z272,(R (R Z4615 u43 43) u107 107),Z7778,Z272⟩,⟨(R u71 Z1161 71),Z5376,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R Z2080 u72 72) 104),Z5829,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨(R u116 Z3114 116),(R Z6842 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z481,Z4824,Z481,Z481⟩,⟨Z1379,(R (R Z5473 u43 43) u107 107),Z1379,Z1379⟩,⟨Z2339,Z6074,Z2339,Z2339⟩,⟨Z3443,Z6988,Z3443,Z3443⟩⟩,⟨⟨Z657,Z5013,Z657,Z657⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R Z5617 u43 43) u107 107),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6406,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4012,Z7265,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4416,(R (R Z7644 u28 28) u85 85),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5295,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1909,Z5764,Z1909,Z1909⟩,⟨(R u116 (R u104 Z2921 104) 116),Z6724,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4663,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),Z5395,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2140,Z5863,Z2140,Z2140⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z6870,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z522,(R (R Z4871 u43 43) u107 107),Z522,Z522⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6148,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3522,(R Z7041 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u80 Z796 80),Z5045,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u1 Z1678 1),Z5641,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6460 u85 85),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z4082,(R Z7332 u85 85),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4523,Z7699,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z5321,Z1041,Z1041⟩,⟨(R u104 Z1954 104),Z5784,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2954 121),(R Z6754 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4722,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),Z5423,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,(R Z5984 u85 85),Z2254,Z2254⟩,⟨Z3323,Z6901,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z579 80),Z4926,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1458,(R Z5530 u100 100),Z1458,Z1458⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z7128 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),Z5218,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R (R (R Z5673 u43 43) u100 100) u107 107),Z1726,Z1726⟩,⟨Z2766,Z6512,Z2766,Z2766⟩,⟨Z4216,(R Z7491 u28 28),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4306,Z7542,(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z5255 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1787 u43 43),Z5713,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2832,Z6586,Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4592 u43 43) u107 107),(R Z7750 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5361 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5811 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6822 u85 85),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z462,Z4799,Z462,Z462⟩,⟨Z1338,Z5456,Z1338,Z1338⟩,⟨(R (R Z2293 u100 100) u107 107),Z6032,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3390,Z6964,Z3390,Z3390⟩⟩,⟨⟨Z623,Z4977,Z623,Z623⟩,⟨Z1581,Z5579,Z1581,Z1581⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6362 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3868,(R Z7232 u85 85),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4388 u43 43) u107 107),Z7601,(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R (R Z5279 u43 43) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1885,Z5745,Z1885,Z1885⟩,⟨(R Z2877 u127 127),Z6652,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z293,Z4627,Z7791,Z293⟩,⟨(R u71 Z1174 71),Z5380,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z5835,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6848,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z485,Z4835,Z485,Z485⟩,⟨Z1388,(R (R Z5477 u43 43) u107 107),Z1388,Z1388⟩,⟨(R Z2346 u110 110),Z6092,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3488,(R Z6998 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5018,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1641,(R (R Z5621 u43 43) u107 107),Z1641,Z1641⟩,⟨(R u116 Z2645 116),Z6416,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4020,Z7275,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4439,(R (R Z7651 u28 28) u85 85),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),Z5300,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1920,Z5769,Z1920,Z1920⟩,⟨(R u57 Z2939 57),Z6731,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4679,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),Z5401,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5954,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3301 126),Z6887,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4877,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R u84 Z1431 84),Z5501,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),Z6172,(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3547,Z7054,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),Z5052,(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,⟨(R u65 Z1695 65),Z5650,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6472 u85 85),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R (R Z4088 u43 43) u107 107),Z7346,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4539,Z7708,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5332,Z1049,Z1049⟩,⟨(R u104 Z1962 104),(R (R Z5791 u43 43) u107 107),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2958 121),Z6758,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4739 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,(R Z5992 u28 28),Z2258,Z2258⟩,⟨Z3351,(R Z6907 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z583 80),Z4935,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5544,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2524 57),Z6232,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3665,(R Z7136 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z864,Z5227,Z864,Z864⟩,⟨Z1743,(R (R (R Z5677 u43 43) u100 100) u107 107),Z1743,Z1743⟩,⟨(R Z2771 u85 85),Z6530,(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z4236,(R Z7505 u85 85),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4322 u100 100),(R Z7567 u85 85),(R u1 Z18 1)⟩,⟨Z909,Z5263,Z909,Z909⟩,⟨(R Z1814 u100 100),(R (R Z5719 u43 43) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2840 63),Z6602,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z247,(R (R Z4598 u43 43) u107 107),(R Z7756 u28 28),Z247⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5818,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z6832,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z470,Z4807,Z470,Z470⟩,⟨Z1358,(R (R Z5464 u43 43) u107 107),Z1358,Z1358⟩,⟨Z2310,(R Z6056 u85 85),Z2310,Z2310⟩,⟨Z3418,(R Z6975 u85 85),Z3418,Z3418⟩⟩,⟨⟨Z635,Z4985,Z635,Z635⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5596 u100 100),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u116 Z2599 116),Z6372,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3975,(R Z7250 u28 28),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4396,Z7614,(R u65 Z34 65)⟩,⟨(R u84 Z998 84),(R (R Z5283 u43 43) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1895,(R (R Z5754 u43 43) u107 107),Z1895,Z1895⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),Z6672,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z297 u72 72),Z4634,Z7800,(R Z297 u72 72)⟩,⟨Z1184,(R (R Z5385 u43 43) u107 107),Z1184,Z1184⟩,⟨(R u57 Z2102 57),Z5848,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),Z6853,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z489,Z4860,Z489,Z489⟩,⟨Z1392,Z5482,Z1392,Z1392⟩,⟨(R u63 Z2415 63),(R Z6122 u85 85),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,Z7008,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5023 u43 43) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1652 80),Z5627,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2651,Z6424,Z2651,Z2651⟩,⟨Z4055,(R Z7308 u85 85),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4462,(R Z7659 u85 85),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5308,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z6738 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4688,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u72 72),Z5410,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨(R u126 Z3305 126),(R Z6891 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z550,Z4886,Z550,Z550⟩,⟨(R u84 Z1435 84),(R (R Z5512 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u104 Z2488 104),Z6192,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3613,Z7086,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),Z5200,(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨(R u65 Z1703 65),(R Z5658 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z6492 u85 85),Z2735,Z2735⟩,⟨Z4107,(R Z7356 u28 28),Z4107,Z4107⟩⟩⟩,⟨⟨⟨Z156,Z4548,Z7729,Z156⟩,⟨Z1082,(R (R Z5343 u43 43) u107 107),Z1082,Z1082⟩,⟨(R Z1975 u110 110),(R (R Z5796 u43 43) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2962 121),Z6768,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4748,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5434 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,Z6000,Z2262,Z2262⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩,⟨⟨Z588,Z4944,Z588,Z588⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5552 u43 43) u107 107),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2541 121),Z6252,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3729,(R Z7178 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z884,(R (R Z5238 u43 43) u107 107),Z884,Z884⟩,⟨Z1756,(R Z5688 u100 100),Z1756,Z1756⟩,⟨(R u126 Z2807 126),(R Z6542 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4247,Z7513,Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4339,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),Z5270,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1820,Z5730,Z1820,Z1820⟩,⟨Z2855,Z6620,Z2855,Z2855⟩⟩,⟨⟨Z267,(R (R Z4604 u43 43) u107 107),Z7769,Z267⟩,⟨(R u7 Z1145 7),Z5371,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2064 104),Z5823,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z6838,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z477,Z4813,Z477,Z477⟩,⟨Z1372,Z5468,Z1372,Z1372⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6064 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3427,(R Z6981 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R Z649 u79 79),Z5006,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1606,(R (R Z5608 u43 43) u107 107),Z1606,Z1606⟩,⟨Z2629,Z6386,Z2629,Z2629⟩,⟨Z3992,(R Z7256 u28 28),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4407,(R (R Z7633 u28 28) u85 85),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z5289,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1900,(R (R Z5758 u43 43) u107 107),Z1900,Z1900⟩,⟨(R u104 Z2912 104),Z6713,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z305 7),Z4643,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1198,Z5390,Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3228 63),Z6860,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z514,Z4866,Z514,Z514⟩,⟨Z1423,Z5486,Z1423,Z1423⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6132 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3506,Z7019,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5027 u43 43) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5634,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2693 116),Z6448,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4067,Z7316,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4506 u100 100),(R Z7693 u28 28),(R u65 Z71 65)⟩,⟨Z1025,Z5317,Z1025,Z1025⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5779,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2950 121),Z6744,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4709,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5419 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2187 u110 110),Z5976,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨Z575,Z4892,Z575,Z575⟩,⟨Z1439,Z5517,Z1439,Z1439⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6202,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3642,(R Z7107 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5213 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,(R Z5668 u100 100),Z1715,Z1715⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6502,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4116,Z7367,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4561,(R Z7738 u28 28),(R Z165 u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5353 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R (R Z5800 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6794 u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z446,Z4782,Z446,Z446⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5439,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2280,Z6008,Z2280,Z2280⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨Z596,Z4949,Z596,Z596⟩,⟨Z1553,Z5561,Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6268,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7203 u85 85),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z892 84),Z5244,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1760 u100 100),(R Z5696 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2815 126),(R Z6554 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4271,(R Z7524 u28 28),Z4271,Z4271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4291,Z7531,(R u1 Z10 1)⟩,⟨(R u84 Z902 84),(R Z5252 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R Z5705 u100 100),Z1765,Z1765⟩,⟨Z2826,Z6572,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4584,(R Z7745 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5358 u100 100),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5807 u43 43) u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,Z4794,Z459,Z459⟩,⟨Z1328,(R Z5450 u100 100),Z1328,Z1328⟩,⟨(R (R Z2290 u100 100) u107 107),Z6026,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3385,Z6955,Z3385,Z3385⟩⟩,⟨⟨Z618,Z4960,Z618,Z618⟩,⟨(R u63 Z1566 63),Z5575,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6352,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3825,Z7220,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4359,(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),Z5275,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,Z5740,Z1873,Z1873⟩,⟨Z2874,Z6640,Z2874,Z2874⟩⟩,⟨⟨Z290,(R (R Z4616 u43 43) u107 107),Z7779,Z290⟩,⟨(R u71 Z1163 71),Z5377,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z5830,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u116 Z3115 116),(R Z6844 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z482,Z4828,Z482,Z482⟩,⟨Z1384,(R (R Z5474 u43 43) u107 107),Z1384,Z1384⟩,⟨(R Z2342 u110 110),Z6076,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3445,(R Z6993 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5015,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1637,(R (R Z5618 u43 43) u107 107),Z1637,Z1637⟩,⟨(R u116 Z2640 116),Z6408,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨(R (R Z4014 u43 43) u107 107),Z7268,(R (R Z4014 u43 43) u107 107),(R (R Z4014 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4427,(R (R Z7646 u28 28) u85 85),(R u1 Z44 1)⟩,⟨(R u84 Z1007 84),Z5296,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1911,Z5765,Z1911,Z1911⟩,⟨(R u116 Z2922 116),Z6725,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4665,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),Z5397,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2151,Z5864,Z2151,Z2151⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z6878,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4872 u43 43) u107 107),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u84 Z1428 84),Z5495,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,Z6156,Z2454,Z2454⟩,⟨Z3524,(R Z7043 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z797 80),Z5047,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u65 Z1689 65),Z5643,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2703 116),(R Z6462 u85 85),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4083,(R (R Z7333 u28 28) u85 85),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4527,Z7701,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5323,Z1044,Z1044⟩,⟨Z1956,Z5786,Z1956,Z1956⟩,⟨(R u121 Z2955 121),Z6755,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4723,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5425,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2255,Z5986,Z2255,Z2255⟩,⟨Z3324,Z6903,Z3324,Z3324⟩⟩,⟨⟨Z580,Z4927,Z580,Z580⟩,⟨Z1461,Z5536,Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z6218,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7129 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),Z5219,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R (R (R Z5674 u43 43) u100 100) u107 107),Z1729,Z1729⟩,⟨(R Z2767 u85 85),Z6518,(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨(R (R Z4218 u43 43) u107 107),Z7494,(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4307,Z7546,(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5256 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨(R u63 Z2833 63),Z6588,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4594 u43 43) u107 107),(R Z7751 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5363,Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R (R Z5812 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z6829 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z464,Z4800,Z464,Z464⟩,⟨(R Z1339 u94 94),Z5457,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2294 u100 100),Z6040,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3412,(R Z6971 u85 85),Z3412,Z3412⟩⟩,⟨⟨Z625,Z4980,Z625,Z625⟩,⟨Z1584,Z5582,Z1584,Z1584⟩,⟨(R u116 Z2589 116),(R Z6364 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨(R (R Z3939 u43 43) u107 107),Z7244,(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4390,Z7605,(R u65 Z31 65)⟩,⟨Z958,(R (R Z5280 u43 43) u107 107),Z958,Z958⟩,⟨Z1888,Z5748,Z1888,Z1888⟩,⟨Z2878,Z6658,Z2878,Z2878⟩⟩,⟨⟨(R Z294 u72 72),Z4630,Z7793,(R Z294 u72 72)⟩,⟨(R u71 Z1175 71),(R (R Z5382 u43 43) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2091 57),Z5839,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6849,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z486,(R (R (R Z4840 u43 43) u100 100) u107 107),Z486,Z486⟩,⟨Z1389,(R (R Z5478 u43 43) u107 107),Z1389,Z1389⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3489,(R Z7000 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z679 80),Z5019,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1642 80),(R (R Z5622 u43 43) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2646 116),Z6418,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4032,Z7279,Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4443,(R Z7652 u85 85),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5301,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1921,Z5770,Z1921,Z1921⟩,⟨(R u57 Z2940 57),Z6734,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4683,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),Z5403,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5956,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3302 126),Z6888,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4878,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1432,Z5504,Z1432,Z1432⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),Z6180,(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3550,Z7057,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),Z5054,(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨(R u65 Z1698 65),(R Z5653 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6478 u85 85),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4091,Z7349,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4540,Z7714,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨(R u104 Z1963 104),(R (R Z5792 u43 43) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2959 121),Z6760,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4742 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5431 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z5994,Z2259,Z2259⟩,⟨Z3352,Z6910,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z584 80),(R Z4940 u100 100),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5545,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2525 57),Z6240,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3666,Z7138,Z3666,Z3666⟩⟩,⟨⟨Z869,Z5230,Z869,Z869⟩,⟨Z1744,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1744,Z1744⟩,⟨(R u126 Z2800 126),Z6532,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4239,(R Z7508 u85 85),Z4239,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4328,(R (R Z7568 u28 28) u85 85),(R u65 Z19 65)⟩,⟨Z910,Z5266,Z910,Z910⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5721 u43 43) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2848,Z6608,Z2848,Z2848⟩⟩,⟨⟨Z263,(R (R Z4599 u43 43) u107 107),(R Z7763 u28 28),Z263⟩,⟨(R u7 Z1139 7),Z5368,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5819,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6833,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z472,Z4808,Z472,Z472⟩,⟨Z1361,Z5465,Z1361,Z1361⟩,⟨Z2313,Z6058,Z2313,Z2313⟩,⟨Z3422,(R Z6976 u85 85),Z3422,Z3422⟩⟩,⟨⟨Z644,Z4989,Z644,Z644⟩,⟨(R (R Z1603 u79 79) u127 127),Z5604,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u116 Z2602 116),Z6374,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3976,(R Z7251 u28 28),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4402,Z7615,(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z5285,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,(R (R Z5755 u43 43) u107 107),Z1897,Z1897⟩,⟨(R u116 Z2905 116),Z6690,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z298,Z4636,Z7812,Z298⟩,⟨Z1191,(R (R Z5386 u43 43) u107 107),Z1191,Z1191⟩,⟨(R u121 Z2115 121),Z5850,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3201 126),Z6855,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z490,Z4863,Z490,Z490⟩,⟨Z1393,Z5483,Z1393,Z1393⟩,⟨(R u63 Z2417 63),(R Z6124 u85 85),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3501,Z7012,Z3501,Z3501⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5024 u43 43) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1654 u94 94),Z5628,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2656,Z6428,Z2656,Z2656⟩,⟨Z4058,Z7309,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4478 u43 43) u100 100) u107 107),(R Z7663 u85 85),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5310,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,Z5775,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6739,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4693,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z5412,Z1235,Z1235⟩,⟨Z2177,Z5964,Z2177,Z2177⟩,⟨(R u126 Z3306 126),Z6892,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z555,Z4889,Z555,Z555⟩,⟨Z1436,Z5513,Z1436,Z1436⟩,⟨(R u104 (R u80 Z2489 80) 104),(R Z6194 u28 28),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3632,(R Z7095 u85 85),Z3632,Z3632⟩⟩,⟨⟨Z811,Z5202,Z811,Z811⟩,⟨(R u65 Z1704 65),(R Z5661 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,(R Z6494 u28 28),Z2738,Z2738⟩,⟨Z4111,(R Z7358 u28 28),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4554 u43 43) u107 107),(R Z7733 u28 28),(R Z162 u20 20)⟩,⟨Z1088,Z5348,Z1088,Z1088⟩,⟨Z1977,(R (R Z5797 u43 43) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6769 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4749,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5435,Z1288,Z1288⟩,⟨(R Z2264 u43 43),Z6002,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3359,(R Z6920 u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z589 80),Z4946,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5553 u43 43) u107 107),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u121 Z2542 121),(R Z6256 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3732,Z7179,Z3732,Z3732⟩⟩,⟨⟨(R Z885 u20 20),Z5239,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,(R Z5689 u100 100),Z1757,Z1757⟩,⟨(R u126 Z2809 126),(R Z6544 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4248,Z7515,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4344,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z5271,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,Z5734,Z1822,Z1822⟩,⟨Z2863,Z6626,Z2863,Z2863⟩⟩,⟨⟨Z268,(R (R Z4608 u43 43) u107 107),Z7772,Z268⟩,⟨(R u7 Z1146 7),(R (R Z5373 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2070 104),Z5824,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6839 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z478,Z4816,Z478,Z478⟩,⟨Z1373,Z5469,Z1373,Z1373⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6068,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3428,(R Z6982 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z650,Z5007,Z650,Z650⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5609,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2630,Z6392,Z2630,Z2630⟩,⟨Z3996,Z7258,Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4408,(R Z7634 u85 85),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5290,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1902,(R (R Z5759 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u104 Z2914 104),Z6715,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z308 7),Z4644,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1202,Z5391,Z1202,Z1202⟩,⟨(R u121 Z2128 121),Z5857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3229 63),Z6863,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4868 u43 43) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1424,Z5490,Z1424,Z1424⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6136,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3517,Z7023,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),Z5029,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),Z5636,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6452 u85 85),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4068,(R Z7320 u85 85),Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4518 u43 43) u107 107),(R Z7694 u28 28),Z87⟩,⟨Z1028,(R (R Z5318 u43 43) u107 107),Z1028,Z1028⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5780,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),Z6747,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4714,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),Z5420,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2188 u110 110),Z5978,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3320,Z6897,Z3320,Z3320⟩⟩,⟨⟨Z576,Z4899,Z576,Z576⟩,⟨(R u84 Z1440 84),Z5519,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u80 Z2499 80),Z6204,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3644,(R Z7109 u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z828 1),Z5214,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1718,(R Z5669 u100 100),Z1718,Z1718⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6504,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4197,Z7379,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4563,(R Z7740 u28 28),(R Z166 u20 20)⟩,⟨Z1114,(R (R (R Z5354 u43 43) u100 100) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R (R Z5802 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6799,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z450,Z4785,Z450,Z450⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5441,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2281,Z6014,Z2281,Z2281⟩,⟨Z3376,Z6925,Z3376,Z3376⟩⟩,⟨⟨Z599,Z4950,Z599,Z599⟩,⟨Z1554,Z5562,Z1554,Z1554⟩,⟨(R u121 Z2550 121),Z6270,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3757,Z7204,Z3757,Z3757⟩⟩,⟨⟨(R u84 Z894 84),Z5245,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1761 u100 100),(R Z5698 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2816 126),(R Z6556 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4274,(R Z7525 u28 28),Z4274,Z4274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34455 ok34455)
