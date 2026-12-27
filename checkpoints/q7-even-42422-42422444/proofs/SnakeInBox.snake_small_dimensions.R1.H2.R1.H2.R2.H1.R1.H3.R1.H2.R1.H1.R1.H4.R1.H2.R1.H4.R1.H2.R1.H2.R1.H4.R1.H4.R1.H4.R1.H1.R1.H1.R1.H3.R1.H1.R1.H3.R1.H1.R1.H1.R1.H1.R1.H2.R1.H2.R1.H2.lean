import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30124 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412553050711841521688) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 1117024657037197366) (lf 12148056227) (lf 12148056227)) (node (lf 7047094281) (lf 909801898499457032) (lf 7047094281) (lf 7047094281)) (lf 132507192058031)) (node (node (lf 112711552966797) (lf 1080949679992520732) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 1117004865827766348) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223439) (lf 936831192845123606) (lf 6510223439) (lf 6510223439)) (lf 2105589)) (node (node (lf 14295670941) (lf 8043699245025388494892) (lf 14295670941) (lf 14295670941)) (node (lf 3557179428) (lf 1103478674856214536) (lf 3557179428) (lf 3557179428)) (node (lf 16711884953) (lf 891813892429758502) (lf 16711884953) (lf 16711884953)) (lf 83571943604235)) (node (node (lf 10805813389) (lf 8634058110177997701172) (lf 10805813389) (lf 10805813389)) (node (lf 141300197695649) (lf 134704670769240) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 972885278631592004) (lf 61029942616135) (lf 61029942616135)) (lf 1035944469373550603))) (node (node (node (lf 1597603) (lf 8412670144302153367576) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 9150611983537613340730) (lf 11745419427) (lf 11745419427)) (node (lf 129206509461699) (lf 7969714092754625363980) (lf 129206509461699) (lf 129206509461699)) (lf 62129789796432)) (node (node (lf 1695903) (lf 8634031075386093895708) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1053958868151566420) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 972862188887408666) (lf 6107586627) (lf 6107586627)) (lf 17249018049)) (node (node (lf 711652314142883974) (lf 1080958476085887020) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526453) (lf 1103500665357533196) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244826) (lf 936839988938145830) (lf 122060489244826) (lf 122060489244826)) (lf 918828887084204043)) (node (node (lf 14966595743) (lf 9150639001836842729524) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 6125012661583527231496) (lf 14161600707) (lf 14161600707)) (lf 7584161895) (lf 1053967664244621323))) (node (node (node (lf 1105927) (lf 8486529178191163850776) (lf 1105927) (lf 1105927)) (node (lf 101166882259080) (lf 9150539929242110165056) (lf 101166882259080) (lf 101166882259080)) (node (lf 43985633050636) (lf 792710507210866700) (lf 43985633050636) (lf 43985633050636)) (lf 974947)) (node (node (lf 14026940557) (lf 8855473069064303984668) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 1080983764853325914) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5906276420) (lf 7969885240535582031904) (lf 5906276420) (lf 5906276420)) (lf 3293455)) (node (node (lf 14563877001) (lf 1080962874132054068) (lf 14563877001) (lf 14563877001)) (node (lf 105015911211163) (lf 1103489671985922086) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 7674728336952530599984) (lf 53332287299617) (lf 53332287299617)) (lf 1116991672695062580)) (node (node (lf 88521357631641) (lf 981896874993221686) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907840311429) (lf 7010501413119470108680) (lf 125907840311429) (lf 125907840311429)) (lf 130307900137643) (lf 774702702415675416))) (node (node (node (lf 221195) (lf 7527082315773431414812) (lf 221195) (lf 221195)) (node (lf 1053944579064430763) (lf 9150620994035402981440) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5302214727) (lf 8781559983183671934988) (lf 5302214727) (lf 5302214727)) (lf 2007253)) (node (node (lf 12013756563) (lf 94564442882092) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 1080992560946430048) (lf 16174686353) (lf 16174686353)) (node (lf 118761350283414) (lf 936849888569327652) (lf 118761350283414) (lf 118761350283414)) (lf 3195179)) (node (node (lf 120407194820755) (lf 8043699249423435006004) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575611) (lf 134705074077790) (lf 12953575611) (lf 12953575611)) (node (lf 15772442819) (lf 936859785516154954) (lf 15772442819) (lf 15772442819)) (lf 918839882200645643)) (node (node (lf 11476967587) (lf 1053962166686400566) (lf 11476967587) (lf 11476967587)) (node (lf 7047012421) (lf 936849886690279432) (lf 7047012421) (lf 7047012421)) (lf 16175177901) (lf 810731502253277208)))) (node (node (node (node (lf 286739) (lf 864774697781821464) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 9150503897146556252218) (lf 12148121765) (lf 12148121765)) (node (lf 58829174317131) (lf 972852293282758664) (lf 58829174317131) (lf 58829174317131)) (lf 131407411994831)) (node (node (lf 918828892453732493) (lf 9150422815860589019164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062946280693907620) (lf 9150611993433217990732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7584096337) (lf 7231889373497756303386) (lf 7584096337) (lf 7584096337)) (lf 17248936127)) (node (node (lf 954862087519273106) (lf 8043735273822407524396) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 434212) (lf 1103490769484300296) (lf 434212) (lf 434212)) (node (lf 52232909905947) (lf 999900283486847014) (lf 52232909905947) (lf 52232909905947)) (lf 954846692946640920)) (node (node (lf 2214846487) (lf 1035926877187604532) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119008) (lf 6272523563778688778248) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407143526599) (lf 909835983359918150) (lf 131407143526599) (lf 131407143526599)) (lf 1117009263874179083))) (node (node (node (lf 2483134469) (lf 9150539907251877609496) (lf 2483134469) (lf 2483134469)) (node (lf 12416589991) (lf 9150666026733141884986) (lf 12416589991) (lf 12416589991)) (node (lf 1053955576194228418) (lf 738667311682322444) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 132507192107217)) (node (node (lf 1140957193) (lf 8855419025868775440412) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8634103163766457532500) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 747685506053357600) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 48929945346057) (lf 8855473077860397006892) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 134700241584150) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 792726999885283370) (lf 1826911) (lf 1826911)) (lf 1080958476085461003)) (node (node (lf 12819095703) (lf 1035930175722176566) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 693629116385280008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121032805) (lf 1117019159478976523))) (node (node (node (lf 581639) (lf 8855473066865280729112) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 8634058116775067467840) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 101164465848332) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 11879587985) (lf 810742494550982700) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 9150612001129799385178) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070630109380) (lf 7969930276531855818784) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3277079)) (node (node (lf 1269787) (lf 8633913994989921583156) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 1103478677137915946) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332220182560) (lf 891809490222497840) (lf 53332220182560) (lf 53332220182560)) (lf 116557292929078)) (node (node (lf 106113677893785) (lf 1053954470104891446) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026932878448541828) (lf 7305658325498614562824) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 129207851638955) (lf 8043555118842196099096))) (node (node (node (lf 42334217805837) (lf 8412526031313100505116) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 8412670172889455689804) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 828752501456273430) (lf 7449862223) (lf 7449862223)) (lf 7986798647)) (node (node (lf 14295441555) (lf 1116987273641377836) (lf 14295441555) (lf 14295441555)) (node (lf 3691421747) (lf 8855473108646722584676) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 7674728330355460833316) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 981871590655615122) (lf 8855355988668131672116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325087) (lf 1103490773510832196) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 118759604682840) (lf 57731139018789) (lf 57731139018789)) (lf 1026926274868150283)) (node (node (lf 12013854883) (lf 126450683084854) (lf 12013854883) (lf 12013854883)) (node (lf 5436399625) (lf 7305793433487435923464) (lf 5436399625) (lf 5436399625)) (lf 8855504637150434525356) (lf 8855247886883911794712)))) (node (node (node (node (lf 1204357) (lf 9150449835259330035736) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 8855419042361449857082) (lf 15369412773) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 7453160222693544607756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040911055)) (node (node (lf 1187975) (lf 8412580074508629049372) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 9150666036628746534988) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 7674638252865355120666) (lf 132505178579089) (lf 132505178579089)) (lf 17181819070)) (node (node (lf 1237015) (lf 9150539918246993887276) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 1103503963624030216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51683154018330) (lf 7674728331454972461094) (lf 51683154018330) (lf 51683154018330)) (lf 1080947482513244184)) (node (node (lf 4228112411) (lf 8486529193584326639668) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 6051207670890045292552) (lf 4765294659) (lf 4765294659)) (node (lf 130857387704486) (lf 8781587036667273412678) (lf 130857387704486) (lf 130857387704486)) (lf 125353386082400))) (node (node (node (lf 11074084997) (lf 8634058094784834912280) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 8633995066380284166208) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 7231889365801174908940) (lf 1679437) (lf 1679437)) (lf 132507057660081)) (node (node (lf 2214731785) (lf 1053928081825988636) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8855473099850629562452) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 936849888300892192) (lf 1728659) (lf 1728659)) (lf 3227913)) (node (node (lf 12416393367) (lf 864790088797044788) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120764056) (lf 1103475378200330276) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 14967070879) (lf 7674728333653995716650) (lf 14967070879) (lf 14967070879)) (lf 918833285130780683)) (node (node (lf 53330676293663) (lf 954868679756480566) (lf 53330676293663) (lf 53330676293663)) (node (lf 6778691653) (lf 7010483398720960593928) (lf 6778691653) (lf 6778691653)) (lf 61030076604459) (lf 6641530511643681980440))) (node (node (node (lf 1630343) (lf 7084324429206577840156) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1035933474257371200) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697860) (lf 7674728317161321299980) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007251)) (node (node (lf 1204243) (lf 810742497369554988) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 9150666044325327929434) (lf 12953460909) (lf 12953460909)) (node (lf 14967054535) (lf 828753601907441700) (lf 14967054535) (lf 14967054535)) (lf 3326235)) (node (node (lf 85231410240267290920763402) (lf 8043645206227906461748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 1103496269726875696) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 891820490707484740) (lf 7181492323) (lf 7181492323)) (lf 125351036895243)) (node (node (lf 725166411895472272) (lf 116554675683382) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (lf 1062978719843958954) (lf 8855211858086892765208))) (node (node (node (lf 81000834017453136398098442) (lf 9150395794262824747036) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26391299309604) (lf 981896875395989580) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040730831) (lf 7969786155846221561878) (lf 16040730831) (lf 16040730831)) (lf 8121139288)) (node (node (lf 10537345157) (lf 7822284272944942678060) (lf 10537345157) (lf 10537345157)) (node (lf 3691405331) (lf 9150639029324633423974) (lf 3691405331) (lf 3691405331)) (node (lf 5973385241) (lf 891802893152731172) (lf 5973385241) (lf 5973385241)) (lf 3195211)) (node (node (lf 1286173) (lf 8412670159695316156468) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 1103512763743715396) (lf 4362584112) (lf 4362584112)) (node (lf 57181383196708) (lf 7674737355146901635140) (lf 57181383196708) (lf 57181383196708)) (lf 954875280248963148)) (node (node (lf 8338730055520019054755) (lf 1035953265466703926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352517) (lf 8191237149027105013768) (lf 5973352517) (lf 5973352517)) (lf 62129856929839) (lf 954846689523843096)))) (node (node (node (node (lf 1335431) (lf 8633995044390051610648) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 1080966172667281466) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509478091) (lf 7305604284502109274124) (lf 129206509478091) (lf 129206509478091)) (lf 62129856913489)) (node (node (lf 1302663) (lf 8633995046589074866204) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 8855419056655101018196) (lf 7449485359) (lf 7449485359)) (node (lf 131955422773392) (lf 7674728324857902694426) (lf 131955422773392) (lf 131955422773392)) (lf 2105593)) (node (node (lf 10256632915856606773254) (lf 9150566939844758159404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 279253416822489110) (lf 1103475376589717516) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 122610245066907) (lf 7674755353052736733222) (lf 122610245066907) (lf 122610245066907)) (lf 1053928083772227612)) (node (node (lf 6375858207) (lf 8634112153373526245428) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 7674521149379438624776) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 972891875701358672) (lf 62129454243941) (lf 62129454243941)) (lf 128651921014880))) (node (node (node (lf 13221601413) (lf 1035911484024815640) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275492) (lf 8412670166292385923136) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 7969759128750899150860) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367919390896)) (node (node (lf 5436088337) (lf 8634103132980131954716) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 9150666041026793046100) (lf 35737416622125) (lf 35737416622125)) (node (lf 48384216547396) (lf 7674728328156437577760) (lf 48384216547396) (lf 48384216547396)) (lf 3260685)) (node (node (lf 10805780617) (lf 98962489393204) (lf 10805780617) (lf 10805780617)) (node (lf 34088820293658) (lf 1103496268921569316) (lf 34088820293658) (lf 34088820293658)) (node (lf 1826975) (lf 8191264189316566958122) (lf 1826975) (lf 1826975)) (lf 1053941277911760948)) (node (node (lf 53328528744465) (lf 1053947873035026486) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840311491) (lf 6125057697579801018376) (lf 125907840311491) (lf 125907840311491)) (lf 58830449360938) (lf 8412417942723020161048))) (node (node (node (lf 10268778629) (lf 8486276978811053899804) (lf 10268778629) (lf 10268778629)) (node (lf 129205167055019) (lf 8634103152771341254720) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062963875027648652) (lf 7674737324360576057356) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1728691)) (node (node (lf 1466515) (lf 9150395803058917769260) (lf 1466515) (lf 1466515)) (node (lf 132504104607917) (lf 1117018059967332448) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967005335) (lf 7674638258362913259556) (lf 14967005335) (lf 14967005335)) (lf 3227943)) (node (node (lf 120407194837147) (lf 8633941016587685855284) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 134703329247300) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 107764488405060) (lf 15369789603) (lf 15369789603)) (lf 918836583665713163)) (node (node (lf 1335331) (lf 1080980466318344246) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 7674638242969750470664) (lf 15503843527) (lf 15503843527)) (lf 15906726093) (lf 7084360455804573614104))) (node (node (node (lf 112711552868493) (lf 981870486713974812) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1026932871938179148) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 882787997316579350) (lf 14966972615) (lf 14966972615)) (lf 140754200461496)) (node (node (lf 14295441541) (lf 8633941012189639344172) (lf 14295441541) (lf 14295441541)) (node (lf 12550824099) (lf 1103464381204840456) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 828755801064947750) (lf 66526963769369) (lf 66526963769369)) (lf 3285391)) (node (node (lf 1946370060) (lf 9150539922645040398388) (lf 1946370060) (lf 1946370060)) (node (lf 106115691389089) (lf 1103512763877933126) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 909834883848290372) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1080976069815566412)) (node (node (lf 55528894341157) (lf 1080990361923141686) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973254153) (lf 7969885227341442498568) (lf 5973254153) (lf 5973254153)) (lf 132507192090831) (lf 1035911484024471576))))) (node (node (node (node (node (lf 548869) (lf 9150422813661565763608) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 7822284280641524072506) (lf 15369281699) (lf 15369281699)) (node (lf 7047159817) (lf 7969930263337716285448) (lf 7047159817) (lf 7047159817)) (lf 16175194319)) (node (node (lf 774704907479523460) (lf 1116978477548355612) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 8486529206778466173004) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 972859989864153110) (lf 6510223437) (lf 6510223437)) (lf 2105581)) (node (node (lf 14295670917) (lf 918828888426643500) (lf 14295670917) (lf 14295670917)) (node (lf 3557179428) (lf 134702523547656) (lf 3557179428) (lf 3557179428)) (node (lf 136903762026649) (lf 909828290939273254) (lf 136903762026649) (lf 136903762026649)) (lf 126452897726475)) (node (node (lf 87971467575436) (lf 8855419039062914973748) (lf 87971467575436) (lf 87971467575436)) (node (lf 141300197630113) (lf 134705073422430) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 999906876395864132) (lf 61029942616103) (lf 61029942616103)) (lf 1053958870097805396))) (node (node (node (lf 873787397950718084) (lf 8486457120597125791768) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 8855473085556978401338) (lf 15503515811) (lf 15503515811)) (node (lf 129207314800843) (lf 7453223273088327909388) (lf 129207314800843) (lf 129207314800843)) (lf 62129789796400)) (node (node (lf 1695919) (lf 8855392004271011168284) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1080980466318442580) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 828752502127362080) (lf 6107586579) (lf 6107586579)) (lf 17248952513)) (node (node (lf 1253401) (lf 1116987273641721900) (lf 1253401) (lf 1253401)) (node (lf 136902151184565) (lf 134699570495500) (lf 136902151184565) (lf 136902151184565)) (node (lf 122060489179290) (lf 8781587019075087368230) (lf 122060489179290) (lf 122060489179290)) (lf 94564442800139)) (node (node (lf 10671579287) (lf 9150666023434607001652) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 7010456377123196321800) (lf 15235342531) (lf 15235342531)) (lf 8121032807) (lf 1080989262411497483))) (node (node (node (lf 73735) (lf 8634103130781108699160) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 981890278326222912) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 882806691430170636) (lf 114912724082885) (lf 114912724082885)) (lf 974931)) (node (node (lf 10805715081) (lf 9150620974244193681436) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 1117012562409160794) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530437) (lf 891800694129475616) (lf 119311307530437) (lf 119311307530437)) (lf 3326223)) (node (node (lf 14564139161) (lf 1116991671687888948) (lf 14564139161) (lf 14564139161)) (node (lf 102816351084699) (lf 1103490771497566246) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332622901328) (lf 7969876242132420296752) (lf 53332622901328) (lf 53332622901328)) (lf 1116991671687872523)) (node (node (lf 106113677910173) (lf 112156629106742) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 7969732104954111623176) (lf 125908377182341) (lf 125908377182341)) (lf 131407411962059) (lf 7084324427007554584600))) (node (node (node (lf 352267) (lf 7822230220953321111580) (lf 352267) (lf 352267)) (node (lf 1053944578930204834) (lf 9150639008433912496192) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989323) (lf 936825695286984716) (lf 6375989323) (lf 6375989323)) (lf 2007221)) (node (node (lf 14161240211) (lf 1026915279751790636) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 1117021358502264928) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060287819926) (lf 972878685588357156) (lf 122060287819926) (lf 122060287819926)) (lf 3178801)) (node (node (lf 120409073901723) (lf 918833286473154612) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 16443179112) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 972891881070067792) (lf 15772442787) (lf 15772442787)) (lf 954868683179196480)) (node (node (lf 12013838499) (lf 1080983764853276726) (lf 12013838499) (lf 12013838499)) (node (lf 4765294601) (lf 972878683709308936) (lf 4765294601) (lf 4765294601)) (lf 15906676941) (lf 8412526029114077249560)))) (node (node (node (node (lf 548899) (lf 8412580072309605793816) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 8634031091878768312378) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 999873891047030792) (lf 58829979623499) (lf 58829979623499)) (lf 131407411994799)) (node (node (lf 918828892453707908) (lf 7822284264148849655836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907596) (lf 8855473095452583051340) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223377) (lf 7305676349792728727578) (lf 6510223377) (lf 6510223377)) (lf 17248805055)) (node (node (lf 954862087250788484) (lf 954857685445673004) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416622771) (lf 1103492968507588616) (lf 12416622771) (lf 12416622771)) (node (lf 52232909840411) (lf 101166210678822) (lf 52232909840411) (lf 52232909840411)) (lf 83571944194072)) (node (node (lf 4228128799) (lf 1053941275965521972) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231053472) (lf 6493884492663606050824) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 127008828350631) (lf 8781560015069509140550) (lf 127008828350631) (lf 127008828350631)) (lf 119855827910746))) (node (node (node (lf 4630814725) (lf 981868288093667352) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 7822338327135587500096) (lf 11879637129) (lf 11879637129)) (node (lf 1053962173398221003) (lf 828753600296828940) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192107185)) (node (node (lf 2214731789) (lf 9150566931048665137180) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8855464092651374805076) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 7453250305681208459296) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 48930482233353) (lf 9150620983040286703660) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711688377) (lf 134702523744288) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 101166479114282) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1116987274648551468)) (node (node (lf 14966579351) (lf 1080966172666970166) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 6051252706886319079432) (lf 1613893) (lf 1613893)) (lf 8121098345) (lf 1080992560946429963))) (node (node (node (lf 1122439) (lf 9150620972045170425880) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8855419045659984740416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 7453340366678639755276) (lf 130306155323589) (lf 130306155323589)) (lf 679987)) (node (node (lf 14027071633) (lf 7527082324569524437036) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 8855473103149164445786) (lf 12953460911) (lf 12953460911)) (node (lf 14967054547) (lf 936836690403262496) (lf 14967054547) (lf 14967054547)) (lf 3195163)) (node (node (lf 32437673631771) (lf 9150422829054728552500) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816283967642) (lf 1103496269324222506) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859683) (lf 936845486496284720) (lf 1859683) (lf 1859683)) (lf 119855827861558)) (node (node (lf 106113677893777) (lf 1080976068271767606) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276495052932) (lf 7674593206973476683784) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1071986469458690250) (lf 774702705234247704))) (node (node (node (lf 80999653353768227677749252) (lf 8486313007608072929308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 8634031101774372962380) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 7969732112650693017622) (lf 14027448523) (lf 14027448523)) (lf 2039929)) (node (node (lf 12147990675) (lf 8412553061706957799468) (lf 12147990675) (lf 12147990675)) (node (lf 3959857203) (lf 9150621013826612281444) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 7969876235535350530084) (lf 66526963769429) (lf 66526963769429)) (lf 3227975)) (node (node (lf 981886983952629915) (lf 9150503893848021368884) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864796144299262110) (lf 1103496271069052996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383442500) (lf 7305793463174249873470) (lf 57181383442500) (lf 57181383442500)) (lf 1035933476472012864)) (node (node (lf 15235080355) (lf 128649974775862) (lf 15235080355) (lf 15235080355)) (node (lf 7047159879) (lf 7453367386077380771848) (lf 7047159879) (lf 7047159879)) (lf 1957999) (lf 9150395792063801491480)))) (node (node (node (node (lf 1335429) (lf 7822338305145354944536) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 9150566947541339553850) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 7969669056758351577100) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16040911023)) (node (node (lf 1302673) (lf 8486367050803601473564) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 981901273442500692) (lf 3288719403) (lf 3288719403)) (node (lf 131955422773452) (lf 936849887898239002) (lf 131955422773452) (lf 131955422773452)) (lf 17181687998)) (node (node (lf 84022336846697872777953286) (lf 981879283209945132) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680279) (lf 134699302060040) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033282596890) (lf 882796793409601574) (lf 50033282596890) (lf 50033282596890)) (lf 1116976279532273688)) (node (node (lf 6375596059) (lf 8634103146174271488052) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 6493929528659879837704) (lf 5033730115) (lf 5033730115)) (node (lf 127008761233574) (lf 972886378143219782) (lf 127008761233574) (lf 127008761233574)) (lf 125351037239307))) (node (node (node (lf 13221568645) (lf 8855419023669752184856) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 9150503900445091135552) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 7305676342096147333132) (lf 44535388921925) (lf 44535388921925)) (lf 141303419117745)) (node (node (lf 3288473609) (lf 1080949679992864796) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 9150621005030519259220) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 972878685319921696) (lf 14698569923) (lf 14698569923)) (lf 3178765)) (node (node (lf 14563877015) (lf 918833285130797108) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 1103478676735262756) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 7674737340853250474026) (lf 14967070927) (lf 14967070927)) (lf 98965106982964)) (node (node (lf 35736342732825) (lf 981890277923356726) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 7231844327605877866504) (lf 55531042086981) (lf 55531042086981)) (lf 60480320979018) (lf 702645108377616408))) (node (node (node (lf 1122313) (lf 7527046286976412385308) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 1080969471202164800) (lf 129204227498147) (lf 129204227498147)) (node (lf 936861435992506508) (lf 7969876222341210996748) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007219)) (node (node (lf 1812127763) (lf 8412526040109193527340) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1035953265466703968) (lf 11879686289) (lf 11879686289)) (node (lf 14967054487) (lf 7674611236765148987428) (lf 14967054487) (lf 14967054487)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 864790090944610356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 1103500667773452336) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 909834889216999492) (lf 15504023779) (lf 15504023779)) (lf 126450682740747)) (node (node (lf 864779649745649816) (lf 1026937269984591926) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12027736546106338197510) (lf 7453250292487068925960) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1071985919098699946) (lf 9150359763266782461976))) (node (node (node (lf 95117487743109) (lf 864776894657511452) (lf 95117487743109) (lf 95117487743109)) (node (lf 26391299309580) (lf 8412697194487219961932) (lf 26391299309580) (lf 26391299309580)) (node (lf 13893198023) (lf 936849887629803542) (lf 13893198023) (lf 13893198023)) (lf 8121024600)) (node (node (lf 12147990681) (lf 8043645201829859950636) (lf 12147990681) (lf 12147990681)) (node (lf 12550840499) (lf 9150666050922397696102) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 7969930278730879074340) (lf 66526426865689) (lf 66526426865689)) (lf 3342667)) (node (node (lf 18143888236557) (lf 8486457135990288580660) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584096) (lf 1103496271203270726) (lf 4362584096) (lf 4362584096)) (node (lf 125909316706469) (lf 7969885260326791331908) (lf 125909316706469) (lf 125909316706469)) (lf 1026932871938015243)) (node (node (lf 1351717) (lf 1053967664244621366) (lf 1351717) (lf 1351717)) (node (lf 7047094341) (lf 882780300735184904) (lf 7047094341) (lf 7047094341)) (lf 62129856897071) (lf 981868287690719256)))) (node (node (node (node (lf 1597575) (lf 9150503878454858579992) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1116994970223116346) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 7453178237092054122508) (lf 120410282221763) (lf 120410282221763)) (lf 62129856913457)) (node (node (lf 1433735) (lf 9150503880653881835548) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 9150566961834990714964) (lf 4228243499) (lf 4228243499)) (node (lf 131955422757008) (lf 882790196339834906) (lf 131955422757008) (lf 131955422757008)) (lf 2105585)) (node (node (lf 10268893331) (lf 1026915279752134700) (lf 10268893331) (lf 10268893331)) (node (lf 531458844581576742) (lf 1103478675124649996) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 122610245001371) (lf 909818391173873702) (lf 122610245001371) (lf 122610245001371)) (lf 94561624227851)) (node (node (lf 10805829787) (lf 8855473082258443518004) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 675614717875765256) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 999913473465630800) (lf 66527500755045) (lf 66527500755045)) (lf 128649974775819))) (node (node (node (lf 1351813) (lf 1053925882802733080) (lf 1351813) (lf 1351813)) (node (lf 96768164659336) (lf 8486457142587358347328) (lf 96768164659336) (lf 96768164659336)) (node (lf 43985633099844) (lf 765688909446594572) (lf 43985633099844) (lf 43985633099844)) (lf 9445818464107209818288)) (node (node (lf 9731940489) (lf 8855464061865049227292) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 1026940568519573594) (lf 35737416605713) (lf 35737416605713)) (node (lf 5906276434) (lf 7969876233336327274528) (lf 5906276434) (lf 5906276434)) (lf 3162383)) (node (node (lf 12416458905) (lf 1026919677798301748) (lf 12416458905) (lf 12416458905)) (node (lf 32438948806682) (lf 1103500666968145956) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690018385) (lf 909820590197129258) (lf 53332690018385) (lf 53332690018385)) (lf 1053941275965161483)) (node (node (lf 53330676293657) (lf 1080969471201902646) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 6272631650169745866760) (lf 125908377182403) (lf 125908377182403)) (lf 131407546245323) (lf 8855139800492854706200))) (node (node (node (lf 10268844169) (lf 8633850931400998748188) (lf 10268844169) (lf 10268844169)) (node (lf 129205167022243) (lf 8855464081656258527296) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 891789699013197836) (lf 1695823) (lf 1695823)) (lf 134155586912434)) (node (node (lf 1728659) (lf 918828887084285996) (lf 1728659) (lf 1728659)) (node (lf 132503030833297) (lf 1053968763756265568) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966907031) (lf 7969786163542802956324) (lf 14966907031) (lf 14966907031)) (lf 3260711)) (node (node (lf 102814874558611) (lf 8855301945472603127860) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 134703463465030) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 936857586492899398) (lf 15772475619) (lf 15772475619)) (lf 1026922976333217803)) (node (node (lf 2617548835) (lf 1117009263874179126) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 7969786148149640167432) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726061) (lf 7527082313574408159256))) (node (node (node (lf 95118293049477) (lf 85768349859868) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 1035940071327137868) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 7969885235038023893014) (lf 16040714439) (lf 16040714439)) (lf 1153058410180837560)) (node (node (lf 14295670937) (lf 8855301941074556616748) (lf 14295670937) (lf 14295670937)) (node (lf 12550824083) (lf 1103469878763061256) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 828759099599880230) (lf 8120901657) (lf 8120901657)) (lf 3252619)) (node (node (lf 2147721228) (lf 981883681256456244) (lf 2147721228) (lf 2147721228)) (node (lf 141300197744825) (lf 134703731245130) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074083391570215076) (lf 7969930296323065118788) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1080976068271767563)) (node (node (lf 55528357404677) (lf 1117019159478976566) (lf 55528357404677) (lf 55528357404677)) (node (lf 7046995977) (lf 891787499989942280) (lf 7046995977) (lf 7046995977)) (lf 132507192090799) (lf 1053925882802389016))))) (node (node (node (node (node (lf 286731) (lf 7822284261949826400280) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 8412580091001303466042) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 8191291192222633558024) (lf 1663051) (lf 1663051)) (lf 16175194287)) (node (node (lf 918820095555379332) (lf 8412553052910864777244) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 8634103159368411021388) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965261) (lf 828753601236353050) (lf 7583965261) (lf 7583965261)) (lf 2007277)) (node (node (lf 810733705035399300) (lf 8633995055385167888428) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 434226) (lf 1103486371437723656) (lf 434226) (lf 434226)) (node (lf 136354006204568) (lf 936849888703545382) (lf 136354006204568) (lf 136354006204568)) (lf 702645113813434392)) (node (node (lf 1302559) (lf 9150566944242804670516) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 134706147213416) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 1071964470836527172) (lf 57731273252903) (lf 57731273252903)) (lf 1117009263874179079))) (node (node (node (lf 872488965) (lf 8634031073187070640152) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 9150620990736868098106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 7674584201973245181964) (lf 129207314768067) (lf 129207314768067)) (lf 62129789599792)) (node (node (lf 927837191354318982) (lf 9150539909450900865052) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 1117009263874277460) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 7969732118148251156512) (lf 1745107) (lf 1745107)) (lf 3195139)) (node (node (lf 18143619768329) (lf 8855464070661142249516) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 134702523662358) (lf 12416622745) (lf 12416622745)) (node (lf 120410617757850) (lf 972868785957175334) (lf 120410617757850) (lf 120410617757850)) (lf 1026915279751708683)) (node (node (lf 12819095707) (lf 102261024309302) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 7231817306008113594376) (lf 14161633475) (lf 14161633475)) (lf 66528037642341) (lf 1053968763756265483))) (node (node (node (lf 188423) (lf 8855464059666025971736) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 8412697187890150195264) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323595) (lf 909828289194442764) (lf 130306155323595) (lf 130306155323595)) (lf 974899)) (node (node (lf 11879456905) (lf 9150638988642703196188) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 8486529214475047567450) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 7969903254934091546656) (lf 14295916741) (lf 14295916741)) (lf 3211543)) (node (node (lf 119309428072601) (lf 837768493180338228) (lf 119309428072601) (lf 119309428072601)) (node (lf 104466155454634) (lf 134701315325990) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332622901280) (lf 882802290967740464) (lf 53332622901280) (lf 53332622901280)) (lf 102258474139659)) (node (node (lf 106113677910169) (lf 1026932871938015286) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276964839618) (lf 828753600028393480) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407411962027) (lf 7527046284777389129752))) (node (node (node (lf 614411) (lf 8043591149838238384156) (lf 614411) (lf 614411)) (node (lf 1053944579064422562) (lf 9150666030031676768320) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731147) (lf 972854492306014220) (lf 7449731147) (lf 7449731147)) (lf 8121147495)) (node (node (lf 10537345171) (lf 1053936877918666796) (lf 10537345171) (lf 10537345171)) (node (lf 8855301943827497320592) (lf 1117024657037197408) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122059885166742) (lf 101166076461092) (lf 122059885166742) (lf 122059885166742)) (lf 3211569)) (node (node (lf 120409073868947) (lf 8412634130898297126964) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 134706147819630) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 999913478834339920) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 105559559241739)) (node (node (lf 15235063971) (lf 1117012562409111606) (lf 15235063971) (lf 15235063971)) (node (lf 5973352519) (lf 101164197412872) (lf 5973352519) (lf 5973352519)) (lf 15906676909) (lf 8486313005409049673752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633941001194523066392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 9150539925943575281722) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 1071931485487693832) (lf 58829979639883) (lf 58829979639883)) (lf 16040943823)) (node (node (lf 253963) (lf 8043645193033766928412) (lf 253963) (lf 253963)) (node (lf 1062944631225090188) (lf 9150621000632472748108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 7453250302382673575962) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16040845503)) (node (node (lf 954862087519223940) (lf 8634031084182186917932) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12148170917) (lf 1103496267042521096) (lf 12148170917) (lf 12148170917)) (node (lf 51683154083914) (lf 1071957877524906022) (lf 51683154083914) (lf 51683154083914)) (lf 1026904286984699928)) (node (node (lf 6375612447) (lf 1080962874132398132) (lf 6375612447) (lf 6375612447)) (node (lf 1153027619828400288) (lf 7453115184498247565320) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407143297191) (lf 7969930297422576746566) (lf 131407143297191) (lf 131407143297191)) (lf 1035947767908483083))) (node (node (node (lf 9463472261) (lf 8412697165899917639704) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 8043699256020504772672) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173263995074) (lf 7453232280287582666764) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 141303419363537)) (node (node (lf 3288473613) (lf 1026906483659112476) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 9150611997831264501844) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 7969786161343779700768) (lf 1794259) (lf 1794259)) (lf 3350935)) (node (node (lf 10805780631) (lf 9150638997438796218412) (lf 10805780631) (lf 10805780631)) (node (lf 136902151184537) (lf 1103489671583268896) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967070927) (lf 7305793452179133595690) (lf 14967070927) (lf 14967070927)) (lf 98959670804491)) (node (node (lf 14966841503) (lf 1116994970222805046) (lf 14966841503) (lf 14966841503)) (node (lf 5704884293) (lf 6125039683181291503624) (lf 5704884293) (lf 5704884293)) (lf 1925227) (lf 1117024658043895920))) (node (node (node (lf 1237127) (lf 9150638986443679940632) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 9150566950839874437184) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 7305793435686459179020) (lf 114912724033677) (lf 114912724033677)) (lf 64877763379250)) (node (node (lf 14027202705) (lf 7822230229749414133804) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 9150621008329054142554) (lf 16174686383) (lf 16174686383)) (node (lf 14564352199) (lf 972865487422292000) (lf 14564352199) (lf 14564352199)) (lf 3244315)) (node (node (lf 50031738724379) (lf 7527136372163099492404) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 134701583761450) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 936853188446388286) (lf 6913040483) (lf 6913040483)) (lf 119852807667723)) (node (node (lf 106113677861009) (lf 1117004865827602486) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 7969741112153366380552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1071986469458690218) (lf 8412490000317058220056))) (node (node (node (lf 81000833945388945089052676) (lf 8633886960198017777692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8855392030659290234956) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 828753600967917590) (lf 14027448519) (lf 14027448519)) (lf 66528373178456)) (node (node (lf 14295474323) (lf 9150422824656682041388) (lf 14295474323) (lf 14295474323)) (node (lf 3959873587) (lf 9150639028225121796196) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 882795693897973796) (lf 53332287332377) (lf 53332287332377)) (lf 3293511)) (node (node (lf 981886983818403986) (lf 8043735278220454035508) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581121) (lf 1103500669115629636) (lf 1581121) (lf 1581121)) (node (lf 57181383442468) (lf 7969930293024530235454) (lf 57181383442468) (lf 57181383442468)) (lf 1035933474257109003)) (node (node (lf 12013887651) (lf 131948912312374) (lf 12013887651) (lf 12013887651)) (node (lf 5973270537) (lf 7674728314962298044424) (lf 5973270537) (lf 5973270537)) (lf 62129856929895) (lf 864774695634255896)))) (node (node (node (node (lf 1597573) (lf 918817893310365720) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1026922976333529146) (lf 125906229502117) (lf 125906229502117)) (node (lf 113813212455107) (lf 6125012663782550487052) (lf 113813212455107) (lf 113813212455107)) (lf 8855513644349823500462)) (node (node (lf 1433745) (lf 8855301932278463594524) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 8412697198885266473044) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199888) (lf 7674701303260138422298) (lf 114912791199888) (lf 114912791199888)) (lf 140753462083774)) (node (node (lf 10256524826167014998022) (lf 8634058105779951190060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638307581975) (lf 1103512759717183496) (lf 34638307581975) (lf 34638307581975)) (node (lf 423388398255423514) (lf 7453376409769309945894) (lf 423388398255423514) (lf 423388398255423514)) (lf 1026906486007955484)) (node (node (lf 4228112407) (lf 8855464075059188760628) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 828744803935240200) (lf 5033746499) (lf 5033746499)) (node (lf 130857387475110) (lf 936859780147445834) (lf 130857387475110) (lf 130857387475110)) (lf 126452897726560))) (node (node (node (lf 1155205) (lf 9150566928849641881624) (lf 1155205) (lf 1155205)) (node (lf 12416589961) (lf 8043735284817523802176) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 7453250294686092181516) (lf 44535388921869) (lf 44535388921869)) (lf 1153054011731837136)) (node (node (lf 5435957257) (lf 1116978477548699676) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 8855491114249139077204) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 101165808025632) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 119307817394327) (lf 954862082686631988) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576050203) (lf 134702523777060) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 7674755355251759988778) (lf 14967070879) (lf 14967070879)) (lf 1026919677798285323)) (node (node (lf 53328528777241) (lf 105559559241782) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021381) (lf 7305631303900850290696) (lf 55531042021381) (lf 55531042021381)) (lf 60480320978986) (lf 7822122132363240767512))) (node (node (node (lf 9739988966106397196292) (lf 774704904257503260) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167038635) (lf 1116998268757999680) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027697804) (lf 882782499758440460) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1859795)) (node (node (lf 1237139) (lf 8633886968994110799916) (lf 1237139) (lf 1237139)) (node (lf 16174686381) (lf 1053967664244621408) (lf 16174686381) (lf 16174686381)) (node (lf 14564253847) (lf 7969759141945038684196) (lf 14564253847) (lf 14564253847)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 8412580087702768582708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 134701986414640) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 936856486981271620) (lf 15772459235) (lf 15772459235)) (lf 131948911968267)) (node (node (lf 864779649745617040) (lf 1035944469373550646) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893165251) (lf 7674611221371986198536) (lf 13893165251) (lf 13893165251)) (lf 16175177963) (lf 810731499434704920))) (node (node (node (lf 95118293082253) (lf 918820090991263772) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741830492172) (lf 8634058123372137234508) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966972619) (lf 972878684648833046) (lf 14966972619) (lf 14966972619)) (lf 141303956054201)) (node (node (lf 14295474329) (lf 864785692898099244) (lf 14295474329) (lf 14295474329)) (node (lf 12148170915) (lf 9150666053121420951658) (lf 12148170915) (lf 12148170915)) (node (lf 8120967257) (lf 936838889426518052) (lf 8120967257) (lf 8120967257)) (lf 3342673)) (node (node (lf 2147721242) (lf 8634031088580233429044) (lf 2147721242) (lf 2147721242)) (node (lf 35738289045536) (lf 1103500669249847366) (lf 35738289045536) (lf 35738289045536)) (node (lf 1099008066820260036) (lf 891820485338775620) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1035940071326973963)) (node (node (lf 55528357404707) (lf 1080989262411497526) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436383241) (lf 8781532959386884407304) (lf 5436383241) (lf 5436383241)) (lf 132507192090855) (lf 83569326604312)))) (node (node (node (node (lf 1335443) (lf 8043735262827291246616) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 8486529196882861523002) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206375243971) (lf 8781343810401557757964) (lf 129206375243971) (lf 129206375243971)) (lf 62129856716849)) (node (node (lf 1695879) (lf 8412670146501176623132) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1026937269984690260) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 7969930273233320935450) (lf 1728595) (lf 1728595)) (lf 2105537)) (node (node (lf 10671562903) (lf 1035922479141093420) (lf 10671562903) (lf 10671562903)) (node (lf 531458844581576726) (lf 1103490769752735756) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 120410684874907) (lf 8781559997477323096102) (lf 120410684874907) (lf 120410684874907)) (lf 837764092583575563)) (node (node (lf 10805829783) (lf 9150620987438333214772) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 5903651732698609958920) (lf 15235326147) (lf 15235326147)) (node (lf 7047274597) (lf 1071971067906293840) (lf 7047274597) (lf 7047274597)) (lf 136348502524000))) (node (node (node (lf 1613957) (lf 1080947480969609240) (lf 1613957) (lf 1613957)) (node (lf 101166211170440) (lf 8634031095177303195712) (lf 101166211170440) (lf 101166211170440)) (node (lf 43985633099788) (lf 7453277316283856453644) (lf 43985633099788) (lf 43985633099788)) (lf 1153054011731607728)) (node (node (lf 10805715085) (lf 9150611967044938924060) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 1035947767908532314) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547396) (lf 882793494874718240) (lf 48384216547396) (lf 48384216547396)) (lf 3211535)) (node (node (lf 14563942553) (lf 1035926877187260468) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 134701181108260) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 101166881767472) (lf 53332690018337) (lf 53332690018337)) (lf 1080962874132037643)) (node (node (lf 53330676293649) (lf 1116998268757737526) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377247941) (lf 6493992579054663139336) (lf 125908377247941) (lf 125908377247941)) (lf 131407546245291) (lf 9150287705672744402968))) (node (node (node (lf 684626317392527492) (lf 9150359765465805717532) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 837765199746654370) (lf 9150611986836148224064) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465223) (lf 7674755338759085572108) (lf 5436465223) (lf 5436465223)) (lf 2040053)) (node (node (lf 10403111059) (lf 954857684640120876) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 1080990361923141728) (lf 12953460881) (lf 12953460881)) (node (lf 122060287918278) (lf 792723701350400036) (lf 122060287918278) (lf 122060287918278)) (lf 3309863)) (node (node (lf 120407060603027) (lf 9150449850652492824628) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 134704134553680) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 972886383511928902) (lf 15504007363) (lf 15504007363)) (lf 1035930175722176523)) (node (node (lf 2885984291) (lf 119853210615862) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 882806691161735176) (lf 5436399685) (lf 5436399685)) (lf 16175177957) (lf 7822230218754297856024))) (node (node (node (lf 112710479093893) (lf 1026906483658768412) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577771) (lf 1053954470105055308) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 891795196571336726) (lf 16040845519) (lf 16040845519)) (lf 136905573990584)) (node (node (lf 12147990661) (lf 9150449846254446313516) (lf 12147990661) (lf 12147990661)) (node (lf 837768498751226002) (lf 1103472077786349576) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711885013) (lf 855785095410728998) (lf 16711885013) (lf 16711885013)) (lf 3187075)) (node (node (lf 10805813403) (lf 8412697181293080428596) (lf 10805813403) (lf 10805813403)) (node (lf 106115691323553) (lf 134704133898320) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820014244) (lf 8191291225207982391364) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1117004865827602439)) (node (node (lf 10773132750418740527108) (lf 1080992560946430006) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047159889) (lf 8781541966586139164680) (lf 7047159889) (lf 7047159889)) (lf 16175194343) (lf 1080947480969265176))))) (node (node (node (node (node (lf 548875) (lf 8043645190834743672856) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 9150449853951027707962) (lf 125906229436579) (lf 125906229436579)) (node (lf 50033081294923) (lf 936823496263729160) (lf 50033081294923) (lf 50033081294923)) (lf 16040943847)) (node (node (lf 918828891648401540) (lf 8633913981795782049820) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 8855464088253328293964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 828755800259641370) (lf 62128917192781) (lf 62128917192781)) (lf 17181868268)) (node (node (lf 954848893111255172) (lf 9150503889449974857772) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 3557179428) (lf 1103489669972656136) (lf 3557179428) (lf 3557179428)) (node (lf 1794139) (lf 972878685722574886) (lf 1794139) (lf 1794139)) (lf 864774700399067160)) (node (node (lf 2214846491) (lf 1026919677798645812) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119024) (lf 6051162634893771505672) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 7674755370644922777670) (lf 61029808136231) (lf 61029808136231)) (lf 1117009264881107028))) (node (node (node (lf 2483101701) (lf 8855392002071987912728) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 9150639005135377612858) (lf 12416508069) (lf 12416508069)) (node (lf 981897982156300482) (lf 7969732107153134878732) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129386946608)) (node (node (lf 1187857) (lf 981870487116922908) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8486529211176512684116) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 828753601639006240) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 48930482233367) (lf 9150611975841031946284) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622837) (lf 1103489670912180246) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 7969786166841337839658) (lf 999919527894007962) (lf 999919527894007962)) (lf 1053936877918584843)) (node (node (lf 14966579355) (lf 1026922976333217846) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 7674539163777948139528) (lf 15235375299) (lf 15235375299)) (lf 7584161893) (lf 1080990361923141643))) (node (node (node (lf 319495) (lf 9150611964845915668504) (lf 319495) (lf 319495)) (node (lf 58827026571307) (lf 8486484164185122619456) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 936849886958714892) (lf 114912724082829) (lf 114912724082829)) (lf 811091)) (node (node (lf 14026940553) (lf 9150666010240467468316) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 8855464095949909688410) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564368581) (lf 909815092638990368) (lf 14564368581) (lf 14564368581)) (lf 3227927)) (node (node (lf 7969822190145161576584) (lf 8412553066105004310580) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454618) (lf 1103512761730449446) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332622835744) (lf 7674737344151785357360) (lf 53332622835744) (lf 53332622835744)) (lf 105557411676171)) (node (node (lf 88521223381137) (lf 1035940071326974006) (lf 88521223381137) (lf 88521223381137)) (node (lf 954875284410613892) (lf 7231871349203642138632) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411765419) (lf 7822194189957278826520))) (node (node (node (lf 1155085) (lf 810733701276532764) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 954875277631717452) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 6051252714582900473878) (lf 6375989319) (lf 6375989319)) (lf 8121147447)) (node (node (lf 12147957907) (lf 1080958476085542956) (lf 12147957907) (lf 12147957907)) (node (lf 1466419) (lf 8634112179761805312100) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7305793448880598712356) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 837756402579759250) (lf 8633995059783214399540) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325103) (lf 134702925938750) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 114361558171728) (lf 1876069) (lf 1876069)) (lf 1026926277217255488)) (node (node (lf 11476983971) (lf 125351037239350) (lf 11476983971) (lf 11476983971)) (node (lf 7047094343) (lf 7674701293364533772296) (lf 7047094343) (lf 7047094343)) (lf 15906480301) (lf 8633886957998994522136)))) (node (node (node (node (lf 1106053) (lf 8855301930079440338968) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 8634058113476532584506) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 5903633720499123699724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040943791)) (node (node (lf 81605370723245044590002182) (lf 864776896805077020) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 9150639015030982262860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 7674611231267590848538) (lf 132505178595533) (lf 132505178595533)) (lf 17181819102)) (node (node (lf 954862087519273092) (lf 8855392013067104190508) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622757) (lf 1103500665089097736) (lf 12416622757) (lf 12416622757)) (node (lf 51683154083866) (lf 7305793449980110340134) (lf 51683154083866) (lf 51683154083866)) (lf 1035911486239457304)) (node (node (lf 2080595991) (lf 1116991671688233012) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 7969624018563054534664) (lf 1597507) (lf 1597507)) (node (lf 130857387704518) (lf 936857581124190278) (lf 130857387704518) (lf 130857387704518)) (lf 1117012563415990362))) (node (node (node (lf 1122437) (lf 8486484142194890063896) (lf 1122437) (lf 1122437)) (node (lf 12416589989) (lf 8412634137495366893632) (lf 12416589989) (lf 12416589989)) (node (lf 1053962173398212802) (lf 828755799320117260) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507191877809)) (node (node (lf 5435957261) (lf 1035913683048071196) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8634112170965712289876) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 882806692772347936) (lf 1728707) (lf 1728707)) (lf 3178761)) (node (node (lf 10268893321) (lf 9150666019036560490540) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 134700912672800) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 7453367404769078444074) (lf 1827035) (lf 1827035)) (lf 837768490630152203)) (node (node (lf 1318945) (lf 918839882200645686) (lf 1318945) (lf 1318945)) (node (lf 6778626117) (lf 828750301493461000) (lf 6778626117) (lf 6778626117)) (lf 61030076801099) (lf 6346382606463792283672))) (node (node (node (lf 1368199) (lf 9150666008041444212760) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 1026926274868412480) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 7453367388276404027404) (lf 130306155323533) (lf 130306155323533)) (lf 2007267)) (node (node (lf 7674638256168252833928) (lf 8043591158634331406380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 9150639022727563657306) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564352151) (lf 1071944679627227168) (lf 14564352151) (lf 14564352151)) (lf 3277083)) (node (node (lf 50031738740763) (lf 7822284277342989189172) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 1103490772168654896) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 972881985465417790) (lf 7181475939) (lf 7181475939)) (lf 9060483126)) (node (node (lf 7084274890716363292816) (lf 981901273039798326) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026937276964839556) (lf 747672311913824264) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1071986469458493610) (lf 8633850929201975492632))) (node (node (node (lf 81000834017446539126980612) (lf 8855247889082935050268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 9150539935839179931724) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 747680008495218710) (lf 14966989007) (lf 14966989007)) (lf 8121139304)) (node (node (lf 14295670931) (lf 7527136367765052981292) (lf 14295670931) (lf 14295670931)) (node (lf 3691405347) (lf 9150666049822886068324) (lf 3691405347) (lf 3691405347)) (node (lf 8120901717) (lf 7674737337554715590692) (lf 8120901717) (lf 8120901717)) (lf 3162443)) (node (node (lf 981886983952621714) (lf 954862083492184116) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356162593) (lf 134703328591940) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531914428452) (lf 936853183077679166) (lf 55531914428452) (lf 55531914428452)) (lf 1053947874981527616)) (node (node (lf 15235113123) (lf 136347495694390) (lf 15235113123) (lf 15235113123)) (node (lf 7047012361) (lf 7969876220142187741192) (lf 7047012361) (lf 7047012361)) (lf 62129856929871) (lf 918817891968008216)))) (node (node (node (node (lf 1204359) (lf 8412634115505134338072) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 1053944574500405306) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 6272586616372495335436) (lf 120410416455883) (lf 120410416455883)) (lf 1974385)) (node (node (lf 1695889) (lf 9150449837458353291292) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 8634058127770183745620) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 7305793443383040573466) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 15973728446)) (node (node (lf 10256632915856673923078) (lf 8855419034664868462636) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 65425170161687) (lf 1103472078054785036) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066955) (lf 7674737338654227218470) (lf 122610245066955) (lf 122610245066955)) (lf 1035913683047514123)) (node (node (lf 6375596055) (lf 9150611980239078457396) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 7231799291609604079624) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 1071967769371410506) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 126450683084811))) (node (node (node (lf 11074117765) (lf 1026904284635856920) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 954868680561950784) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 7674611223571009454092) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731837104)) (node (node (lf 3288604689) (lf 8486529180390187106332) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9150639019429028773972) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7305793446681575456800) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 119309428007063) (lf 981883680853508148) (lf 119309428007063) (lf 119309428007063)) (node (lf 34088820293674) (lf 1103490771363348516) (lf 34088820293674) (lf 34088820293674)) (node (lf 1827023) (lf 7969903260431649685546) (lf 1827023) (lf 1827023)) (lf 1035926877187244043)) (node (node (lf 53330676293661) (lf 1026926274868150326) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 720650714149552136) (lf 117111747289283) (lf 117111747289283)) (lf 60480320782378) (lf 8043483061248158040088))) (node (node (node (lf 9731907717) (lf 8412490002516081475612) (lf 9731907717) (lf 9731907717)) (node (lf 129204361715875) (lf 8486529200181396406336) (lf 129204361715875) (lf 129204361715875)) (node (lf 1062962225558880396) (lf 7453376395475658784780) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1859763)) (node (node (lf 1269907) (lf 8855247897879028072492) (lf 1269907) (lf 1269907)) (node (lf 106114751766673) (lf 1080989262411497568) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005383) (lf 765702103586127908) (lf 14967005383) (lf 14967005383)) (lf 3195173)) (node (node (lf 102815008792731) (lf 8486367063997741006900) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211743) (lf 134702926594110) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 972885284000301124) (lf 15369789635) (lf 15369789635)) (lf 136347495350283)) (node (node (lf 864779649611399312) (lf 1053958868151468086) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15503777987) (lf 7231916385199915925512) (lf 15503777987) (lf 15503777987)) (lf 15906726117) (lf 6862999526919656341528))) (node (node (node (lf 112710479126669) (lf 954848888547098652) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299260428) (lf 9150566957436944203852) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040714443) (lf 7305793441184017317910) (lf 16040714443) (lf 16040714443)) (lf 140754200461528)) (node (node (lf 12147957893) (lf 8412580083304722071596) (lf 12147957893) (lf 12147957893)) (node (lf 12148170899) (lf 1103458883646619656) (lf 12148170899) (lf 12148170899)) (node (lf 6510288921) (lf 972867686445547556) (lf 6510288921) (lf 6510288921)) (lf 3342687)) (node (node (lf 17594132414476) (lf 8855392017465150701620) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362469408) (lf 134703462809670) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820260004) (lf 7674755369545411149892) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1053954470104891403)) (node (node (lf 55528894275619) (lf 1117018059967332406) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159877) (lf 7674737322161552801800) (lf 7047159877) (lf 7047159877)) (lf 16175194347) (lf 1026904284635512856)))) (node (node (node (node (lf 1597587) (lf 954846690329395224) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 8855464078357723643962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314784459) (lf 7453205258689818394636) (lf 129207314784459) (lf 129207314784459)) (lf 62129454063665)) (node (node (lf 1433759) (lf 8486457122796149047324) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1035944469373648980) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 936833391868379162) (lf 6107603027) (lf 6107603027)) (lf 17249018097)) (node (node (lf 10671546515) (lf 1053936877919010860) (lf 10671546515) (lf 10671546515)) (node (lf 531458844581478422) (lf 1103496267310956556) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 122060489244874) (lf 7969930279830390702118) (lf 122060489244874) (lf 122060489244874)) (lf 864785690750451723)) (node (node (lf 12819112095) (lf 8855491096656953032756) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 6051225685288554807304) (lf 13624729795) (lf 13624729795)) (lf 66528037642343) (lf 1035953265466703883))) (node (node (node (lf 13221798021) (lf 1116976278525444120) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275464) (lf 8855392024062220468288) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336164282380) (lf 7969786150348663422988) (lf 42336164282380) (lf 42336164282380)) (lf 1153054011597390000)) (node (node (lf 11879456909) (lf 8634112140179386712092) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 1053962166686449754) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704925252) (lf 7674737335355692335136) (lf 5704925252) (lf 5704925252)) (lf 3244303)) (node (node (lf 12416393353) (lf 1053941275965177908) (lf 12416393353) (lf 12416393353)) (node (lf 105015911276699) (lf 134702523793446) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 7305793455477668479024) (lf 53332689952801) (lf 53332689952801)) (lf 1116991671687872519)) (node (node (lf 87045020344130017658339344) (lf 954875276826345526) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 828752500516749320) (lf 117111747289221) (lf 117111747289221)) (lf 130307900334251) (lf 6641602569237720039448))) (node (node (node (lf 106507) (lf 810733698457960476) (lf 106507) (lf 106507)) (node (lf 1053937981860438178) (lf 8855473088855513284672) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6376005711) (lf 909804097522712588) (lf 6376005711) (lf 6376005711)) (lf 2007269)) (node (node (lf 12013723795) (lf 981879282806997036) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 1117019159478976608) (lf 16174817457) (lf 16174817457)) (node (lf 122060287918230) (lf 855785095276511268) (lf 122060287918230) (lf 122060287918230)) (lf 3162411)) (node (node (lf 120409073885339) (lf 7822338320538517733428) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 134704671424600) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 108864000032838) (lf 15504007331) (lf 15504007331)) (lf 1080966172666970123)) (node (node (lf 11208532131) (lf 1026940568519524406) (lf 11208532131) (lf 11208532131)) (node (lf 5973270597) (lf 891813890416492552) (lf 5973270597) (lf 5973270597)) (lf 16175177933) (lf 8043591147639215128600))) (node (node (node (lf 112711552835717) (lf 1053928081825644572) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1080976068271931468) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 7969930271034297679894) (lf 1712209) (lf 1712209)) (lf 1153058410180837560)) (node (node (lf 14295474309) (lf 7822338316140471222316) (lf 14295474309) (lf 14295474309)) (node (lf 1482805) (lf 1103473177297993736) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 882806693175001126) (lf 14564368537) (lf 14564368537)) (lf 3219847)) (node (node (lf 10537361549) (lf 8486484157588052852788) (lf 10537361549) (lf 10537361549)) (node (lf 106115288670369) (lf 1103512764549021776) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 936856481612562500) (lf 1892455) (lf 1892455)) (lf 116557293027412)) (node (node (lf 11611185315) (lf 1117021358502264886) (lf 11611185315) (lf 11611185315)) (node (lf 5973352457) (lf 7674755336560062316552) (lf 5973352457) (lf 5973352457)) (lf 132507192058063) (lf 1116976278525100056))))))
set_option maxRecDepth 524288 in
private def p30124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad46ec4ee78aaa1742772c5730cb53b8e04a809306d53b8662b858518bd3b7e23684949dbb0bac19b437b86f61a1a76dc397078d3b6601083c89daf0bb419c4ed58cba1a1a769c01d04353b46075820100453b3e09f8e909d9b17442aa856304353b2e0f2821a9d9311ec6e44ec78cc619741984ec580623a42160c36b056a1a3a08ac18f01a60452125c2930582092a761c5d90d0d3b061a783729d7f0e5c1e54ebd9c9e045275dc06304d2077436f4eb9873a0e6c32d4e57852a02b4014826f1cad3ade06584949d6b121421d4eb38aae008a758c49f1d270eb425c46df85261b7a72bc05f1cad3a3e02f8e929d1b017c74646c1808e1b020c3c0ab030d39f60178e909c97062472542c3852e0b0a08cc29d0231379e0288e8e8dff017c73e46fd87fe379a02ac04300a905460308150843b011c10e406f80be01ba125c0630495054e030815282ab01840aa406b80be01aa208c06508210f4e02483d2822b011408a4117808a045a089c0450225103e032840e88270194209406d80be01b2038c05f00e11bde243843a8d771bf435d46ef8dfa1bba374c6e90ded1b5e37f86d69c0719747014df9807637e233fc65d0cfd371e0638dc69d5f032c6e945778cbe15da112c04f04490f6e02883da8243013409045758cbe15d22bec65f0af915e632f85788af7197c2bd44c98cc21322188c663062119e632e86788cfb197433e4ead826239ea6f1c6631bc5368e0278da28dbf1b7c1254eab8cd21932754c5e30d0d3a9e2b080229d4b04b40ce86dd809a1b72751c5e705111bd60c88e770dea06fa73bc191008e0c5473b4ea182460176016804b0176017274fc0cb09313a762ed828a9d371a6c34a46f38dd21bca74cc0d700453a5e08e84e09b8b00cc6e24e9588f2165a749c26f015a38f210fc047043d3a46025805c9d1f033423680a48d6f033418bc46f0149003600683170d6d3a36731806e9d170b2c0524e89859a029235ec0c10105023e04786bd0de31bfc3784e878546029216dc2db01493a1606481d09d0700e40424e81809e0a9405241198322018408c4e7f806e022a08cc0d3062a046273ec02500dd1bee24880a48d870abc13246a78d86023a18bc6fb0d4d0c4e18b83130c991aee35d808e8d831b0410f4e4780760c3c0a181048df3010c71d42c386de0b0a373c6f90dcd1a96006808f1c8e1a9273dc0d50db1398e731808e9c931af40474335866a023c72481509cf30aa431a46b18d621ada73bc0d3022539d615182648deb393c36a46ad8d5a1bd2739c1e705560992738c49f1cdf13cc25d4e6d85d60c126f6c47b09c91b7e36f8ded057d39ae175833a9cd3035c0b74e678b3619ba726c0bd1c99399617583389cb7127c3264e5388e2029271cc0bb1cb51b860498e388db301340d481208d8f1bec36c46b18df61ac208cc04502311afe17583028d53032c0ea4119811e1afc35486c702310b063708e53058137960178de48d6b1bfc35a4187830e05cc047806d1cc71aec37e86b29cc303042268e5f8072021a72ec0ad04de0b0272dc02d0105216642c886b03f222da356c08f0d5a1b0a72cc6bf011d1bae37d86ea9caf01ac15f8e558d6a394e37f86e49ca311ac0524e4f8df61b1a726c1811c71392e02280270162049471dc055011e38ec35746cf8df21b3a365c6ff0d9539263658e478dfe1af2722c08f0d7e1aa436381148dbb035409046c98d921be436d46ab8d561b72721c54f0b65390605c81be8d831b7404786ab0d8138fe15682609c7b0afc04786e31c771bf435d4e39806a020a71bc2111be938d634d85fd0d2119ee33084fd0cf538ce0f481eb0cb538c624485429c5f0734716c2dd07190c060f983009c5701dc22c4e2987561162713c6650b4619b2712c14d02e9388e15b83709c43197434f86788cef197434f86769c3f07940114e1d893e143a70dc1bb06e538660db83729c2f11fc31a4e158d421974195867a9c27197433b4e11868e0d2417c825e9c1f383432d42cf85c60b3c0524e0d803a007c2b24e0b83de0abc12f4e09839601dc0c14e07855a0972702c2ab04bd126e2f183bd08a1124e24980970935380e34c86789a87004400f83c698a7314c1378d429c03078c0f0834a9bff0d1c1a581e11bfb0ab412f4dfb86c20d1a6fcc30d01b204126e7c39f1b9d37de239839f085d37d63318321062137ce09680d5020937c66f88df30b3216945464df39522166c5454df195122a1c2cf8a829bdf37bc60183e717f137be6f38c0707d62fda6f6c6fd0dc537ae34e86869bd3025c05081d09bcf0ff41f28bfa9bcb012c061813900b9378e17983109bc3027401141e583c6079432d4ddf88ea10ba6eec1450a09376e31a863f0552376623e80a49baf195426f467f8d4219fa0ebc13d0a09074e0eb809303a5375632e867a9ba711bc24c4dd181920b926e7c473084d373633182110af9370e1cc8dc29b9711b46e4c051072e0f6a6e3c46d0931371602580c700b9370e221846b084d086625784b10cb2194418882078432081c0114dc18cce36fe27c86709b7b102c28645bd8b7a36ee15782609b73079c12e4db7881616da6dac5e70d0d36ce20585129b63038c0b44daf8cce19c26d6c4a90956008a6d5c6711b5319141814da7857a189a6d2c2ed06a20cda6d1c1e7055608926d0c2bd04e1367e24284891501) (ReplayFast.packedGroup 6 0x41a46528051009641bc27a84f70a821c4c09d8bb4a0df3294028906900962fe45fd83f320ce2fa2836c5e701021162834c48920d20f9c1f28ca520d719cc3d650698d36012c1f383e907ba2fcc8348b130d0d41a600d800f0bbe17741e450678286131c2825065828a0752831c49f097141868268bdea0bf01440258bdf07ce2f9282ec2e92011416e2ee8574a0b30b641c6504d87d20fd46a84cc18bca1a1a63dc051009a0fa463d8125198132968268c6b8d32384a5e1cc6b17860494652505780a2013425284e0a0ab027404884990bbe1252828d0510d0d414e2f08636a0a3003c00c85e30bce086a827d04b0931413600b8501001e380c19384fd0215412e028804f0bfa16523b1c36107151c26384877f03761d8a824c5e5042a3dc67b88310a08f014402785530b251b0614a86c0a08b195432c81f0843f076c14f821ea08737841ed504188f60f6a787c69b1e1d40fe304855b0b1d40f62248399084d0d6e150835aa07712bc1d3865aa073036400982f5020918e631c86830c7940de20b852c9cd339a40c145c388ee170c1d38428a06b01a40bd50338bfa1a3a818c6650cd912f61d884bd0c8e15ba817c3b1205b153c2b5502b895a147c7c184e4a0531694813c56d0c8219ba812c19f1f35408e1958ffea043060c80fc035010d40762a98574a03716742a6856a9eeb15dc2ba803f1ee940662aa824f0b99405e2f685510b6540562f380810515404e5e28cff07c63402808ccf91a0616c4686500f84120a1a806c5290a8d402e6958c4904d634f2804c6690aa21932803c34f0d2140162428620a00715343265001890e150a7ffc6a10cf13ff61d9856a9ff70ecc25c4ff98bba1a1a7fbc5f50c6d3fd6333866e9fe70ba41824ff18a9e15b27f7c4eb1d653fb620585b29fd7127c27684ba9fd3129c2924fe78a52143a7f2c5010d3237527f1c5530cb53f8612485b49fbf0bb47e64fdb85da3f6a7eec6630d0d3f6e0a683389fb30d441b94fd789d636ba7eac2b70c493f4e2d2866c9fa313ac7d84fcf8a0219fa7e6c249066d3f2e3408fc983da07bc32d4fc78cb607bc1a54fc59e8a10ba7e1c1a50682059a7e0c0c91c893efe0648fbd8342029213cc2a304f23eee0f0825c9f7319943374571876215c27d5c04d1f553ede27d8dae9f6b153c2b74fb39b4608ea7d8c49f09753ebe15e83709f5b174c2ec84269f570144271431f88f61a3a18cc3190c8a0c7a2c4c4d107461a3c2c483da866b18742d883349f53009421a806c9f4f142c2074fa589a2163a7d1c03b02153e862c682249f3f0a9c1b54f9d893e36f27cdc2ad01493af62ec85cc9c8b067c05246cd808a39120a8c18f1d7a1b340a84f9980f20a2a7cbc57b0bc617940454f8388e63e0a7cac1a506820ab41b54f938682381a7c8c06908810a1614280bf010d3e3e0d785449f1b15342b64f8b84120c427c4c6a10d0d043e06b81668213043c00881089f0f0eac2604f858baa1a1a7c1c39f07b53e0627484c09eff017c0318f7d83f209d21e7c5dd0c7d0f161e28015079d3dee34f86869ef3111c2494f778182021a7bac399078d3dce17483029ee3195c2bd4dd5865e37527b7c05f00c61e027b6c4f50ce13dae35182df0c6d3da627586709ecf19542bb8575007e0e6c1e34f65877a15ea7b1c25506953d862d2866e9ebf15542e54f5d883e147a7adc5570ae93d661d584c89eaf057c2904f558ab2008a7a9c6a305be0e327a8c65f1d513d3e35186869d6712ec32186708f5306ec2a447978c8215aa3a9c5591d651c5e38b86990f521e5c27a87170d321ea46d787529e9b13ac25d4f4b894e147a7a4c15f1e8b12b429042db85920b6a79dc60501491e3627386708f030af413947178e2e1e5a3bac21106211db615a86928ebb09542e647378cbe1a1a38bc7750f021e347a2876d0e6e1d7434386511e761c5c0af852f0a413d1e2aa85769e8b1dd47a2875d0e6f1a1c03080630cc639ac39b4f458f021e341b08f438a5e1a4a3c0c77500c2019435587811e6f198434347a784aa0d123d2c2d90c751dd63ba8f370f4d1e7e0f0825e8eeb3cf43ba85d90bc61e947a0879e9e7b019402f8f3c9e83019403186ec9e7f0b441c34f3d890e10f279dc06100be3ce60db81769e6f019403185dd0baa1e7c3d286ed8a9e16e2355c49f0a25001602386ed0dd61aac72c8005043d3cd605e80a49e67068406583169e63156c2e54f2f98c2161c62b4f2d805a0212296c52d1e5712b428f4f29834603740b34f278bce115a792c5191b613c8e0d18f2182620482089c195062a044a773c5d71dcd038e0b3816b01c6147a19ac26903ba092a141c28306693c7e04081829e3b00940b9806c9d4f158c7534f1b8b12196a78ac5650cb50a0e1bf8e4d030200d414282831dd6198478a4f198c5e126273bc3a30742196a19ac18103a50a6e031829b06691b2618a8e770d92087278bceb9078d3c561c186869e2711b41ed4f11894a1322787c6030d1d3c3624f850c9e1701440524f0983560482783c5d90ba13c16306868e9e0715542ba4f018baa17dc2e74eff8c6618c43434efd8a9a15ba77dc0a9004a015277cc0a309293bde34e86909deb06b41b54ef38bbe3bc634d868686bf0d7c0524eef854e06b435b4eed8bbe1a1a6ecc1ad1bb13bae083810f01b20c422fcc5f901493ba675c83ca9bb3)) (q (ReplayFast.packedGroup 6 0xf4e174864c8723198432e85048373139c33941978a3605a209dc65109c9013e0c4804e82331a6c347405580be0194616404f816e1b32020c2bd06ed002e37483f507f6363a003c22f0aed00161fd8b6880030274048811900aa04ec0008707093241543828675000a012c0289069176a2fec0a1804f1792001c343862d17fa160c028804f0b2a18dc3ca870f0d461daa003c6330d0d001633a9055013a024424c8051009e0134025846700822f1c5cb8bf3028641a40cb8585176600145eb862f0b2a2fd48398794800b161414a80b7000a0f4c003800b0d8101062338675013a024482a8499009e0134025839107c22e6c0a19069032e2edc5e7906500a2013c025859517ea010414f85870f2a1c3c38183d30dd606e472c4705800204ec028804b0e091c1e09d800100a2012c385870717d11c2e3728bf307ba301a383cbf707e62fea382d04717bd1c06028804f0b251b961f3906e8d5b0f745f94675802e003c33186610286042a000c70d0e021b941fd800100aa02740488051093219d43568b7720d2330a33ac70d0e021b941fd8001027601540288c97013a024424c8051009a050c63e81250e0a19d427e8e3a8e0b050c385879d0a0a3d3c38381b70e0a0404198470d8dca0fec1fa800120fd1ab609d86ac8e031b941fd83f50002014482a8d8e80df09bc03746e5800204ec02886e50dd335c42008d748dcb014409d80011aa201540268c7716d20274048849920aa1b940929069196d1b960288d7502862da437287130cea1a1a372c5a30b5616a438787110e1a1a9e2ee901c8003000409186a707de0fa41f1813b00aa013435686e5024a31e2372c79d013202443728d11197233a40ea8381061e4142372c79d013a024424c905520d232f2356c051192d000609d8051192e01540a1811902760f8c1f483ef0d5a065c23386e91afe1c04028804f0082344c0008d450c5e16543728d848dd304ec1f183e907de027404884991afd1ab60268c788d4f0fbc1f483e30276027404884951afd1236356848c8a571a9c374852a981b09246d2448180a2013432a84e4827704ec02a814320ce19d4240413b981a0274048804f009604ec3bcc48b093104ee025813b20be1de45f0505f82760fa482f413b809601445ef813b1ab5420632c84e48d5f1abc5ef83f91aa11abe1f683df17b9015608c85291f55000605982950d761b34357800100a941e61f583f717d141ae8358d73080635d2835c3f920d541d61f183ef07da3602838c1f90611415e1f683ef07d23662372c5870e1d1b5e36b86e4a0972fec1ef8bf29dff17843434bcd979a2fe2687cb0f07d62c22606c01b001e198432f83ca8903131c71d84c709011e7600b800f0cc61984085477987de359a240c01b001e0f2c2f183c682330464652879d0ef2139c2408e270f2912063bc84810232343c652879d013a0244028804f0096165477f90470286141483a8bf307ba301c6068498a08f2f941f08bdc9dff1e74025906720ea2f92687c0510036003c1f48eff192e131c82383ca8ef3415c3bc4bcd97de0f846044779823232943ce877f09de012c3bc848100a22f346f78672979b02740488499009e012c5e68c09209616143ca4779823232943ce877f09de12041f7867289030464652879d00a2012c2408d0f0efe13bc3bc8bf91ae641ae1fd8d928ef33294028804b0a0a050c5ef904d0ef1343e2408119194a1e74028907120f2343c20085a3192e3bfc3ca4d0fa0f241c43308481023213fc687809d01220144835849920fe0fd46ba507f80a2363a835c70b00a2013463e8d75024a0fd4661906b1b1d41e608c8ca50f3a0144025907517f541c67888481823241c483e847f194a1e74028804b0efe13bc83c80510096419c2405071823232943ce907d0efe13bc83890670ef141c6652879d00a2364c83885a30f2941f62639056a0f71914182507997f241de83b83ff0802364a83bcd8d0806363a83ac5a30b521e5482387908233046483a85428ed706ec3b55075994a139c27a84e920ae1e1a839c5eb00a2013c2c085950e1e06ec7b5876aa0df0f845f64c0da0aa41ba5facc0d07c22fd2837c66120c9413e2a985769caf19542704e3b802e003c7ee810a830f01840c34d1182860264048804f1972344471d81d106fe06046a0836d02e2395c6284eff9dfe329404e809120ce41bc1f1904f1afd41be028809d0122413c6c74eff809e01442ca8ca5009a100c1fd83ef20de41c4833814318ee04948238efea0e302740488051209e3632837c09d012201448378b751b1a126482a9064a0df329404e809100a2419c5b48d71196e1264835d05520d33d3c71d50658c5a1a1a77fc7130b521c3271dc099012241926b5c0251c75343e65280510a0a131c64bcc9707f60f8c6af4c979aa20fbc6ac4c7b87c635523bcc0511ab60274048849900a2013c5ad804b09173bfc11f411980a2012c834811909032f7c09dc4011abd046609d83f508020ffc83484810906122c2448ca500a201348378123023231ec8338c77024a32da08ccca501320244028804f009a006c00781d103aa05f41c083790ef241c4330868720d60f2463b8d0f1ad6046464b47798cbe1a1c2f185dd0ef141ae2ef906aa0e3014400d800f0a0a0f2c6b9506f827610041ff9069194a41bc3398712a0df01440a18d928277) (ReplayFast.packedGroup 6 0x5a619c4bb1847192c1824c178292090c2028c1702f239ac44386ed1109305e0a48243080a09340b180a5182e05e43768714982f05e438c4161809a014427240178a3a305c00e801702ca05847cd8265055e1a5a60fc5b90c92153c19d8946982f3f0c34b8fc30d2617ac12184051f96008c2db8738982313ac27687ea97ab06dc2a44b8d89f219ca14dc20f1da106460c8829a8dbf018c36f47a18b363ee23cec3af20351b2614e86c88ef7031c73e477788fe1e72319c5db0c6501be014806e8dcb0fbc3724773a0ea41aa3b4c2a71f8105460698150858702dc1614197834e065a398c6a320b11c9e2ed90188e4716647c6472185663e8238fc0dd1e451bfe05486fe8dcf0bcc1a246db8bae3d7a31ec69b206518c61968fce8b7b069c792443d8b8a382a1e8c6990d210aae1558db886b734cc69883e317a902363bd8c1f010d015602a85d50e46175c3d187310bb61ca40fc808c843f00dc10d408d80be018c13a872880ab1c8c398872108621c9c02a87770bca1da202ac77300c2017c03287a11836018c61a86310d0617840f38055011a028c13083410d2a019402f85ff08f6317c38b858518ad02363b987a100be01943988721043e10f4046421f80be1dcc03180650f4230d42f081e70bba018460d87310d06025412f826103c20d0461182e11879023602f806518ba0f4462b85e100c630d43988683011a308c0f0825f055e0a8c31e408d80a2017c0318065186a17840f3805500c2306c341808d0b7a318462f863d0b060a8c743821f04c2068c0d286db0666304462586e7062a0d6a1e8c05f00c6019461a85e103ce177439883d11846078410d803107d22e321e8c3d100aa019402f83e9171a012c2de8f2f0b2a1c5a2dec5dd0bc2018402f80651836018c61a86830c5616f41578341014a066c38f47a18e621c8c393872108621e8460b877698631e6c3ad4c2f885610a401083a51eae098a60bc7310e42019402f8c17087a1dcc02f8063186e1cc43908431186211dc2398c3307d22e246278c2e991f0f242644c4f846a18e2618c05f00c630dc2148399073e30c41ee8c32983f004c00a825f014610a260bc7310e461e840f387270e4210c460f80a3055e10a41cf8c16983f079c390843104be0084214847708e6305e03280630b2a305438b47938d061a3a3b9c7310e4618c439387210862313c3b98777182e030405e80bf0e4e1dcc03280630bba307c69c8d35195614fc7a08792983f02540f3825f04c2078460f4c8d8c8e144a645c15f0a45313e39887230c621c9c3908431182e025c2158429002a0e94290877302fe022a60bc72108621e8480f4bd382be1eae290865906951e863b9872780be018c393479b80c2018c735477b812a025c12f8021085118c6391873100be018c31887278f561c9c2ee8f7d0f4118c639887230ef61e6c60b806500c6017c61a87210ee610c46278631017e0a1469a8e5f005a34bc1fa8bd2989f018c032805f186a1c843b984310d06313c060863d191317ac2db4c4f80be018c0328c3500c232340bf8088982f1e6c39887230ef61dcc0f38c17012a097c13081e105c2307e2ee868300c2019402f8c1f1836308c1a08c3d8e3e030c11d4c1f817608ea60bc7310e421c8c3b981e70f361dec2ee843100ca017c60b8c3d183e078410d8c5f006200fc5c683fb189d30f6030805f00ca306c0d381e700aa18ac1518c5f18c2097c2c1801903de1c5c74a8e86983f017c03280611836069c11d804b183218e460ec46f0929306623e8725855e029238fc06500be312c61e8c1f07160dbc392871e982f079c3908431010e004c016803704be0a8c11d479b8e621c8c39087730862018402f806308ea10a42158021002a0e641d3839f0a361e6c60b8c8919163ddc1ee8c8e982b15442dc479b80c2017c0f3825f012a0abc0438c1d183230542c385970e2d1dee390877308621dde39485e900ca017c0318275087e16e40f983ab0a9615e23b9c5e50bc21da67a087a28e4f1eac2f087268ec30084112472583f21da2391c7310e4a1c8479e8722887b11fc21e472380be018c3cd85db0bae1c8c7be87928eb3057c38547258e421c947a087591e7a1e4a3acc5e51e7a1c8a39dcfa51c251c9603280630b6e019402f806304e6187421e47218d06019402f80630e4a175c2f285dd0bc61ddc3bd87210b6e16e42f586490d2209cc1a782bd0ec23f3439d47258eb21a0c02f80630ee6179c2ef85d90e4a1e8c3d08273057a1da4030806500c616dc2dc85eb0c921a4419d83610eb51d667bf8d110bb6179c3ac4d118e4217647a087268eb33d043bb473b86c21d62398c73100ca017c39d873d090a10f239ac5a50ce51cc639885e30bb21cd239dc5d50bba1cd639d8f410e69325e1b0869098fb15542eb857698f33eb42e64c7785e60d1a5fec477055e171c30a4bf5895a14bc26e4bd78a5e3d125e7c03b02192f26162821a978f16942cf8a1c97370ecc7da4b978b4e16842d58aea8f3b0fa400547958aa6163a3b5c76b1bdd1bf63b58c070dfa30223b5d05720ed1c4e55983b315191c4605d8f2c8e1f00bc06a812f020d1c3648d83b312151c2e25385208e0f069c08747058cb63ae4381c55f00451bae351863a83cf079c70246e98bb2158420e85ca8d9b0354790467583be0892319c2550511119e0e4869d0711))) (q (q (ReplayFast.packedGroup 6 0x16dc2dc85ed0a963d342c78988942f26347eb8940941f0ee41e0842f0046025c050815b030603940ea49e1934616dc2dc85ed0a962782320c98512f619042dc4a0b8cbe1a1c34d8df7130225d44d0898b133e127c2758a0b20da11ac21783a70b1e3da44cc4a0b875612e24a4c65f0d0e1a6c040847717fa10bc2a983a50732196c83683430932032c0c148878486101461b8405048625243768887093e3c844cb8f4d130d25262028243110e127c79089a11e9a262a443c9810dda25f23d2c69d0d1d186600786190f4a221c4a48fcf1ce637dc1218405183e1bb45058c8d0b6e16e42f6854b0b2e28740a688b694172aac45d8f97143d25267e78e731bee090c2028c1f0dda2b1c2db85b90bda152c2cb8ac4910f003c30c8949141e3f3c5058243110e0d3c34b4a0b9f12090c74d8a0b144e127c25d84eb142d283e0078619141e252274dc14d1cd5283e7368a0e8f4b3f3c34d8e9b055a0994010842f0142123c3d2836a9f9f11dc15788a0991b32342dc4949801e18644a48c1f983e0994051842f1f370e9c7e94d31854634c260fc1ef03c215da4a4c243080a30dc4a486ed183e251c4be814d10d125264a4898110da3e5e0a686aa9f131a64349868f055a11dc450c265004210ba30cc76b001e3e2445086189ed3167c8184c57834603740b448a191423a546fb8243080a315c7cb85b70b7217ac2f6854b0b1e2a7c44f8f6914753e5e74a8aa311463da451f4c899b5e220262bc4050486228462b85b90a96191c3248307097e07cc1d5857a98af22846fb8243080a3e6c62b89770b6e16e42f589738bda152c2c7897298af37dc121840518ae21bc2db85b90bd617b42a5858f10d5315e20282431bee3a547e78c890d2e0d3c62b8939131a199c1b885b70c3619ba62bc243080a13ac0db8daf126e127c2dc8c570a9609fc224807f1f2d3f3e4ad85b70b7217ac2f6854b0b1e255a7cdc5b90b6e152c2a885eb13c3163c4ce48a19d2a278455088a1147a3da67b48f9a93c33f3c80c8edd1fa2278280ccc611f9d3f4e1cc85749f9f262c4d08fcb92ea3f0e2758fa09f373e6c34b4fa19b5e24fa7cdc47717fa10bc1cc901c9d2b0d8474a46199f121dac0078243080a3e6c30c8d391f413da61a78e188c8319047b44fa19f422ad455b8aa91f831694337866713ad3eb627587349f433e845718ad515c216947d5d07b0cdd3e864f0849f097613ac630cff313fd30f60a4876e93c32b3c7eb89e08c331a742028c3d186e31847d086190dda21a230cc6ed0b6e16e44cb89550c8213ac0db86189f431bb44ca4c61880a318244ece1911393226121840519113e6e3478477085e007c00a810c98c3268461e8c37127e13ac3338c609f13003c7904f7f836e05ea7bec54d0b3215aa7bdc49f097d38161688e049ebf127c79ec54d1d570ba47554f2f9b4608e20e2c1c5065a0e22792c12109c93c8632e86990d1e11dc21783a5074e3c923b5c76b1e413cb601182fb1e4712c432d476b88ee123c16a86388dfb1dac37e4f2185aa003c7908f229e4b196c19e86929e4309fc217839900360934790849108b13c8e007842f00360a3c12680791e430294772c3691a5d3b767f989ea9da3139c26e4e878cba3dea697c69b0d25003e697800e943b1bb42db8a1f0bda2872697c41b082e02047a48ed10306148425a8e87051e078401d8d2e9d0f3b7415180c904ca3a1c00981c102153b467a48417083605740ac80811da20a3c76e82d31d0d3b7600c809b04c93b460f0820b1a5d3a5634e86929c7719747c4400f801e3d12714c1e10af518662a486190cd937be168828e9a5f099404d8022910f3b744434c61933e3f4c4c94c578a9211fc71484b88f333fcc4fb46eb8782058e10b857a802f0b64375400f8292090c2028017001e315c0b187991a7234ba3ccc405048625144c585b90c920cea0b1c4170836058c3cc87331fe61d3a3ccc25102ca31840118791878211620b1c4170486101434d86990f22058c61e87991a7316e432483048f332b545718ae1205207cc62547918f321bb43c84d2f9cd6285a689c5a315a5003e00b800f18ad1c56106857a801f1c5420b8d13001e1a6c24c4c6184a205940b18023019a085c14747158e2a003c2218719841a15f238ac25102ca003c20b841b0e2a126404887188ecf139c7d5471588fe147420b8243080a1a8c2488163009a34e438a8bd50ecd1c666308022801f003c69784590a3a106c6f787189c1708342bb4e05841a0a3a6f7c6811f96099404d82a300460a3c0708ee49b7306d44054c17855e18e238ccd2f07951c5638a86ed0e31003e34083430a3a196c128816508b2105c20d800f0782305a007c3cb001e00fc62581629b0b169c8174d35836e32ae24485488edf06dc0ba47678ece1bb43b74c5798ae34bc6558417002e344c24c8f290d0e193c739902b1a6a18bc2c84d35851e078469a4d3989ce137a69acd3104c934ce0dd87b09a630abc31b4d2f80260044132809f02cd344e04a809304ca00740b34cab8e6e32aa688c1b714c932ae00b845908360f2a62bc0170a3a105c20d816504a205840b1802318ae31860668c5d84160a3a62bc459007e312e169828e802f105c20d844900fe01e400b4c3d930e1bb44c54163849a058c0524c3792e21bb44ba401784fe15f400b4c178902008a00bc067182e) (ReplayFast.packedGroup 6 0x42b62ef8e86a12f425c20281190bd642b2772c5df1dca02942488e2aa12f1a6c2029097130e265c7eb893aa18b003c861cf0f085543061d99062a17f264c4b3879d133138a62ac8e28a17b13a485c50bb8452164a85cc3b1097142de42e8e89117942d601f83caa1670eb4857c4e920c542ae0fc8daaa0ef3e6c83b842ea13b007412f506589d6279a82bcfb115913a260fc8ff090c3193c2c747378cae163a20bd0571551003e00786830d0a177c20b443f8d061a4a20bc6931e1e1a3c21485c3074a148419f865a801f1a6c39b843f0d363a2400781190c0a105c430878321553a261b48692801f1a6c39b843f001e427420290af20ca3a1c74450b189ce31aa744d0711d1224b2857c1190bd63a1c856ce431c2e1e6284ec69b082e427439c869306ce0da4855c0a5092242a284ec69b0c7a101434785eb213942a6170863ea13b390c84e50a7932e42962ce899ca147199449e4f558afa15dc1e08f549c470d3c71150a185be0e1a84fc1b706ed39e673c863ea13707cc2bb50998a02384a28ec51d0cb542464f7903112453bf617080a49d133fbc48f4e179d6613ac617cff313cd2f4e6d7893c916f1674817489989de36ba449c2e11d1121d62d4902e90b706dc0d987e0887f003c34d907f087e216c430890d13ae40c455448618d36101484b863d0d36101484d8aa690b71a6c83f843f080a25d484b897090a719a4733443f801e224c31e843f10c2214c44c885b117e22e41d981f91df9214e20288930c7a1a6c45b8e1710ea214a45bd09b116d2186449869b080a21844368e1710d1224e5e98f0f185d10fe00788932122003c44984050d36425c21f4f759fe6273221fcf75213201a41d6843ea1333fcc4714893880a224c202863d0d36426470b909d9322426e2a8868f0bd616ca84cc965212f3e64347507f9f3641fa43ad03110e942561d986ed087e09b45cd5091880a424484a80691fe610fc1d989f2a12b41c454250919fe62392847cdaf126542362758daf1191385e1d98e430bd6385c21d50838d3e18d2828c679045218da4e4c85b117207e47b9887e920b24144e4903183f23dca7e7c49d097534c6698825e9eeb3fcc4e24adb80d209d244fcad50f422b6a449c8d51326259c1d98069087d05de46a896700d205da447c04d09c9218e01b8084801f3a1c447800f1f9e3dd47e9869b0c7a1a4c82f834f10c625e44528a4111262a92431c863210640c4828889ea10728ec828c665206619c2818c37111260adc4e882891fa30ba41804863929e218c70c896e912706dc848837705ce0adc8418302911f003c7e9888f20a2224a7e1c2b70511224e7e189a0911f003c7e7905f0c7a40c47e88897111e224c842c4eb1c4d41a62f5868e9fa3003c7ba8fcf0d361a4c818834f0c7a10148498fd1210a22f444d88c31106153c1d98e430ad619a41749068a10b0dc415b828903e60c0c6d582e909d621ea7e8cfd110e140c67ba800f20be18f4202909320624214846908b9fe627ba842cfef211d40c6845908509d636bc49d893d0b3640c2849c2d51f8142460db834b068a05241a78f3906ea019c15b828aa11f4214184830503e60b9c146834b00ce05240bc5085930e42144b1508da11a29748428a32a11b06dc3b7817b0292019c1a4828b069e421a845c99712d642161d9843f210a3ed2844c0c10109421e15b8374a10b07cc033828ca10707cc1444fd190d21e844354f75801e3dd47e850698b060c6a7e1cfc313153dd616a869b20d210a41d38f74a0ff10a483bc46b08ee18d283ac34f06e141ce120906f8e220a3a835cf9b085141a623584770c75419e25a81650a4141967f989f2a0bf0d84697505988d610a282ac067051d407e23f863e9fa3090c0078fd3080a3a1c31e8fd1203e1bb482a9057956e1e8455750558dda41466308eb32067139c5fa501f8c7a3f448198aa9095a3b4480f5033982a3fcc4f84fd19fa240cc37690478f422662819c993182a2642814cc23097d407e80f8eb315d9407e2dc86470975406e241843aa03306dc24185489fa70e7c23984289fa3265c37689a09f9f057c29087ab0ca212d41d282511e9e10a404b80a11bc201ec0c180f103a93f0610682888e2b0e6438a4f998bd6390a7cbc1a909c905861a58345034a05a2007c417001e3b9434d8d2f06ce1a1c328816105b63e640524f8988d612627b4c1b7036620da7a6c0ed00453c86217846b08b13a6e0da85489b7336e44484e9989ea13ec41b4e758cc23bc269cc0d509bd30de26483991d31307e27f84c8944f36bc4f348a18cc237aa30cc4f51b5d16de34c8692825b0284090400f801e37dc30c80810b6e2284505816f0306289c096813d09c5289e7d1810b051e004c73a4a0b803a007c13280a3085d228604f80a111411dae00f8641802a042a2dbc619001e1dac32085b70486101469c464194163a545138c1f0c822aa260fcfc11569289e74a86411416289c56a8ae1129227aa513c4eb143a19cc2d28daf13e528766d789fc8c8309440408640910f006c4434a0b941616da507c4af0045282e7908c6093c3192c181497385aa0a3a4a4c5a51fe907060e080a48c8319041dc8a0f110f02742174641a0da11ac2ba83a7085d16de443865f0d0e37dc12184051e421a6c4a48a0b0c8225dc2db89730b71190632f86870d362784320849f142e)) (q (ReplayFast.packedGroup 6 0x2742821c83f09d220a2447c15b21d2410c4479106a237440c1a2409b8136441a88bc6271545221e0658e2a813b024404e88870932114283ec15b1bfd0e9e83e83a6926f36bc49b510189f61f821d3c78d074d42ee215875988ea11dc33f43a782021d647789101074e129407a84c921d2139c07680ff222e42ec88e89a312d61fac88d895ca1773a5429b84d1217544763388667128224cc49887d52237121c8675117931e24e48889116a23315442f685b4874f3bc488c83a702ed446607680f5094a178c24d845700ee1264050853708da3c9288bc6670cd944562d585a11339026e04d825ea22716ac4cf51118b562632887c4fd18d544368818346a21714a474a507d87860eec25290e920fa441a884c4a50cb5441e8818023220b056c6fe50e7a1ce2b0a881c2f905f6008a87bc55903e142ee34e83611dee42ec0be90f2a1770e2c1c482a921ee42ec30a5101894a03fc32f830505ce196c85bc001216d04b66fb842b025a139287fc361071143f62448da6a1f70d3c3494f219e42115a87cc4570182126287bc5570aa6378430a50f593da23847d789b48eb314bc3ac50f38d3a0d84708834921e30abc34850ef8d061a4221ec345087a196a876c9dd1b66270a778c65f0bba3bc2875c3bd073210a2874c65f05f2156432d50e795ca2a042058eb4a1bb16ac33950cf89ee1ea2863c1cb071542fe2ee8e869fab3f541c550b78ab2155c7a6509f869205246d9478d894a1e3283fc3fd08753dfe32483029eb3140433e4ae782f2247a557c2bd091229f62d58626946301a47bf49c98bd6188a45fc2bd213d22e615e8624916341d434b489f921a28f45358aaf057a121c2cf862690b3154c2bc480d890e2f523c6c4fd099119fe34c868e887f129486e43a78bc6221c32b8559074e37f421780d7014211ac8678168882f05f40b4432d877a0c1c32a878c860f0ef40bbc5e30ae9003e20b800f02ee431c21683a7085611dc6fb8f5f0b1e42fa007c177218e10b41d28df7082e003c18390dd18c10c1e8638177216d05e60fc8f7313d505de00784a70a4205243ac84170cc205e434f843f1dfe0c1c71d85dd065a19fc3f3886d131606d40bb467f939219fc4068ae70f9e06d40ba480d920a2a1233fc8bf14f90cb6281832d0cfd0c1e007866102f21a7c77f84a7087e14840a48759082e28c4183895910da262c0db8176860f129c290814911620c1c4e4443fa15a05e2183c76f094e296447c81f902ea0c1c0da8649101a15bc2818f5882f3003c21f800f0eb2105c86386610d3628c477f84a70a4205240bc8a8f118a298c42c8ae282f318f444f88b9094e14840a481789463177483f485990b224b20bcc76f02f228c403488f8916329f445888bf95ce247a45cc8bf0f4222e24ffd03113fd439627a8672a1c715642ba4eed8cc23bb220bc00f082e438627e8676a1bf07e47da50dd89fa137286dc22b0b2943660fc8306a1af27948188918a1ab157c32d50c3806a02fc0414417882e431c86150d383761512868c3bf08b1433e07f8023073205fc22c4dfd869637f41a350cd8cc2432e2ef8f4ea193120c2a150b7885a0e641d290b7001d431e0078e758bbe39d2862c4e70cd942de26484e71f35425e2738f10a10b0ff41fb83eb1ae141ee32b8344882f003c20b843f8cc210fc7a7478d8f1a132283bc5a9075e40b221fc361087d417e2ac9033840615da7cdd07b0ce13ce67268458882f003c20b886b8bba39d2429c559040a15da20bc00f0eb2105c253852110a621ac79c8f9b116a225c42e81f9216e3ed41d583f707e613242a481bb09fe1ef27cdc4a71f36295447e81f91d123ed41d583f707e613242a481b509fe20427cdc4a70a4205243b790909e73003c4298a5d0eb222f4253852102921dbc56c486b829221c44ae876f131d21660348f3890a7105c007885310d63e6c0078759094e148420280012066417c37687a109ce090c26483ab077e3ed461b81f310b20be4111855f03e140ce83b84f511593e6e8199085080a3e6a842ca4f09ea389c31e8a56a06710147cd84a70a4205240bc876f06120c1448d864904da16e2435c00f0eb2105c429886b1fa640ca841c4e7208d417e3d0905f1b5540ce81990778ce236ac332905f8c7a2162435c41710a6101400784a70a4205244358f9b145e2b9c47b486b801e129c290814910d61dbc82384e71b5636bc0fc88e0a08f129c2648399187b00f41e4486b894e14840a48c3d14f22b9c48d4853801e1d64823886910a618f4435485390a6217a823c00f080a411c7cd8954a08f101461e8f9b130d30f62538c3d0a413e6e72185eb02312b9e0348178913b178473a44178bc239d4007c00f218e43142ef8e8715ce227431e84169ebf17747cd489da18a42b444e4ee58bba420a714ce2904bd227682f889c9ccf274c74488dc802f178400b489d95ce003c34d889d148241dc57389b10c7a28ec3338e671471227634d800f20ee2b9c007869b2186221c20281190bd611dc302842f07323b943498e43069e227454e4eb3875e15aa573c00f0d3641dc00790c9001e18f484b904715ce3acc57889ff1ebe2b3a759c00f1bee3c3c21783a509ba139c7594ae78c7a2bb456a908515cd411e4c990471341432678790ad085541de2ee9076a12f425c00790c78bba1a6c83b50978d3643142ef8ed5212d) (ReplayFast.packedGroup 6 0x267c4ac8487117217ac635867f09ce439a284c78312da25dc4af84870816253c46682bd0dee287431383f71dfa14242a147838d321e0c4b088cf1306254424388b90bd617b433f897f0e77154c39d47838f0642cc4a688cb057a380c197837703761f6a50ec8b91b7a1eb62f585290cfd1e0e859896887430bcc71b83a10f5a0e9c3c18aa1113f456433389ea8f070e843d683a714ce0e843d687830422378c19289dd105613cc6d7478387421eb424f87830422378c1928e6f10291e0e3d683a10f0608446f18325143a227c73887ca943b39c4404489f857a45023c1c0f31ce220f21d0c2f31c6e0e82384c2af1ded0e863d682f301fa0e9c32f8709143a3fbc486878314d628f481984871172227c2f585910b1e196c11183a0943b0e9c55a84eb14391c263d6866b074e1c247f78e288e13441c3d683a720ea1c2447f8a2b057a08446f1832514f91c2607e83a7081608446f1832522861c2446e8dc10f8d450e4d88dc110091c261d382bd0dee0eac1bb85790e1240ca883c7ad074e41d407989d91b82209a83acfef0f5b0e9c3d6907521e6457c0a49142a0eb1eb417983a722a22b944918a55057a41d48a150fb9b7a14a487d83708f5b0bcc71b87ad074e455c53b8a9b15a22934243916501e620d21d0c3a1220d459e079884ca2cb13b43d45163857a458a3d6c2f31c6e1eb28afc3231c051eb617983a722be1eb48a889108f5b457c1d387ad22ae03cc414516391720dc42f5834f07a11eb68af87ad05e60e9c8a88a4122c30af446d515f9fd6455c859915d81e6206a8adc5eb11711eb617983a70f5a454455c47ad81e61eb28a7c4af0cb51eb607e91570f5a213c81984ed229e418a83ac14920ea31da8acc67109e603cc41d514186e20d3c8a0913ea1a713b4869515785e645428a9c475085545461938774a29f0eac8a4c2110af11e1e3c39134a283052463b513585e6178c89a815b01fa40cc2ba85770772081a714d1491535389e0a48e1c8ee30bfc88b9023111e1dc2536c15f229d1dc688b86991ea238a41d38e0318d61dc45368e26a1eb0d3c2db4e2789ce455c89284830a92150c0dd85290b6e0d3c1b8832f10660af43e44a6d8d323d4471386991ea2380c63590f502923bf48a984e71f6229b287ad1411d630b9c1824a6d94da1224867832f1025389e63584e71c0643d475884e71f6229ac24190cf065e20923b8d151222e0e9c71486991ea21dc463584e71c4e455e51a9139a2721302713d12518d6139c701832f1c4e20748aac483219d44967f989c08ee344940a486991ea23bf43b891539fe626ba77ec40b1b66144432385290b6617ac33f4771a24a055c63584e70d323d447d88e03065e1dc44098efd08fe433a8a8d1171c521a647a88c6b09ce380c8a88a4914ea120c2a481bb065e20c28a8d117074e38a434c8f5118d644940ab90f518d6139c8a88eb19d6228f28a8ce03000231ac273832f1dfa11fc2a481bb1d62209277ec5dd0d323b9431f8e790c063bf287ac4e71f6229aa876d04f0cf200fc2a983c7072e089c2c94edd857a188a714d1172046445c7148edd111e1a647a883a71fe627444e189dd21ea127c1a78dbd0a5216da714d11718d6139c34c8f51074e17747149125029245447f989d121da127c4ee5151954227ac55f8f7320c607cc1d5857ca29f196425a8dfd0026042a8a6cf7313d9449689285dd226a15dc8a5c2e706013d2684d8da0811b057c2a48543035e14a40c187ab011a148a714c15f0bba3d2471486590a4a3d7c8a3c475085138a61a58347055a38a288bc88f0139299e4858a67146e2a8c24285ab057a445a885cdaf1281439e2948542a11f143c2948692a0ff17748274a938bba15f253ec81311b706ec1bb46a791b6258a04ec09d0d4e0e9c88f8a7d12d625e4758898494fb1a9c04e83a7223e29f449b8eb1211d29f635383a7223e36bc49a48db9d6225ea353c09d074e29f454986a711b629dc82ec4e91c4f0eb426048db89d23ec2353c6a709d60eb489b46a789d61a9c6d789c08d4f13ac6d7906311b60eac71389c70d4e272c24485ab1b4e150c88589ae95272a4c540912115862b8c82e83ad1b7a439c294863c9527451c7f9911c94fb0e9c5498a7d1fe6276a53ed07f14fa452630c89ce94fb13d46d789d711ba102c2418e270876150c4ea83ab0a521a9c74a89d913620af453e507f8c3226fa549ca67154a27445498aa10cce102c338907f0cdd451e6d789c31d62277283fc3f720fd45164af90c912dd450e5409121158636cc5715141a24a37fc6fe801300420f1c2bc513f893e36ca714ce2904be44f60098021078d44ee019823a991b102c6465139875a28b289bc6710c8612e289ad1251bfe15da899c40b087544c6109857ca06715642ab9106911f14bc7a444818aea195c2ac8345220e1a2c240409d813a2f5c8958001224a178c2ba857707723804883409d82be3d442f1912b013a0ee444780012066441a871c4f120853d6e27a8a9e911f195432b85590aa6223c04d868b068902760af912b0bc63bc404e90e31eb6441a897c6670cca2752896cdf709b91e462f1807d0f2144ae2f1801500fa0f04790512989d212e282ec9ef15be448482e8ae2a24f13a44f751258cae15646fe512389ea28da890cac3093e2a9288fd11f131e13a44bc511f89ea13bc4b7511d89de)))) (q (q (q (ReplayFast.packedGroup 6 0x90c34885b90d36103455c8da1008207ec0fa81bd0d4917a647d8a408627244452089db156e153c2f48de311f603cc1a7882918ee06ec189871f02fe05f41bb8c0f04de319a2f4c911156e0bcc33181f31bfe05246d9851314de17a47798ab891f703cc1b988f9837620a247bc2430bd616d2386c2f30a131b9c28481e11be919ee6d78938887f2b8c5618923102e2a021d0c605059e431c052408da04610fc046801b13ce0e8454e81010e190e8621f808d003619ec53c8ad5111e2aec89f814907421c3233dc08d003610fc4f3808d003610fc527891b215a2b5c15e888f157619ec8878a9c8cf7127c33d870d9fe6261a33dc371069e31dc0a48699211d10fe046843f123e0e9c0bcc179131510fe1d3808d0cf6223c00d843f0f06244c481870d1216234e8589062887f03d421f47838f06234c5cd881703f225ea469c9632062270a3c1c8d312dd19ee04690ad074e1e0c33d88f911ee23ec47fc5a71d1123ee6c2896e8f070e9c04690ad221e1e0c47cc9211b0a242a3c1c78311ef263455188ef83f223ba3c1c5a70f0523be1d88fb491ab007488247839d12254c3c1898c91a7242c81889d0919f07e439148cd89d238c221fc4a509fa1e3401e83c901da0e5c21f8f0909c1232e01d8ed2903313f47094817881642523fec4870a911fee27690c08f1f0af445c853f06ed1e061a78fae8ecf07cc188474b848610ea2f4c405057a09dc0338da11f6a16c41d58767117112060338780813b3f1c6fe408d8cba006c34c808d0d0e177c24090f306c23a540a4815f07a214a404e85eb0c6219ec2f4878f0e962b1c4228feb15551d2e3a589171c3a243a3a5c1f90e962a643f7c4e90f9f0ec4260478f8912151c0d78fd48e97278428745e98cba1a1c2ef85e9130638744bb45e98bd225f470e89708cf71a64195867a8bd317ac32044819fca023434c865d0d0e177c00d84810bd21d2c3f787cf0f1e21123f7c6990f1e1f423e7c1f91ee627f43fe8e891f6a0fcc867474b8e961f3c28187cc8f9f12248b1474b8e961fec2d38489219e1fbc3e7474b8ff6122486787c71b0a1f3a2f4c481011a1a6432e86870bbe006c2f48a5b11f640c44dd45e98902006c2f48ff3136d17a62f488f9102e23e43a588f08bd307e418186490b4e15b2240c08d0d32197434385df003612042f4881911961e3c3f448cb9032232c46991610fc5232e40c87fb102e235240cc95912aa256c40bc5a70fdf205c81645e982021206447808d0d32197434385df00360e9c24085e90fde26543a489828fdf1fbc3f1848922c91fbe3fd85a70fdd1fee2d387828fdf235481788d28f070af47d7834f13920f423b3c47f08a51d2e6c288f68c8312242d386208bd31f744bb85038912433a240c95912aa253c6c2895a8877153c2da432388fa1a4a046c01b011a43cc74a814902be14a4318809d08760c8c24085e90a0620922f4c48109d24322240ca8514ea2064535849f09da42e2191c32309022084534850389ee4322240c4e921921d2c539432386461e0c3f78efd121240c44e7443b8d32197427e86870cee17a2191c4e91c3a0c8c86489c120622402191c4e92192258204ec36105e60c8c373850903c20c42046c01b013a1d9c0468a8514b22aa424190cf0a06210a046c767013a0e9c00d87fb0c82120424190cf0876232c466815f094e02348418524919b03d441648cb911e2a5221dc483081610ec1d5878d1fe6274a240ca690f8a140c2404641945e28e432088cb111e2912465c40b0876205e1d5878c8ff725c44aa89650906433c3c3c0f50fc51dc62ce8f8c8ecf02741d387670ee21e1c4828483219e1fec40b80f51219205e0fc8f730a06275a3fdc7cf20621fea3c3c96712ea120c3bfd0cf01ea1f9a3b8c95911f240c44dc4767813a0e9c00d87710ece205c24183af0efe433c7da81f918d6139c04687c90a0624223bfc483219e31ac273808d12da140c3ef47678ece1e1c24183af08763ed420281f911e223cc0af8fe88ee31dfc3b888178f8a1204281895f0fdf26fc81888fe8f8b1a643c7c4f70f1706ec2a285291d821a4a3bfc78b0efd140e2818c6a8f171dc43c3c8ef206226ba3bfc94d0ee3120c1d79132813b0e9c7f2809c8ecf223c4a8453b8a7610ea3a4c4e9096f0ec4831409d896e006c04e87490ee21d9c416915514e51dc6859874b9fd6205a3a4c74b0ece1d244c084e9122a07e425e47498ee2120c86787df0e921f223b8d12512c11d9e4a88ff313651d2e24f874b076644a23a5cfeb090119062418a2e813b057c536809d1eae14946fe853305f61904214474983f22e6a240c8170fb61f1481887ee874f0c9c70143a185e637fc1938de2813b004c00e810a813700d4085401b911e026c1d08f510d3202741d3801b0efe44d204dc01b07423d4434c809d074e026c27a80f309ee20a204dcf510d321e1c89a8daf0e91006e1d08f510d32027400d809b07423d4434c809d0f1644d204dcf510d3244d43c78fd70e95006e1d08f510d3202747a8912b226a006400d809b0dce1a2c3b380192256006c04d8f510bc6418c1d5848087433bc41d046a781421252284c3610dce1c2412f43a1874e1dc41d091170a12262c4bd896312de263424f88cb0c621f8427886a69197234434c8953057a43ea284d0230a111e0e3ee84f722891426284896711aa) (ReplayFast.packedGroup 6 0x3d41798daf12621f540dd87350ce2151488586650a5218f449e44a18392061a1d0c4a10b5e10fc17390d9011a1cac34e836121e63a5477b81570a6e17ac1d08641125d128625085ae8bd30f5c2c744a1887e0bcc04688d906c243cc74a8ef702ae14dc2f584a10b4e09d22d7c43f05ce0c1421f804f111e03d41798653011a23644ae87eb130a06ec1b9834f06ee0af44d18ef30d3625ac348840b1f3110fe2d7843f0bd23fcc47045e9a0e216ba2dcc65b0b63157438145af8b62139c2d7843f11aa013c33081010e66129426480ff0e0a1e844c445b1809e16bc21f81010cf516be21f808d07a6263a288cdaf11c910fe21f84f5087e14262d4867289471a8c850443f809e10fc206c661094a103221fc04f094a03d4330808d07a6128c21f44b78a5241a2251c30903f23fcc474443f91b225743f581bb06e60d3c1bb843d057a1a4434d89a2881b0d8421e8ef687a7040402743578402083c011418786523d4a0a8c4af0aba196a027c04f0036061c0a88a9d1132279a0c3c1510036013c1ab8186876b16ac4fa435789d6006c6d7888f06333ec44ef41fb9cee13920c3c61913a50546027808d00362ab400d808d02a205e63cc899682a3006c0468ad902a243cc079815f108e3fac56441518cc6006c046892715da2b6452e888f1592127c0a88c770dce0524121913f0d56387415c8a890b5e3bcc3c78aee82a30d3c1b981bb01e6211a027c88f009e054418c818721e60d8474a8ef70292055c2948537076a05e470e891282f305e42f5869d06ae10341d0873320621d3a0c3c31902a2223c027818703f6247c46889130a9e127c470866707a507ee027818702a207ec83889390f42199c4c4866f1c6a16944c641fb830e013c0bc888f009e05440c381fb0f060d3c7d7840d0bbe41c43d0873309022622206c9ed206226320fdc953206226d20c3c04f030e23840a8804f030e223c4898663063225244908ef31206430427980f30f95061e18c8151111e013c0fd8c770292061c43a8abf093e143c29486930d2e1a6c2f58ae10b4a3b720fdc88f030e227c1a786631f5e103477981fb09e610fa0fdc1fb1b5e270a21fc43f102e03cc40a443f81e620aa206c9ed0cce19c427980f31079061e0c389b4876b0d843864319809e05444e881878cce16a43374151911e013c0468ac3224205440468ae30a9e061c63b86e70292090c15cc50f063216d20a8c04f011a05440c3d091131d0546027808d154a223c046836114aa198c1a78923087e3ebc7798ae4809f223c0278151030e0ae4275908d076a13ac6d590630ad219ca1dacdaf11bd0d5e2d282748573013c0c384eb02a2223c15c84eb096d0ae68558936830f013c0a8888f011a061c15c88d9125a24642a7849f11d20f4c334892b1c6a361449742b9830e023402781510572128c1ab840d102e0ed447789a312d61a6c77986930ca614a47138346876b0af41bb849f0769128e02782b9093e43cc74a81491fcd128634e87410742268a1abc08d02a225740fc8f7313790ae6046888f02a20ae20c3c08d111e013c0c387491231061e046888f009e054415c840d111e0d3c1b081870942153c40b8357205e128c0fc83b10add128e2ef874109024292250c9a320622802240c69b0bfa18f431b8eef0c690ae686b8984830f061c15c840d93fe268215cc49f05720af41ba83b5897606bc24f853d0a82387428688b9029216c4240818286af25ac81889cc857323fc4ae41879f5e29320a8c2f302a20ae40c3431b8dde1aca15ccfad09d6198c4478daf03f63ec44f18ef3138107ee1d984c0830f223c046818718ee1b9c15c8149123207ec34b85291c3907ee0fd892c8573061c373824318ee0524046888f05720c6c5678af5093e1a6c847431b911e10ec2f586970d2214a434d8e1d15a10ae663b8149111e36145318acf093e143c02085290a7e456c34b41878cc6223c046818712320ae44978ef3120e1fec07987d28573061c0468d85125907d629b868e830f02341a781f5030e40ba13acff10c4609a421d41f594c60dcc0dd9166830f0d3c44786630a9e169c0fa837106e60d5c15b82b9037616e421d85eb08ca103434d8ef30c721a3c23f8529030e15a4137844122b9061e5cd8fb504ea0c6c3be83b5030e3872206c0f3109d0d5e179824306960524331837106e609a45cd831b093e0c76287853d09750c6e5688ef314ed07d65268a651de6205c519404f811a006c0fa804f063a275c18d890c863b0c7430c88dc863b0c6c49a85a91ccd0c6e6d79031223d013e179804f02a30d84284404f83ea013c0a886e70486198c44786191362275c4e786ed081626fc77989d90b4a43f218cc529057717ac34b404f809e054646e866701e636fc3e3404f869e05440278daf09f203cc412415193620dcc0dd80f30fe1013e44782f3069e0d5c33183330cce37047a0867102a2127432584a30942027418e831b06e20dcc0a482950a7a013c206851082a3153c333864d05de3d046e081710ce21e84250837106e60aec0d8853d0a1e14340a8840d0d820c62250c0f310090d5e4e78daf09f203cc40e41f5811a24440fa897906ab07e4189cf7313b507d64478a9b156e07d434e83610d221b9c0fdc5eb0e9507d64ed82f30cc62adc2a787890f0a24445208313093a128c25085e9069e0d541ab86e7087a)) (q (ReplayFast.packedGroup 6 0x202481185ab107d43ee1d58440a1eb154c0008af5107a365c4049023107e43c67fa87f49b2f0af43e58d8b841a17942bb4d898186074239dc6990e7619fa645c3bd09912a1623e8a84929b181c33f46d7883e322a15fc5390d2507f60d3894c83bb181c2c8402781660a4c0ee802704d20afc36b81fc8033008400c8013223528be33f8eef07a100b60168a2e806f00dc7bb4d1d89d6418a68dc03d0991147628e834a97b317945ec41978bb609541a483450cae03840cb85d09a2b178c2be432386461852638c69d14fa1a4a5edcbdb1a3636242c38d9697b72f6c68a85811a392f6e2c285831b152e4e5c9812b024a31c25c9cb93024e2f6a873c01d0209438e3be8104a1b304c478450d79f920972071c1a50682038a85cc50702d142ae7e48e06a14b179412f509580224252850c1a702cd425600f83c8a123008400f82fd1d71423e2f28574a11b00bc08550838186075283acad3154e13ac57550698732451a821c5dd1ed5389e2eb8e26a06717841444fe98652128a7f3c41f0a493f5e15986749fab139c6d74fc7807e086a7dfc32704220c4432b86790d0615da7d6c5dd0422417c6e68577073a00f47ccc0e700453e3e347852f1ecb11d42134f578cb2137a7a9c911124613b43e94f418ab6164279dc0331d21314e2a78c530ad93cae16c8efd8d460e2a769cddf22593b1601f89149d8314bc7954eb198d6139c2a2852921ea0dca737c259049a006a18bc0c7009606b418b4e6784c209740f785ca9c53031c60e4e278aaa1732705c5f70c6d36fe24385469b7b17dc2e64d4f9a0e0c546a74db38bc237aa693c55b0d4133ae0f9823a99b7171c2144cd59dfe006a664c3e31afd319e256852f09c9314e21d81f304860a2261fc5f70db51d76350825520f51a862ed875c838b1a840e24c398d3a43fa1d0c69b074130be0408f268dd7179c37547198bca1c62613c5e31ec901be056806e8edb1a643b648538bca214a607c13301b90b1e16b82c701492f7e01e8d43020d1db63b6868e97b308348274bcd8c261a4257ac5dd0903120471a4ae7807a0f1a55ac43319912aa60658e52809f1a44157804f069203840b44375857a0dd2550c6031e752a161548fbe94fb0d941b180a494eb13bc27a8aa094e71734155859694db1dcc5e64a6b9f063c4c2284a6989c2241426f4a6787b217fc2c74601859a180431c4a598bba0f048984a2f8176021a50ec557077615d24ffc57d0aee155c1e349f3878644c24f0c143028208fa4ebc0c7047d1e1648487849393066c0b749c1807a042a4dfc02302b644324d7c4af075126064b7906312f525fe146828f059209924b6c3bd08b12586134837092bf0aac2c8495b8bba15da4a6c1ad068d24de49b8d27187e09b466d4937926e09a41378c38926f309c1358cd48e3f057438f493585460982498c2a305521732353c0930d4d03760d180dd0241247e0d2816e922f092473549158732008a487c2d9051d235646a88d8921b0e94213490989ea4472482c47907b5240e5ec8d4107c6351a480cf13208218e20acc1590a411e3e31f878f0c6d23ee50686bf12f123be075820691cb0a942c848df872e209246ac94b0492268244fc3e708022f7a43ac4cb03c9210e2bb8657062120b62bb85570ab220ae0758022904b0bd417b8022902f248c27489108f5702841ed44cf899e196a3c7c47109291e26871904309ee2a923c3c08108a91e1689389da8f071e0c52084e914a91e0e27791228efb036479141c7812e02840ea41c1838e07023a7c5550bb6382a3a5c0df09c11d2624286268e67120c399472b80ea060a38fc4b50a411c562aa85db04aa173438f872b0e291d0624189688e670eb42748d7a8e57176c12a8081041a0a3238fc15f0f561a341a4471584aa15542ed85d10b9a11dc38a842686bf0d741af470d89f61f72382c4ef09f61f1a381c4450d0d15c60fc85708e03138478484dc8ddf166c2d2899a8d8308fc76282388d67167457946ab86423d4a33dc735221516be1ab83108a230d841c5862b0d2110fe49781f9134510366298cea87a70da40ab834687430d9c302869084eb1c8c530408d8b3217b413a404f86ce43c41a2401b8742006c046804f02020ae66178986811b0e84046801b05722bb41e984eb09f22aa407a884287a7006c1d082b913e6006c04683a1057236bc57642b9887e13d41e982b90ca6195c35543d38572103402742b985720bcc027801b074210fc17383050a210ae61e9801b009e1984447843f0742129407a865b013a152c0a485af1fe626dc3fb84f90376386c3388dab06ee0d3c32188e304d20ae22d7c9df1b8220b21e9c04f087e0e8400d83d30a2324ec6d784f90f0d10fe1d0808d00360f4c0bc43a1874210fc179851115ce262a288c3a1087e196402785110b5e139c26480f5075619ec86f84fb0f9519ee027843f0b5e03d428883a105e644022d7c5af1d6210fa2d7c43f05e60e8433d8511811a0e8421f82f3131e248c17390d8874302341d0804f0a2203d427a84f71099144621f83a10b5e1acc173830303f21442359c5af07420234838892c8b5f0e8421f82f3011a3e844d043a1887e195c32983a10b5e13d4355c69d06c243cc74a86870d22055c29485371f1e0e2c154862b0c2a0b7438080a4825b454c096464d8d460b3c1c645af874210fc0278eb109ea) (ReplayFast.packedGroup 6 0x47a61588224a3cf06cc7124ffd8a9a3ff246fc8df0d25436625284c9007a0f2400f839709ba436427051e58bd645aa8f1c36111be3a528f0c4870c4d469e2eb91a691ff1a7447f4f7f8bd618747bf51df8a5e12b47ae4f7fa01a1a5a77ecf7f0ad9337e1678efc99a3334466f831518d12e3e0928127171d47767de85651c1a004c0824b898d3e2e228edd02323a216528ecca7d15d62a828ebc6110d1d237e34e8389070e2a14348405180a2237a8eac03d0ed60f2a8e9c013003a041a8e8c2b11de9473e00e8021227a3d541e551cd81fa03ac2d84ee9807a3ba28e5c30f1f45472601c8ee8a38f030c81242c185821a4a8e2c1311d5a0afc0904fa788c63e9a8e1c035030545de1249118941f036c507416184aa45dc38a8160a383178479b51bf81ae05a2844c035211146f605e91bb806a02128dcc663104a196a81ec5f7172f1a6c3484ae98ba20a3423b903c8d672e5c35985a90b462ba2359cb9715de159c5cb86b2a36f008412e8263055e1ba23bdc1410ef5375634f8dd4a36b06b471a51b38ea615e28d8c5db04aa0a32894c4870c4125ce2f0820b12e517ee34d82cd225117e62fd85f88bd315742f451338bce0a3a7dec01f002a041266bc92f1246121c4834823a266208a620c4751f7930a666b8c41185209a461d51af8d060e1a5fcd19b07ea2fe28d6c5e10bce125a722c0cd1ba5322e2528c8a9a5317942bd4cdd8d463f723c3c2e90de70c0463e46d18bb609542e846cf883e3c1a048c091110e032c76284548d7b17642f3801a8d731a0c20bc4510d7a115a207c19b01ae105a15ac5e70f0d054e15a8e448007117c05784350a16054c36886cf0de61ae4207800300d9335e66b8d2904da337266bc26f04d6335a8d5c2a90c5e0b928d4c07d137d397e20c85d91e6111262248e5ea34f15542bd51a58bb60a3a729c0cd1ca53e563d28f94854b0a9411251a38a4210ba8d0c34704c9394e1548e52a33f3f24132421d83160a5c35d4009801208728cec69b014a2a84787846f0c75466e8cd8bef07d235ea8cdc3dd07c6300a3c4c78909de13ec27a881e8ec31634159847b0ec20f6a8ccc4f309f22a728cbca0d09da286a8cac5e105aa45b28c9ca4f09d628e28c8c4cd0cb5463e33a82409ea7004c11247058e0a3d4a575c69b057d1c4e3898aea822f062408b4b79970a2ddc2c38b44968f00f408646c983b61b225a1cb430b0616145bc4b43968e16045a1518d807245427a0c5f51e81462e1a581a506894626063823aa30f24e447081f913cd461632d833d0ba1460e07081668d5b0fa4356518187e6363288ec02107953296652911ca2ff15447f64e05a0fe089411d4bbd8bca38125c5c24908752e2616a863680170fbc0054b8797122ef45c3826917152ef6135826d17792f462ee8636977708cc2bb4b8997122eec1378bd0a1ff156c87f4f558bc63d528becf831e2611528bdc021003e0bf28bcc5e11d0d428600f84b30a4a428428f50d180f2179c146828f04a203348688022a2ef155400f825505f61a84773834b08ee059421341638bca0f0c0b1517584aa18cc8b9c28d22e302fc042516f8ab20814613516d84120a22802c5a7200945ae297868ea2c72c4c8b18b7c8dff20fc243881a8d631ac437f515d87d20fd48ae51698832172a8b3c6810d0a18fa8b2c59b109145768ae8b76a2c70fa45bb46ef8dde26442cf89949bdb37b434740b5816a02cc5a8515f9d02164241cc815107145765b7803f22a1456e1fc8b6e9d0711347415159844a08da007c00f0a3d455e29b8f0ea2a72ab42748ad89cf313bc8a9404d8d021a1431a8e79009a19446ed80a508f613728a9c4f51539454632f86611d7d451e1668636a28b0284340868508de376a8a1c5a715c9450632f865d0cc22ab42d38ab8a26b197c32e866122592a7e420859f1089208e54f84f9104544ce27584f3107144c627584f3107944b65568ab90b322aca894c6050c6d449632f8661224a449e2cf85a5154d449632f866122472aac2cd8ab0809b1944026805109c144762ea85f70d32447431a4ee58bba1a64772911d945e18da878c1a11d293f562ad8fc38c0e17326cbc3511b4a0dc41218fc2902b365c41b8fd5107a2054878883e902b205432e86990d0d445e1a88370a20f0adc62951018efa008a47fc361070d20ee29287070a3d2056883881509ce4404701883e902b365c41b8fd5107a20542f387cb0bb220ec273911711fe1f8288bd101064e20fa803c5eb200d442e0fc9026a20f31ac41f8d97106e3f5441e90f18b4a43c2882c251069544067ea883d1b2e1cd441b50ff8c0e163a40ad0ff007a365c87f881507920e5c1ce8fd5107a365c41b85a70b1e17ac8024ed980263b6287fcfd51b2e20dc40a883d09260ebc2d384851afd437e01a808a9fab365c41b800121fe195486f883f22020eac3fa84810bbe20541d9881f1faa1322880d0df107e43fc2ad883b1b2e20dc2d4902ca1bf43fc2ad883b1b2e20dc0008e030902177c2f08815075e1f2c19390df0fc143fe31e85fd21fe20fc7d2cfa518d543fe6cb883721ea177c2ea881520ee20ea87ac0010901365e6cb85e3209e07cc10887e11ee61fd26cbc00115ea20f440a8553090a362c3e58d970b5620fc39d90230bd622e44044d979b2e20540008af50e9220f26cbd0f500022bd441e85531b2e))) (q (q (ReplayFast.packedGroup 6 0x17dc7b55281800217542fb869b0c6a382c3478eef2079482616a8e0a86cb000446f836519920b1c9044fcba1fe07746e78fca9e0b243428b8f04a4ff06a416048d38766234a93ec55b0c0e174a6c1c60721de48626bcc3b31ef9326e6c18d790a16326a93dc6570d1a173283dc25520f61b427f3c931017e0b927aec3251bc51b5e36b83411fcd1b5e2ec841f0d1a173a071cf5d0dae195420f86cf01c6148a850c69b214149e6753865aa4ef0bec17981049d4f0004753527581ce16ba693c6071a4d16be00085aea4e7000410083570ac248e2938c3670c1e1a427b2c5611ec9382e2ea8e0aa4df17dc821526d8c0e1a3a935c5db0d0d49a629784de9b1b00046c6526784a20204933839b074a3c9a933c00101b6008a324c6930d1e0d3c2f583370c9216d23c9c55b0c0e1e4c2e65265876e1322415c00101fa20aa421c2150bca210a931c215051d498680091291e9f14a42f587a48a2314447a7525f9f0a006a66ec5df19b9497632f925b8bae1a1a92cc507084d44ce1088c7c92c30d444b08da49a9f02048994c759a9e31d292bc5e11fb949562ee8dcca4a717b4310472b83961caa928c25b0695493e34486a0a49b196c1a190d69c5f0b7c3594cc994fa237a5fdc3291c5d1ab63568c071992363a3bbc5cb0ba20abc86b46fb855a424a356c7770d5a2fea247c48f0df5492e303873aa20317b48808620a49319843be84c50225491e72a84e08d6f0e8434d8b970c6a18dc34783690d6d47668ec8a7d172d491656a82491429490e34286810c6949067398288a47f178c827518187c246026c9cd811b260f746cc4c1b80be019460d45178a2e11d4486523d868a05ba91dc3b3088148e632d9237896a12cc0114ccf940229941a88a289953333c661858719512f3e5e78b470af548d636884770d413ad61d78eb4a46706d444452318286131c0844e9d8bb6158c12985cc99b7095474e4cd988ee336a669c09301421262612ccd3184a09ac66c522f8ac2158c8195101886616ca72bc361068931be72b8dd6808f01140238c6e8097012c0179100a30712b426f4ebb8d6635a2542c0ad1d7524ae495892f0b32249a0b6c691150a1a4a04cd18302da026476a8824a45b033424c47638d3a1d8a705c69b1c1548ae12a8e26a4530204913c5e71e4114ee205853aa44b39b44445223a44613dc278896ea4471f8427487dca44313f4645521f834e05aa90ec49f029a387425d853d1c4939767f989ac9cab0e5c18f83da80df01bc72a8e5ca437101490cc6071e61485e0cf82be927b2f6449e52158756469a909c477084d484610682d515260f3c4bf828ea41b0d447ed52078e220a1a72bc9051cad481690286d483ff07fc1058022a40b393c08a51ff9c4a2a6a8fcc3511dad059e8c18e0f02cd471e57284ed157147164c38869036e25528dec4ad0a5e2f5c79484dea357368c143519b907a203c0db87ba9a232b9468888c6a31f368c11282b31c4d44d62748ae2a24b08345495113a056134c7948f449e9712b4297916b17ae3d2c79484e52056181c7e950a18bee45aa849c6530cb2467a18fc537063d418632b86591f9239cc361859082db03840b64a7189121214538503381d203e40114fcb8ab647e20a9c0cb02a53e8676192049e3303548e24117824e045a356c3e70d593c0e33091089dab106c8504e83819a3c6270fc04b238d36f60a08e7c9ae303348d541dd8ab607725fcd1252269268616c9032933f17546de490f8bc2243a4c9c1812379262e2eb8f0292ff0304741404f86ce013a4b3c5e112fd144634185108e130d8c38449598bca424a392c5cb0ba211ec39246c7a31e08fa089c03b1c3d002672786c70012044a28dc51b1bbd1e7e15785c70f3d24fe49f919b07da0f941ef8bec927f24fc4ac83f907e22fda4accd7107fe2fa249fcbf91ae521b68308d5a8fcf03fc07685b08c6318f48e88e34890312044d08631133e1f9c43685dd0b52264a436c7e70c62267c240920713411f9e24089a11fea24fa39cc5430a1a11fc20284508c63262c24089a11f96185c24089a12226262c31889590e721f9c07a886d036e259a4ccc52f17ea25d67e98f4a92cf12044d0898b0eff13d46554739890226845c6898a89031a644c5848112ce120c709898b0c6247fc4ac4481a42225d47d0898b0c622564240899f09121dfa240ced513261ce42ef8481133215342ce920d0ad5484676a8993076242c439c84b90c8e15ac2d3859d133e26642ef8480a40b36d400d4ed58bc63b527d0cfa1133e21b43188959131642c469a4fa1a40a384c27e8108896f122431084b70a8518c63188fa0a413072c1c648df8d3a237a7d0cfa12411483e35182df079d3fe632f8ff8a41b0eac1d8878d12e9482e2998f0ea413408c4d04631931613d427b86311341481e39c85a309022662902c69f213118c631887e6a407179c79b52018aa6309a660c65f1981054e2388152a3ff139c280854903761f9a6c6c20323652fe65fc8d8c9f8317941688fc0a3fb47a46d18344a23b00fc88e821a9ad7017c02180a91ad53c662388f18a3f714c4052853518e114c6299860d0f4905662988158a3f3181c79885d30bb60aaa8fbc0df05f9475626391d4819303240ea51f5a2f639da8f9c4e101aa1c028f8c25b03e147be01e84c71a86042a8f6cca718da04945e251eb846e) (ReplayFast.packedGroup 6 0x432412485290c9125066d789ed13fa239c4a08881139626ac48b90c902920534294870b13c52fde1af85a91bfe16ac30c89f497d3198495646e580ba08ea005c00b0dca2fa41f98bf6913f227c5f083ef1ab529e627f92da86bf4a741af47e7881609240348c3486bf2bd453c835f144e006c2fe86310fce164253cc35f0b5243d471a85df069e37a4333867107ee0ff427a88ad12363e4453c4de9936e21f470c89e686bf37a4513810106bd37a61af8a2701f61aac6f485fd25852b5627a84fb0b5203d441b435fa57613d496b92bb09ea13ec2d489e7106e246c56a82e91fd20d3c1af8fcd14294aee6d785a91f3624ea551c7890ce1289e95d8a270b56276430c8aa2944f4c4c5138211144e13bc9885315842248fa989ca27262619ac88f830903e621641d59028a6274aec2d58a270aa644dc1d583ad02ee36bc4e5531190b24b3e1d59136a5772bd4513c5a91cf2289a82cc69d25762fec8eb8a7c944f16ac2d484a10b52455c2fe863d0a5214e4449863908fe150c5134f6b8cc6082494a8325232a41841884a67875a2a1a2ffc3250cc60bcc6f18201041e039c2d8c5b1259d12866d789f486bf1284194835d05be1a8c1c68bfb06be17fc53383d90bd23dac31c86550cae193c2ef90591e66139404e852d18ad4c3e2d88590a61b0f5c412530ba0de08ea984c3b902ed4c1e7138ee7260b183421353038efa041a815c52f20553d562f18f54a60316ac2d1899a8af308442bc52f78bc6345407692f6a26344c455184f9104d4bfe109820300454bf6827905f0426008a97dc0db1381498e2f292628af315e497cc5570ab24b4a97bca1d0cbe15d432a8112982f097c1518c169eb713bc7ad486390c60a2a97ac97f0c714bce2be857707861d4a7fcc6a31ff13d562be83b91ea94bc627f8c8aa5df155c63752ed9c1a1df2689c5a91a254bae2378634a5d320dc2758820a5cf129427252e5895a0562971c6a3235e18da41dc4a710754b8668d8022a5bf094414452dd806a0a3a61bcd1b186d3bbe7778634a5a7040c96952dba5b613241db9032a5b712a48194c8f9a36323a8e4c4512392115296cc65509ae163a89dc03f22754b5e2d48986a5ab06b405252d381de008a309c6130c2202926f8c7fd1be14b467d7891a95a72b5c2cf8ad29bff16ac56b4df585e637d4100820f258e198c50792cf0b7247342ad80ef01ce37fa967ca0f0cb54b3625785b89bff0bcc6fa820f1bfe4b2e06b8106a59306d43fe52c785e60c847c552c58ab63c0a961c2df1ed618e42ef8eb6a58317d47b552bf8a0a037426f503f8d061732305c6090c160292798c609207e11cc798525f9f92098a733c69b0bee1754733903ca33b177c34d85fb233a18fa780c2ad1e0142ae2fb8661094a40f43d290ab1e0147068e0866124bd4676248919ca57b177c87a4e679cce3c0295dc3291e7d4ae61918690a56f0ca495ad1d725672fec66452b1820603bc2dc52af89f21cd2956c4a50b71444e2979112a5570b1416980a49aa7181c34b4cc59abe359c1ee8d58839f025c05081ce9977055c1634c458a6e0292621c2d10ec505b634e837d02d92ad665d8ab5198910e69558439086a10cc62144399aa610e462252ab988e358421b8d54a3af14dc8eb45bb9d8216ec8b552a9923e0afc0b752a7923e0e2a952c415245932b684883c897272e4c65652a385ca0a9c15486968f571eac36e52a1847a476411c52498c2a1a5a8ecc0c51d213a2e8ab91d88b7b0b74745443d8b7a05a417d843c817f02fc044400f895a003a7c2c69b1f09000600092489833000460c448f8002123a664c001199148e60009238a46f000491b46b780021ada917c001245d044e000811282db00040b641ff800207fa819c00120651c9600087248fcf00043f341538002054a8fdc00123f5237e00088dea3c700048f148938002224a8d9c001236531060008c40a39f00048e74a0f8002283a2d8c0010b6116e600085b8a39b00048e651b9800246e266fc00119bd17e600085f8a3b300048ec51a9800246a2728c0011ca13b160008ec49ca70004729519d800246723a9c0010ea5434600090d09e5b0004796514580024512745c0011d1531c60008c7095eb000457a4a2f800228ba772c0011dc9446e000911a858f00041634a7d800229f2554c00115513eb60008fac9f3300047cc4aa180022a824dfc001137d070600081c0905b0004416491580022452477c00111dd0d7e000835e9e9b00047a6482580022092326c0010c990d5e0008356a2070004881510d800244327aac0011ea930de0008c36a04b0004812476980021da216dc00105b53cd60008f349e670004799429b80020a6a6ecc0011bb13bbe0008eee859f00041674ddb8002376a103c001040d08660008218814b000405240238002008a6d6c0011b594a7e01e83caa53b178487a529b8d3617dc12a8f010d1d4a662ea90f4a52f15848a7529585e60c947c552939d4e1a8208cc5f70231444e88991bca52306dc758528f9fea1e123d6d0010f5a44a2946c4d721ad1ce683183ab0e714a2e13286c3055a1a4292bc69b24ad29ce2ad8a72a513177c34d8fdc9f8717647e152878d3219746da5285a00e3f32883c69d1b693d962f3808105193c1688386228f2f1e5c3374e67855a399c78290aa971317845c44f019e023d944cf52838baa)) (q (ReplayFast.packedGroup 6 0x3cbc1444db9a5da041a699ca03049223c25facbf51f063b0268ac69b1dfd311629c8c44916717944d54867a3420d3242dc85b10cd21ce97c8c268f671ecc4394895912a06ec4594c358bca287442992d28f731ee47b48db9149d162618f858898370bcc61a4ae98aa64bba2ddc6830b75194e329906094eb131497d49b9812e4512485c557261123be0308c1a8df70cf437d48df95d21732048c0770121013e04f804e91bb0eb480d421d8026473a0c9c0b70439000e0c98002912310048ae487b8bb645d240bc8dd102d0d7e477835e8f7322443dc81bb11591ece43d81bb0f65219e699886691bb13bc27a890a90ff00f47754877a58e0b441908f8b0412198c68a887e8947128c5ec89b901e603ec7b588dd10ee0c947c5929504120b447518e730df608dc09c838491bb128c4dc83251f164a5446e82d10d3a237c1c686fb1326403a46ec4a313723dac5ec80fb01e621de1968a75065a21dc46e4c4b8bce01e46255199895a14bc95f8bd6a2cb14146eb514d802a452603f803d1e4144de0818be8a147088c0f8507f851e3b7c1464fe99eca353c76fc2c504c92a7675c803d079921fe12090610e22403a251c4a30aa608448a4904f07561a0c2f18a9d064a03ec57383970f2a21fc5fd8cc98c22332243fc7950bd641fc1968a75098219b446e86670c4621fc4d84a9d8946154c8a4832d2146154c3c1c3bb0786209478144a38f06180454e82df0d560c942514a9d8c0217fc2ca878294eb19ac94744a3894627b62fe863d06c63ccc31c46318d5617f48ab92c28c0327b47d645958d3617f456a8e350c620dac2ca90f5012a18042ef8ede93db3edc27d84f50fe9276629b8a5e8f0727643c1832d0ce63fd44f649d981f626e246ec66d0c86199c25d89d890ff0af446e478393720c943c1869d25691e0e4dc80fb0f0603cc43bc32d0cda199c7f4887f205e27444d88d3510ed1e0e196866b0f0629d427784f512162a7481683f11b4d44be7fa89e6a14719ac3c486729ff70f5c2bc49b9902a3eb243fc9eb10fe34d44dc4fe993ce21f469a89b6902b13d427d88149f9f0da41b380a49ab70c944128d5a9f6f0cb47fa4fb39fea1fc2255c3210cb212ac25485ae9f5b0cb43394f5b9dee14dc53e4a239446166c50f49478446251a792cfcf0cb534562f38d149bd31a743d288df071a184416e8a7c90af010442b4d5b9f3200742d74a5f8d3a4aca52dca5b0b36297a69bd16510893456190866304120b449638f8b20c20a2261ac32524e92fde23784710d1d1d2e3a5865a928f09440f8491d9dae251a3f8c91d09d613e43f84bd38e223eca4f6c9ed09d627625cbc9f50b3627e2575c9e71fde274a570c9d90b4a274a56ac5390d1d25c64c384eb12e12ac63338aa38cca27c2545cda3051129fe16a85e114fe4652541c711047529fe6d18209261529ee920823a8c9b455c7458093039619324eac69b057e2a845cb49c78ce2190c3338665225e27544e34a2786d22baa50cc667214527567fd89f0923b1fd427989d0918327a427589d491334664974484985be090411f867505660ac4971410f834a043a14dc29b06bd210e97284ad0e3e3c922bcc65905ee1c021afc31101fa2092196c35f123a19ac359832d0b56168c4fc857910860c94424457986be24742d585a313f20cb42bc80f3109115e62d5891d0b460d7c494866b0d660cb4460857915b921267db88488af316ac2d188991516120c82e8f9115620eac2bc48998b56168c4fc82111a2a0ef444c8ab093e7177482f821112b6155c6e692d30aae2b9a4d5c0fd105925062f0919504120b546d1828f047608e4192805c923b24741968a270422177407792f2923b0d7c48e8941065a19ac7d687890b4636bc4ea89c720ba27a24a0c5a30b522a9c541905d1a25247648e8667144e0cb43358fad154524762ef8a270b460cb41af866b0f0a27549678dcc865b0d7c2d485a3065a4c047788990915f0ef497b432d86be168c2d5832d1fe627e2196c9ab065a22bc2ee89f3143a417c7a648af8b4616a41af8ad512810cb6196835f13fe2862196ca270b460d7c53f8667065a2b841fb83fd09ea22bc48e8f9114f52b861af8daf14fd0cb619689aa94ff168c4f484f51f35289e1af8a198b52168c4f886671eda344a4e5c5e5139527fe34d85e12421218e43182889397353c147807b13fd26ae1af85a31eb6168c1af89ab17a6168c2d5835f1b5e27544fc8dab226e07cc1d58a929357168c2d489419b5e27c2473c5fb0449220605e828a887b069c21e43078aa60c1a1afcbf717b22fdc5138553060e0d7c2d5888107ee13ec1fe84f51ab620f2440c35f0b5622046d789ec91030d7c4a08bf7144e154c18385ab11ce006c44048e797ee289c2a988e70d06287482780010ae922066d789bb139640644404941944e250400d86610d3a0d8474a90f30d22069c297843c92830d7c2d58941135613ec27a883c93572fdc51389ab0af238dc1dd89fd85ea4b4a4d5c94117ee289c2a9830706be16ac34e88e7222245340f9885915c22864490824914fe198425291d724be43ac7608ac1081647bc69b48e7944e16ac1af8bf70aa60c1c6d789fd11ce272c61a89aa92830d7c2d58bf7144e154c183894107ee0ff427a8d5b924229fc07a8f911165250651380fb06be2fdc5138553060e16ac07a8940986b) (q (ReplayFast.packedGroup 6 0x2b9a1c2c01f1ed10bfe01383210c9a009c19080fd020203cc17f8fff0a0a0e147698e9f1d5e11b442443859a5a29b217fc2df070a0bfc013832101fa03ac079866305364b347ff87890a0a3aea1eccec90df90bfe18682fe870f299c55543858202009a17fc2df0642009c188810101e603ac7ff86590f1214147978caf00a22fba131c9270b4e24ba013c3211ffe18c466e82ff004e18c413183851f060c847928211041208041078ebf0d720e1a1c2c2ff04c60c84331824100760c3410085b10b1608fa131c631004e0bfc1c28f8305960b4486182630422083c75f845319a6379a1c2c2ff07b248b417f80270c620c843319315070a0c447748201041e3e64536438585fe0f5c013805120f10bfe01382ff070a1a8c19086ab05be3dc4100820f03ae3a9450784e0870b0c84318802705fe0e14188803b1c6e1acc20a8d5b0402283c7c586631dd23b6c81d86b9070e391400544158a0a1e246b4438586420bd41c2869d070d0e161c28e451d061e921c2c321113d098e19082631e490bfe01382ff0402083c331830d141e16e4073850523e50bfe19083110cb20bdc79789d91db5009e01384a50cc603bc04182ff02260c3473b42ff81f60c8418882f51ab2098e1658ae681070f5c66440278c62337407d83210956131c0778027010608046ac82dd0016334c6e9812125cd020e19084ab098e129407d83110cae0bd44fe83a91ab24a94005402781f618c419084ab098e03bc08184e719ba129433182ff1bea16e4664855d05ea0c341d4841d082a21dc2518263004e48b4005402797ee0db41c28e7b25ce14a434e8083071a009c0d7854512450e161c291af1e7118c61908fff0c62124c6fb82cb0e6e47ac93192410402083c1868bdd1f33198c282919107463e62934d05d15c9498e8f5832124c6080496983970c62124c43f52638e6e37dc165924186422b9a76dcedb09c947ae19086310926227a573c311047a0bd411247378c62124c39b83d719922b9c1088201041e0f147cc8c2495cf0c841888ae720f3209407b8c24999315744fe8f028e6f37dc16e863109260c8483c91eb04220c446648736a3d70f1400550798642157478180fb0af218c424984c710d937de3188df720f2124c1908f2504220f14363823f05620e140eb8a6ca0f337dc31886631e4a00ec18682110402283c2dc80e7182714143c48c129e4b0c841204edb82661372769c69d071937de6fb8321061a09026fbc0ef020603ec190831117d208046ac48499d4a075c2714051807a0142318c3210c622122696cf25079530962828a6c9803198c07580fd06161d4c32d497589a225d25f9cdf70e02007c769412d825a007c21645778aee413c3d54bed8a1630025eec6fd1db629b65f98bef08060fdc1fe8bec8ee729b43b9907917b9304e2498c1298430c546904c13878a2fba481c5d50c7d16c679185b086b73e0c82086da804f2e1c1ad83f507d234fc696802719cd0d6e5c3890306b6009c6124bf397de2fcc1fc83f1180d2fce5f983ff1afd1eae32a855715d21eac8f94c0988a23e0c0054c03803e0f2a5c7cc13171e3082373c01b04b61b9a5f7cbef18060fcc1fa8c089807300c1fd8d98a0ef12a49694d59847e1b1c8f48d58855f0abc5e2504d909e169c4234d599ab20e12825c41d1ab5412624c84710dd2356a466cd07025231b2357c6af11991cce6cf8a9115721ccc57242af9a020fa4682425d855e09726c0cea70b992fbe6c08d7b08022fba807c03d26053dc618882f518f52f8e5f18cb08d5b17943564f25872e1bf2083c01f002a041a716c66306163c926acc095013e07426abc5e307723dc2657c46d24591ab607b8de30cc623249318289010a02548cf4387847e47a41c3400b80161ab263dd1eb070d2f763b9904a90ff21fc63d840107e62f7263dcbe507ea356244fc89f1aad020e7268e2d010521b64368caf18f62f82255c4ab09920edc07789fd0b5d3ede1de84929aaf2f946b383e91abd15762ae855f25a523364668d569f5b2294414856b15493576124891097ef1a745fb8d5c9e9f120c5484d5da45a3a7c1c64cafa09a0f745ee4be387ea32ba51bc2a90c29282e0f98722919b2f8c1f18d5c90ff359c5f083fb1aa90856824821510fd19063208f4f119915ae2448e9a89730ec425c86470ad527ae45d814d158d270e6a78f650546467a20dcec117ae106c0ae80229013353c80a906d056a078401f83991d8a26fc38f8a0a89e7202427c84f3146d217e42f8fb713d60cb4872493d85661a42484cc2701d203e43a948c9842a412418880f7201d217e42f8fb71191217e300885f25e23edc300832d1f5a13d44f3902d0756473a42fcfb710be23264848fac90bf180407d832d0c023edc07a893d0ce641dc7d589391266217c51888c8927b0cb47db89c30cde3eac332893ca0ef13d44da5065a0ca274a4e1cfb7065a270c3394f7f836e38648948377069e3dfa4e1c4f5225e41dc4e15211895a49a28e7c4ff1e213d761088f5c8df71b0c37d8690a34302548d0517581ea42dc819515d912618ea8a2d089051d42de17c825120c30d2c8c591bea037008416a81ff0bc24b7a807c3b91049202640284eb10111ece0d987b291eb06d447a4f6b8aa63c0a44ac1b311293da61eb8f2f8a0a1c0277fc0ff216d24568368915056939ce5ec820d0bca) (ReplayFast.packedGroup 6 0x202c83a90650b3e27aa405c5a50b36448c7f78adc8fef19ac39a89c70fdb3fa43e0c6650cce23023d9ca5b0b4a167c52b47358202009c42f87350f66181c96286e913f91ece07d866b0d6619bc339866509f613d441c473581f61cd23b7cbc714451cd6013885f0cd605d439a8fcb0b5e1dbc3e087ed09f21e84528476f8ede1ecc3fb87b9153e0dcc27c835113cd1fde63d87a10b4a13e456e47b38cde3fd433289e909f21fe23b7c7b310161dba3d9c66f1fea19944d44735804e217c2ae8735053610947604735804e217c335817517ae14bc889810f1aa51576013885f0aba009c39a87b309ce1fdc42f44f3894a198c18580ef09e5202e2d28a22900336bc55186708fef198c2528d1b061603bc93c47d18d3617dc8508e670d1d1cd601387350f9b4a0442f47bb8c0e257a39ac3250e6a1ece01383250a1219c433389b70fee238c4f3916113e91dbe4008a05143e28548b088ea8e6b226489889490fe116be33886650cce27c433286670e6a27e20bac1750abb198c7c244f3820649e20bac17509e61dbc14d44f385e6198c94b817505e603cc27981010b5e05fc0af80fd01d63a9c1878023178647c412d82290f6615746148b8d12411ece3e88d37185113ce0ba80fd02020bcc07980270cc613cc3d987cd0f763eba3e6c7050e691ece27982f301fa198c3d987bb869e1b9c94b89be8f671f3470d8fbe89e704042798735149e3fbc51c45af85e6198c1a5825b252e20aa0bac2f302ea1ecc1a7834701ae16bc3b7c66305e64a5a0bac2f30f660d3c1928027068a096c405880f05e60d3c1a3834504b60524331876f112a05d47fe913082eb05d4644476f8f761dbc41e480f85e61ecc1a78347068a096c192880f05e60d3c1a2825b0cc63ff42d28fb30e69203e4058325004e1ee40a4817510ad202e1928027101626ec4078dc114a5202e01383250f82202c422c2f30cc63ff2405c4f30e691f0652789b71b82202a3d9c027108a1ecc33182f30f81211601382f30cc626d43e0d29718351ece3d987c0836706cc42a47b3908a1ecc44a83728f6716941b98ff50f6521163dc83728f831f341b9919b0b4a3ebc7fa87c08f9b21147d787cc936b1fb47b089bb136a4abc4db4f619b82199c7df8f6114a5460611381dc8fdb203c40589490fd9411e0dd81b3116920ee823883aa2e706d45c781bb116945b67d884c1076629da41bc4fb106d456683081ef20ef37f412f91be9ffb03bc081907724f12e3e40881b5112d097e04f825f231510362068b8f1ff9454e3e987a9124539c64088b8f11f92b2e1219118811b298c04688fc93d727ac8fc455d8aba34dc75d8e711596166c56345b18c9a16c289ac683051d251e11a92068abf157c4a350c3956e244450689db181a2902854cd1106e542160d9885c92bf156c4af8ebc926303344984bc39056156c5e150799f063b242e5504d8bb645b25e1c22323e11a86179855b041218cc350825505a6462c3054b93a0ae2ab25c7cb8f178609bc5c94ffd908e0ec44144fe98d6619ba5fbcbf70f7935ee0db883e8e671ccc6a68d7a9fb700cc6e290a91d213efe52792d115ad24c649882e49f5b0374269870a8e932a24577892714ba0af43a44f99944209244934f89a26a12e27b8cf8908ad3da62d3878909723eb279cd0c305ca033422c4a8f951e2822579c2f5054a4a845798e7c951f28cc4e68907181a2a3a797d02d15e1357655b8d5d14193c961048fe89e0b16647824f079fea4192741c211234d24561cf829a873b017428286fc84bb008400f839d04ba082448a8e831a9d3b7e14d8561236e1cda6c9c4c113b535d673c91529ae7096439b43f19ae642141f88d7f07ca35d26b9cd93230235ec1f38d7287e30fc41ef8d8e9da72a9455c848714dd1ab607b82091192179474b8f8b05ea196476f86ac9d2f45cc1444d5989ce3a5a6a6cd4d1ab22ab275dd123157138de8fc8df7953605344524df587ae356a152c241054a08f23b8cd4d0ee23ed4578425d8bb23c1c12e85ca9ab30eb41d88a889a9b0ebc1d88a6e9a5b16ac7fa4cdd8926367c6a64cc98cc6412c2ec8776836b06d40d98a5498f7169469b4877813e024c43b4bf7907e06dc4084befa09a16ac2d4884497c710e45eec89b141229dc8f38a3295e702541124ae78cc639f402e80c5012a0862562ce210a0920de42384f5106d2a9e5f18bae94cf027c04982e493b3037473d834690ef0b948ac41f58c1a07d2424c72315b1210632b87371049208e50088c715a23f6c5144737883a3c1a35cc6b915c9174e2b085d286430c8454746b9954a2a0456c8d7915bd1aae39188468c9b212c55984ed15bd18c68e3884e8a5b22643d088228847108c29645b195663ec4566458b95222bbc5798ffd15711056548841515de15e61d98ab88abb16942cf8841154e39c456244ab8706060a251cab915a2213c7f58ae4882b2ae48318ad086432adc5788d7915d9009e1908026870b17742bd4219850e0a3c2ed919e804f009c10c82311bca3b4a17fce7709c108660138de51da60c44013802f018a3a440a0812f13b23d5a013c2ff1f7e009c19082ff06be008410c8101082a07241c284a304221a7463d44a3804e0bfc08081c90a0a070c75281cb059638dc0528f5708f215e220ac3211da6009c19082ff06be08640798027064204041c282cb0422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b41e980fd01d620ac75386e704b647c41b3834b045208b40bf817d0b62162c1c745b183ea183481f458b814a31e406785eb08fe162c31888b90e09162e35c87a9136914b6013800d064e0c9418784f318fa14b44da855d208e1054318864d0b32252220ac58b082914d624980ce81130c943318089061603f407585350a5e12b476088430cb63a9c7e945358a6a16c41928327001a009c47587fb94ba20445198a41149a1fec52a48eb91d6198c3e883250b6214d4193800d0f1227f48b6905691d70224193800d01d603f429a85b1004e0c941c786d911f21ae447581bb1d4e200a47cc6310c9a1c147d7806b037625245408d79154923ae35c8e2d11f1213e28282fe909312c470746ab8d5606ec56f884915c91b661b986d9199d0e3e1c78a648d57213c355884a8b6302242d884ad180116c60448027042203ac07e8c7d0ea630044d5895b141e1a0c44492a9208a088495c836b0126485c810453582020226192866314a60224528869b22ae1f4418791d31b721a1c49e802f047618ac39a41758b62128a044ca530112009c193800d064a198c252911314b61a6c940925f02ea0c3c1858535094a196c889885d1242444c8ab869b09ce162447592e70a72224c614859d144a298446191e715992a0e2ce8ade94b70c9c0069113004e0c9426c85b10ab9295e35982f694a70c941088a5115262f7c108895b0caa2a4c34d83251caa131c8f94a51801a0c9c013832514631574511c5b1118e333c70c8ae4940b134c160458b8b161ae24fec9db156e24446068a0c93d70b542f091951c1617ec84949c78616198c2f28c351b9a00f478b49bb846a251c38891350df524f611291e9127908665418218839f41840e7840f068e1da470f823a8fa71f4c40849b5909e206c42588291af2211a4d4c8c30b3222f23e9c7d310361ef4518883e92bf22f452e8ac923ce288242ec85d14b9022673f80bf1c720224045823b012a3d4a219c5ed1efa18847218ed30866434c54048ef92922e4a389c3210a9e23bc389916d220229ba4a4caad09da2b62490c2ff18dd2456477843b0bda1c4a477cf7d1e5d0bde5478eb30f3a153c57841db8dba3ab406a8f09013e0284924408d94ca29740468a6082eb198c0ed817505ee383a0bacf0902e923ae408883f0f7a406440d48899b7638fc348485d959222f4510920d13ed215e41f87bd00d63862401c8030fa61ffc4088c0d109921065268a41243a2952411c7cd02f6411c6bd47cd9112365c4414777912e281c5268b8f1c491bfe4088a4d14823fac52a455d8aba23f22d8c6ff008d162e2a4804119ad14b62c585b10eee14b41c74777920e24446bc8926808f3ebc02383728a5b14b46d346ff8dfe1b6226cc8c71452213c26c8a648dff411c035438f871e297236cc373008223b41a888e88abb225c5198b8f206914d647e88ed0fa621748f389188a5b1bfc823804089b3479c5684453999e208a1c7ca61146635e4520427b8b9a173c2b0842683b712c426c81758db21a4a09cc16b034a02660d3869280d7200c1a887fe808f42143e9400d804e198c0ba820910be176c00686070ab6486487a8e9d008e0c440358c4b0dd210644fe8825009600f407b866b09323092035c1750412011c1888659004e217c2ed800d2432349c0ee90ff1e623f2c48a907305a63a0429a8d53021e1482023c175004e217c00686071d3a156c2ed82090cc6011c37481dd04520a3c03f80518efa008a023c175004e217c0068d27041207747e5804704524692023c6071d3a156c331830b006a48e2006c175004e217c2ed820904ce19ac3bb87cd189615742968de30622196432b82f511d603cc07b8d5b2096210404c838f0842368c12780a510ae09ec47782a5027204bc0a086b32092011c22980511ab233dc6668d25194231946418d9903b600a4057817300d6034c00648eb82ea0824296831105ea195c3e6802710be176c33188eb10ae0a94017804b10823bac20e83b704f6115a42bc8570a5b157429648eb82ea009c42f820901023d948d8825d84a603f441586e9083a097461748398046283c69c47cd82ea082441c83110f9a03f4460c0f315e5215e013817510be082411c8da320991f363e68175041220e418882f50cae009c42f85db10ae03dc6ad8421255614e408e8f5702820a9242bc175041220e43e682c506220bd41128857112b3bac01782a490af05d41048103254121567b1817f236120e641c8175004e217c1048663061603f407592971d4e20ac32d8253208a20f6114904c8843108430685ca907305d4013885f0bb6082429685f70d360b548a2863a8b5f21ec01a91b08a5b0c943bb88390a5a1ddc2d74839804e13cc42f480f8bb63a5c2e885cd002a4c123f6cef50d1d1f360ba802710be176c104828f17a641323d9c20918f905d60ba87778422009c63e885e86bf15542eb866306be0e641cd877687470e8c76d473595aa224a0bac1750abb009c3e641b3837606ca0bac55d004e217c33581750f66174c39a87ed101d174e01386070ab61fdc14d859700420e7c2e98e071b05203e013885f0cd605d439a855d0f663b7c4e347b38f66009c42f86070ab619ac0ba85910fef156c30382ab0f2617348e890ee8f67009c42f866b02ea1cd43d987f6901727d42cf89f08f67217c8ef85af0f8219ac337876f0f66) (ReplayFast.packedGroup 6 0x34013820082cf178c32b8825078215ea08fc11f128202243318311071e477c81b84ad17ae14bc0b381a5013e49221c7c027023e02242f38209064a00340da43118cc6047c04485e704120c9443987b30a0a474c83f87ab00fe4c0a0dac777036a208c15b9054823f0c3c08f4285895a3c5208fc0890cc63bcc08f8285064a0224006802701de477c511808c850b009c1928089001a39d410042199fb608ea100ca23112e204452a8a6502eb13dc2b5411f811221cc2f18325001a009c0ba869b12b649548ab85fb0caa156472a8fdb0a0a1c042708e05023e224a0bac505237a03be3c4817514823ec4526408981de022410082f31f160a6c3319297003508060778089040203f47c58209118108060448e03040108563b686148403009c0068215040207cc10882190ee20c9a100c21501de003401380f3020208043c486b88403009c04480ef0622195c4ad800d02020bd407580fd01e6085433187890a0a19345fa857b0d0624f438992a91bca080210ac0890cc60a1410a87d0850b03bc044828504123e2c07980fd01122bca142c0891c060a12100c6870402060a142c00d04320224077828501e60bda1afc6ab0db10bde1e284930f121414399428586be3a0a10cc10101dd08564f58f8a840300b4142823681df02240778de3041e080410a923704220bcc33182190cb614bc17b8db90746159217bc52f041e0bcc331906724e5086610a808901de378c10082f30cc64b4c81d8ec0842b02240778de30402083c50782f31f1641dc8308211001a009c33192970cb6356c96985bf25960d1c7c286870d321a2c2ae88390fa6139c823841481df444c04480ef1f160bd410c82150d361bec8ca4215874e086404480ef020608540068748842b1ab410a41039f1608240814219811203bc7c586570412203c6d1824f020602240778f8b05ea1964104866304320a941698ae70e1e0504087cc451ead040e07d810315e503be013866301de1a6c3e882f70a5e12b4349810f0a463f4c93f84e485ef10b4077800d0cc61f441d389f3004e0e3c17b859d15662b3454690b315bd10b6013800d01f603bc1d386630fa21f4c4f9838f17ba10b43ce8a60885b0bdc8aa8a8281df022470180ef001a1d2407786e5085a46f43de8504885b0844013800d0dca03bc3c18493011210b407b80e70f7a356c8d98021095e124c3c1842d072e138409782a48f7b03dc073875304220224006802709ce0504326857b0d061c4c0108d5a885b074c2828789020e2f7c3e9842d208e2ad45ee47839466295482e8a408e2724f443b8237058214dc51b8f9f0d2103be2499113001a1b94013808901de295c1c740ef801a129401380ef02061d4c3c180fb21be04b45f187d28dcb02243729133001a1c4c7ac8749878a124c3598d4d1afe367c769926915211c4e044800d004e380c51846e58112003401380fb22261b9438984fd0cf91c4e35987490e2629843ce8a328e2715e43ce8a911502140c40d46e58aaa1e0c74146b99a9a0c9c17b84c10b3a2aca326c3ab09822adc5598d5d22322ae22d8c69b0bee1fb481e4579944a230c566920d13f510ce2bc8a90871f2a245768a21117a2b241c7814d19190c9e1938a5c871f3e64576432793ee2bb45108c0d124d07be2e885cb0c1e3eea0e7d30707323b9a044c663064e0c94044820903de0bcc4ec81cf01fa04041c7882b141e213a1c7c3d304a20d2c1a2817f06ce0a1c146822905a64aac3419045064331146f641cf83de0c9404482f313b20e3c33181cf0a5e12b48c189c709ca196c4ba8e7723a615920e7c08914fe0c941c783270cc6073c1908db9005e304a190c5e517be37320e7c327001a009c1928089041207bc17990b723fa073c830824d071e29fc4ec8663186a129496982ff1cee139c97386b30a6e14e430a91bf068e0d3c1908a61171e32a2190c3731a22411c6cf87bd17aa20fa0f7c38f064a07bc29783211d82108e7e988428643444c0f7c30b004e0c940f78327001a198c044838f041222cc08080fd24ae1fec0ed84f3086616c419086b90cb6090c5079045045208b421145b19036212c6bc882888672a4455c863121822b42190c4f3064216c4273864d1bae166429484328d7313cc19085b10c9a166448a45b18d721c4c0dd8df089e723bc4234423884629ec11d868304424ae41b580a10c2a2b520f7c00d064e0c9401384f303de0adc2d8877683df0224104838f064a198c0f7865b229e12948e9804b084507be37289470e2207bc147868325151b9621181eb047513ce006838f064e022453f8209064a009c32c865705ea26ec0968d8b03a6108c15b85b114ca29745308a33149a298c5c785990816331a211ca7b04761a0c49e438f811208241c782f310aa16ba1c7c4f301120c9437292e508464aac1c746e5a22613ca2d8c857208e0dda279c0890cc60c2c94b84f30616082407e80eb10563a9c129883d03e113ce0068089041231f419385db09e60c9401387fb104606d403382b723490e3e104904d234a368c37241b58f9a215c0da837681130c94193866301120bcc1c7852f095a16c404e80dd230613944ba85048b630224179838f064a0c9c29789d909e614148c1438f81120bcc1928663071e006c2c5d159221214b68e99076871f4a043318027001a0c9c192808905e60c3c279929718fa)) (q (ReplayFast.packedGroup 6 0x17dc713442d8cca199c4f4442386c240f220acff511c110361888ff4875313d44c643a78a5e3a52003c3610d3a175c2aa8c39000e0e2a1d1c25511bd0e3e3588efa86bf12c43a5435790f600e48d84327834e029209bc13709c90c9674b91bb012a0992188cc7d06590bde78d800a85eb40ec61742f384a6237a14dc55b1f860a6a0f8c1f10cb50a6e2ad829b0cb507c60f88dac85371e4c28b927c850b181c7134281906a102c40d425d9f0641042e7425988e211bc34a420f819e2a82104ca891592102c5764201883202920fdca3314c6102c52641db83ca3c520dac7931aa6181c7ca41658c1e1834052411f9d8214bc2114107988a31c207bc24901e73f3480385b481df27d44f392611389039e2fb869b01ce40f2044c0890ce5039e2d88f010d1d02767e4928a811b1a741b18bcc81131f04337408393160cb2023c7091f7500361d3808305e6011c33181510112003404682090abe20aa046c663008e020c1798151011200340468bc300350236041829b05e6011c1ab918120f902265eb80890cc6020c17984ad0cb614bc02380dd02ca44dc8b2400d8cc6011c04182f30112054400689d920c2023410486a117b2157c12692d301ce459429c8c45237e312c1a38a9d0d163f7492b8281013903ae55283b31501039e2af81511e5a403c01a8973013b2f6491382f6811b020c17990610cc6011c0a88089001a009c2c591330ab64b14303825b04b23cb4807865b0096083c01a858f2322135c31e878903a60bdc2ec8f3908b239c4206847f22a5022602385ff01070e9c023866301060224256852f01ee039c76d930d0b71022604180f3001a020c023802701f616540468bd910ba03ac2298089013903ae041804701ee181c2f48d5a811b003401380470b2a020c07780fb08a603ac046885c81d7011c04180eb0cb203dc41283d71db60c3400680270b2a03ec192931510b21e543c183ab0d1a105466e83510f0a364a075c04701ee198c07540ef81ee011c013855b0c0e1fdc6fa859681d705446ad408da18602266c285a71f11020e0838089011a46f4282852f008e020c7d692e6811b14bc023829b07ae210a044c107008e009c0778f8b17b2196432b82f50112023408f829b01d60f5c792812d078a0ea208fc0ef020e3e2c0468027008e195c04481da811b009c023810701de3e2c32b808905ea2f64104800d0202136408f92d301063fec26389af080a3ad404685e7036903be0068107008e009c33181fb01de174c14d81511ff6139c8618fb113ca284c5268919181a2b3a077c00d01de07ee01380470b2a0034080820081df009c023859501dd041e0238663020e12b4185815121aa4b4c8cc4107808e003401386630b2a0c2c187815104ba0a145ec810703f63ba491482f6820f2f642ca8106850b003412e8663008e0544013859501de4734415865b214612741218789097628344ed8da5148109760238663094a4ac20fdc04704ba3f2a0edcbd9001a041e2518f6909e503f62d384b881d7011c00691330c0e1ba417b409d885a2832046cbdd1035022631e8e350bfa47442c8406b8fee0772023c3a70112198c779806b05e60224331804701e60f4c046820901fa312c0408d4f1eca3e2c8d880eb058a4aac128926703b631140fd8de0811b0224023806b00360bcc33185d9252e3b0c07e80eb10561b9c12d86891b01011e046806b05e60224331804704124a542f38c4b13b2027414291d3020e36e42b2865b095a4522142c09d094a40ac32d90b720c215941268e77188a4b9a04ed1df04aa4182023c06b05e6198c0238c1b252e453c81d8ec122b1011e006808d004e01ac044809d050a477c02386fe850b0bcc33191d3020e0a142964211895a196a023c09d001a02240358027008e0bcc8ef90610bb231dc06b8169259607f4370803d0d2e2ff422b409d80d60bcc33184a50cb6084404e80dd20564562108c66305e6129432d85631089011e1a780472151040e03b8456811b01ac04482111eba178c18885050aed01ae19380890206198c1c7806b04123c942f389c300260084256882d253e48a2035c10301e60c9c1d1802701124a241c7800d2332200c046854106be192c0354541811a1b640dd89ef15be2b8c89090088747009c0448103071e0034193821101e6178c3c485050f5615ec1d584c121850e3e044810325120c9c00680270cc6477c12e8edf064a44cc1af80fd01d60c2c753865b093a1bfc035c6d909e60e3c25d84bf0e0a15a43188faf1b4e01ac2a0919712c227ba1c7ca0d13b62584488435f86be0e3a12ec20904ba3d92193c10102050c46108887284eb177c34d85f7091e45720b3d03b08ad040e08186631de6022208fc95f108d040e08f8089001a009c0b38f8b05ce040c13a88c901ee356c76a885d08a60c442ae85791efa0ec471b89da862328944d68a0d142615343348e5a84eb047c0b381031f160bd4104889482cf0c4404480f707460c4407b808901f60034013811f02ce114c13a86590cae3324046832713fa15e41d88f7c84eb009c0068089023e059c3b382748abb210444b416784221dd46ab8166885b276c71b8a40882b28347c08a1a87473b546ad438f94ba29843918a6484eb114c1c7827514b90e3e2bc83a30e460e3c4d443a38af20e8c7c688bc874715e47c6838f944227dc9068ac88623) (ReplayFast.packedGroup 6 0x112400681c501ea1a0c0d58123106a002411881410afa02e441c8d6d1a3e31fc64e86c919e520e63c28d75102e447c0fc8cd0817302e441b8c751aea205c0fc911e906f461c24486d59402107c4fa40b999a21e14671400986da0b7c16881710652072423a85bd030a06b40d381ab07120b7425584491ef220d409180b9106e2e5441c8b9d17462e8472080090da920e69028e4117621b245d6483797962f9c5cc86c9174d02e60e4832908ea16f40d5814706da0b7c16881ad034e0e248e182dd0956021c2248f7901ca20d4340812317c205c405c8177106d02e65e08bb917222e7c05c8baa82ef1d4c0bb4837801a21d410d4835845621fa416ccdf039602923f8c65f0d3a3aa2367c3c1234e44aa1d1cda90cdd0d5e2f285550e2a09548d383a30d9e0d5a10bc4ed0f15081610b820500451a5634a87f113b613b44f741e383c647da13cc2790c6d20ae32d81e501c23b12414c04900ca118472c48258306035c846430d8d32134c18685b68ff7006c13045798ff60f841fd8bb483c30784006821a8abb1a741b0855d0af1208e7b186570da11bae2f68f0481c7197c071855504aa1bac2df91031ec6462c6d8865a902b07e440a481ba13609c240ac00d1285204609f8238901f0034401d08b131d1a563f887fe861b06a450242078efa3e8c103830d0d2920060cf81a10b6d1fee65b83ef17651fe63178a2e8fef004460147ed838e3a7a3e9c0951df10f4615383d08f9b1acc65a47c185a208346a74215842a19fa3decf35051d1ece2f291a720fd1eae4298023042e3d520b1c65502c636b23d3c88110c51cde0f287368f2f177482f8a591216008a39cc49f0e711c961cb84e088e711cc392479392aa06ec3f1478f872e4bfa31ac5d50bf218d23c1c4f709d220123bbcf7109251dd62b0815b1d4e07fc03d91b08ee3268c2cc899c8edb167425c47678ac231ba3a4cd9f1e9e2b9239bcfc91d2d1cd680d80228e6700ec10d471384a20062387c69b0bee240c81e868f035a123a20ec5d9076e1074228470d8d36240c2fb91570e691c261298f648dff086c0f08ecc8deb10740114321894a0c82373c5d9083211c422846458c8a3a42370c2d109e51ade34e8f5b0d1d02e605c86f48d573114349455d8aba336a322c0c71c55182e3748ebd04b6008a100c60b0bb23af42e58e6f040113ce19484f2885b10b44df424b8bb205948b440b7816e092a2d8c5d904aa46c403f80790b7e440c88d918b1f9e059420c85ce8b370b9c0f9859a84eb1a6c2fb903d22ae2b541b382748b53447c339442d84b6446a20fc5a9001a3eac337866721ca24e200bc9a1002e243a071c41f0da241ec32a80e2876b007c0b441f58d3a07d2077c0ef081a10b41da85b110be039c2d58a868b630ed4206842d1fea27122afc69b12050ed600686ab0abe1914216840d01de1adc2d785db0b621b841da8ff51b2e16ac50f43b593ce27d41da8f7e8dc321f46cb88848d6f1914216840d0cc21b84373903511c63fd435b85ab12491b9e370842d081a19840db89e71fea1adc6ff46e1885a1034330887d1fea103421686e10d6f17542fb86b70fa1157e2af86ab81de217a2afc40d01de10b435580e70b56157a073c5d5214217dc35b80e68d57103421686aa8dc316ac45d46b1956219ba355c6ab1c2e3fd44e946ab92e219ca322c40d085a03bc2dcca4f0c3226da192c32520fd166e3d38e230c6510b62d4859b001a3eac21645b1a142039a2cdc5a9075e1e5a216cff5126510562ea8ff681df03bc2cd85b1081a10542dc86fa81df166c2d8840d082a10b407785b98652478c046832d0d5647ec7e540ef8cda199c07745b1881a10542cd842d001a19ac41b86b10ce2191418285b0885b10b428486728b37166c206866b0dce1b842dc86b3081a105437086fb89ea44ba2dcc4e70652105434e840d0cd60b7c47f8d7509ea20ec456891b142a2aec2dc814d111204e49228c868dc3103420a8ab10dc219b46d7880a8dc310342cd84150dc21ab6558866c8b631bfc4b2459b881a105455888010b3619bc54f84f915a5166e558866f0a134a041964415882a142434e92b68a13142440a8414885b061c40a4415882a10b419685db0d5910b628484150dce10b427c8ff50f421fe220ac00d081a105419685a50b364a0437d44158a1213d420a41f583ea16c2216c42d0cdd105635c910b08291ae600686b88dcf0ca4373418785be165c0c346ff90d21bfc96487e28dff3e6c4c346fb8dde27e481889288dcf0b4412082390e2246aa372c5d525811b8619482df0d460cb435585d50f1d1b66277870c8daf3e4446b46b9943219ba358c9951fe627d2356c2d11bde2f4c14446ab80b60b7412046a19a36132484a81048d2b19748a7464d80263632004c315001118c62ad8fc28843158421045ff8ac235ca2e9c6611d8516fe2b08736895312a493245b9a14242aa2d8c32914bd165e4f68e348b2b0034765429d867a49ea071c6d701c5002614e80088b173c1c339455f8abe2b5a2bcc1970d25005e34e8361049a3cac8788f350c06096400b45778da248d4213455f9fde2aaa2aec25520f60d243ae84771975153689f84808a8345ec81d452d8a6e4aaa192c0350649145e574895a89e707241c644d98efa2f3a206c40d001a0c443398fab09ea24e2251c25b1e99041e8eb810688a7))) (q (q (ReplayFast.packedGroup 6 0x2ec22684431ba630ac6818dd50156447c0388ff3022d01c6230839502e21b1472786f10d6a20a42088071052216b412382670ff633e2001c04500862cfc06d80d50fee000c574874a8007035463680d7190a000c08a86c50d6a010c6a184310fee0114680808f0a0a075c0a08ca7178a02c41f48d05089a3c74615408f81762cfc2808e7d0efa15cc11e4045807a010c59f8ebf072e0f1c2188045190a023c057801d01a2036406a8c6d0192154c79140c9831e0e5c0018f8307b62414764835b1a06028c22d8d09022a142c36286cb0de20554209833304ca4042057c00d168d023e021803d1d7e2cfc04780af0ae61df2057c0bb01ca39f411e408f808600f475f839700461e3c10e4045808600f475f80d70ea60e5c1e385e3008a05fc97e917c808b00f475f8397078e178c0068bce808701146838043086a3412022c0431a0a131c67f80bb07ea36f45e240438176010c24991570929010e02280431e22112c79b408784de0e3a022c043010e473c683808701d203e4022808f1b8e372c316930e811f341c68083eb1a15011605d8b3f0089021e05d8b3f0086341c7888dc5008b2f141f68d0108da1de2021c77b098e1cd45e240038256329c2468bc500063a9446640038256329c05d81230006341402181d103a62cfc35390cb19a5010e0b8812b194e000c682848d02462cfc0be8c85008a33fc2458043185612345e280250152000c68280bb1ba61264684846b0565011600684c723aa47bc0eb8ac50bc638ec3f640438256329c0c0812b194e048c05d81d11d422f1402180031a0a25fc67f812b194e048c0c2819b0342067c6428d0919fa0184141899319f610c422380b3052e340c1c98463011e3e9a001c12b194e048c02281d300062cfc4c991071c990116001812b0302329a001c123167e14ac67f819d000602840228bc5119a00f426380af072e4a7c1ed84cd0aa646e43be8086815f011423f82ae808b14ac67f812301763cea001c19d0256329c00188cd1bca2f12001c6530256329c09180c90ca604ac6538383033a31b459f80bb024614ac67f8033178a0df467e8195008a30ac05781d102e205f43438c8501a60a84684845f000606446818cf90b820a8c13e87fa854302bc02f80bb09a2340422e819119f20a8c60c8c411a1a340c1508e631f510df61be80c8833b04ac653819d02461b7235cc0d5010d194e09180bb0d8114ae1f98d0a891b00bc09180bb1d2100ce01992a104621b02095c12302562f1405d8e7c825706bc029812b23da341c26a8053035e04ac68391ed01aa048c006808720250ace1598d028217003408540bb8d72341405d8d07086b0ff468540bb8d72341404b8b3f0ec2342c20083f3178a33fc06280bb01860e5c2688cfb1856329c1ed84d5099a342430f853f031a31b40228435052e0a641498cfd1a1a33e478d833d0ca510d635c8d0508be017c053848d0a5610c421a85071b9e340a329c29319f2181c32947618d72341468083e71a151cd667f83fb1a151b261f78d0a8d7303344eb45fb903e06dc3da453b8d3219fc77a86908987197434c8fa08957310479982b488cf08342064215a3be40dc29782148443088449e41d580fa0f0422b415d92164bfc7aa415982b23c7c06b820d1ea905663a7815902ba03943d5415d8772155c84741599de21f0432f81c708ce3aa4485842f09561e4442987ab246e057438f81590d1603240ea80d923424052255c7c1038e119c221871888cf0ad40658499056911260a281d2886f14ec83143f183e6365a0cbc1971d290f6634e8cc08737176c4504389801a26747f989fa86370f64536431383e60c4a158c02501520ac2159c393086e0ac67d3831b00d9071623792d4810f131c4e04059844e016432f808718d61a6449e8e33002600740f4864d09863d5478b4087801a089c02c8087222a268c34d895b0ab224f202cc00d00b207144c885a1132907162d3859d133502e63b8899680b31a6c0438059045208b400680b90bbe17ec31f8637044a123c00980210ec2429c32e832f18d6200471981c50af207ac2ce8793130d07ae4ab87e5037626220e2c4c3079502e605c91e903d607a415882291c16016411681c5065e0aca1c0c85b1d610ace635865d00420074009800d09fa455c8c8913d00161a9c75b836b0af21cd400d91c510b616744ab41c5801a021c85340b98d361a4c0068087214e1a6c32e8c6b127a132c71940878452089c00686b9065a0c4470586ee80b308a4194805901720e040068ef7056624f404381ab8026439a043cef70396070c4ea808681731a741c5408782ca4ae202cc00d065247a4009801d03d207ac781810a80130ca422480b905be391402c800921b6021c118812f02820fc407280f5043a37841cd84e0810f0b7c16e83290392391402c823104560b4400685bd035a069c0d581c5071203d4255808701ca05047aa88390d6631d46cc883719ed0026118805905be0b2c16e83291c8a00241688466817302e419482df1c8a227a233c47908ce06b4785446788f207241c48683014a03d40d384ab010e03947aa8ebf08a1112634684668173072419484790b7a06ac26881468013072419484750b7a06ac0048053028e069c0d6838905be12ac7bc82d105ba1124268800a8013072423a85bd034e0ca40d6838905be12ac7bc82d105ba) (ReplayFast.packedGroup 6 0x262410c85f502ba2f644c3841f1712263a10cc21910be263a10cd17902b9058e02c898917b2057202cc16302ba01644c7859f065a48244c6405982c6380c34c857f02ba3f9402c8413043216844c642198e3208342f282d50431104e2ce898682c705740b1898d22f2104a0b1c15d088e261c22d896308ba263c332845f22de0ef40b190c50991117e4c78665223e19b222ec15d088e261c34c8cc088b7111c4c3848502ba1d3c9298480888f3df41d583b101b61e342094435941616c2071c15901c5104e7dc898e82bb111c10a898f18d6139c21a898d082626242d0815d042a263c27e80db08b6261c4c583ab042a263c34c8435131a254c468906312f6479476e445b88261db44c44447842a263c19582151ffe263a21ac15d042a32944c74413842a263c0ae86070d3249b42ad8fa488231a7c7a085d520a10576208898d11a208544c7902312a61a640ae85eb0f021a420aec215131e12044688411131a05744c3902312a63f942a7841282bb10444c68215131e10d4811895311a21a64635873b1032139c2f58edd11720fcc242815d130110d610a898f13123f9481189530822263424085ed0aa22344209cfe10706006c42d80408823104c4c4841115ea261a208c413131243d42fe85df0821104e10a898f0d3e104c4c38819090222dc06d4413842a263c240855111a2104c1c182490b6a17ac7724413882608544c7801b0d3e42640844413842a43844c740bf9cfe02fc11d4411842a263c34f8c6b22d6258c4bd88d309fa036a10ac21508222624332866f082226242cf92811319085619682148823104420f898688232bd488882159fea24e20a0c60701a205020c9c6070dd105764b1815d096a08542f1865d0aa6413c0c9901c87d345ec94b43e5a50a2e2a1e3cd1106ee29921d4c69b07b639542ab905a870700341c18944872b169c27e84b901b50e0e7f989a487032c4c1becb7707c62dba1adccc3197a0f8c5db431d82ca4a4a159c9851fe62792123c24711d10abe7b982a185860c740aac2af05661f8c1508154863b408c3f54181a4460b0c811818085870abc0aa81170fd6107c15087e2822f0abc15987e3244231ac1578155022e130c18e42b3855e0b0c0aa42af855e1f8c15987e90587169c1ad42b3855e1f8c20f87eb20461f843ea87db0fb21a64652848106fa153c1c083af113a47042b787bf12c21f5a157c2c3055e1fa457a87e505663ee43f542c385661fac15785090fd10ace15787e90d36329440c837c855f0abc3f5869910320acc15787eb0fb6492c81187d905860e0c08b888f21750e0e3ee87e121663b043ef42b3855e1fac701832b0fb21f6c3f285a105650df634f865d0fc2408c3ec811719aa0e021adc41f0fd6408c20f87eb0d32384c20f87eb09fa0c7427387e1083e1fac34c865d022e1eb47d087da863b1f843d887d909ce34d2159c4851b4e0acc3df42c387021f82159c7e505661fac3d084670fc50ace3f2869905661d3c3ce87e2856712042f6900519821f8a157c7e1054713d486e42a1a1ba139c64586d8852315f42ba855725fd0a0e46288ab0816226a140c281109909f62ab857a84f3175413c8e2684ef197c7f1426582661ae2123c81513ed07ae25492e0815f060c8e180c1015d075e02e882482831a7432f8607011a0504936419b841a0d5a0c7c18f142e25da0c9cbd710563b020c7c18f032603bc0f9819b03ae409c4ca41d7831e064c077820d032621bc0c7896911ae01a40778e7f03362634241849318c5066e0c7819301de21bc4c68969083e265404183ab0906083436b419383262654206819b01060eec0cec0ed25fd066e1d486728327263407a87e909f219ea0c8c3bb25fd063e0c7898d09ea0ef40418672831f107c4ca415582aa1fa20c4c12101be21220bec03501ae05fc0824155a15a1fac20f87e315ea1f942d190e50fc1045e3ec81170fad05062eb8285251a29ca095c8932339045e3ee87e1031e045c3f081551d61045e91181170fb61fa43f087dd195603f442d87e3028205640be87bf02561f7a08bc7e10fba488c08b41558fba1f840c781550ced04ae3f087dd10b6127c0c487e90bbe488c85e812b0e7106263ee87e110b60af40c8827700ce06220c8c7e1093e0db40f990bd21fa16843f1923f03d5063e60881808313127c0d7818302920c720c0c7eb1b5e1f520aac1bb0fba216c2738505022e1f6c0a081550a8605f43ef9063076204ae09587e282fb06ec0aa85430a523d140a491f90fa905561f984c08283045c3ed84b90fc605642f187bf21fa3a1c3f4412b8a5204ac7d887de82571c7c0ae4117875a3a4c46e90c920c6127420285290a3e1f7a08ac021002a086a05cc6ef01710436876901c8217003408440db801a25bc7f989d081a731a45df81251945034634e8c96819334846ce85871b1d02ee69185851b2102c604a82a922bd02be22791ad1eed02ae16181930dc5023e283842e80e311f4052404381aa00bc097810a800702ec0218dbd178a000c39a4043808619f46838045801a00ce88f8ff30f09000e05d8003008a05040194045808a34043648bc4800701146808d0700060fb45e240039a0e0114680803d01763794748812f194e31b42718003183a01c2001cd07008a3404001807187ca3412001c03d0086000c006810d0862062468380451a02)) (q (ReplayFast.packedGroup 6 0x131c6398be10252358a039c5e70102115483683b7085d00d600b889d00e6124c08d8159006901ce00b80f5003a0cc444e84a500e61d2409686e3050235840fd81bb15c62b0c2058a8082372274252866119a6124c78f90151a9e03b4089816f076e0d0c17a4035802e227425282b7006a124c7228caf019a179c04084dd098e1dda01ac017113a007407a84a500e61d24096833119620a0401a8d6103f606ec3138ae480e703d425285e70102115483684c717e500d65f78331025a35840fd82090376450a00ec017003a0b4434e838b071a3ab434e8763071603b436c872b006a29f200ec01701ea1984883889d0e92124c1ec869d0396070c35b861303121acc6408035014a29f400e82211ade308436a403581460c8200ec89d07b21adc30986b30cc2441c3a484930d3a0d940528a7d18e243641108d6f0a52139c6908e31062a27ba00bc017006a13fc00e92db133201cc169801d09fe129409c8d1b023504e627f84a509be01e629c852c80e7005c27f8035003a4b6c4cc84a5027201cc08d84df0a7201e4622411b823a046c0118079188a02941ea84dc80f30d9c126807e80e7005c0398035003a01e427f92db02f605440e88f370d36016c29a41d18bc2161c09780ce82f7005c01a801d027213fc96d84a50cc213840a8839722063cb41e4827718dd05462528c1f002d01e600b8035003a04e403c802309fe003425284c91be61c9209cc4ff094a346a04ec69d1d2a14bc29c8537009e0b1c62281cd0ec501ce00b8035003a021403c8072810b00548194079803e40ca039c01709fe00d400e92db010a030425a802300e60e5c5364073802e13fc01a801d096a4b6c04280c10df9007627f8013003a008417c917517d22fd201ac01709fe12943308067006a02740398013003a079471987371d464bc4779880f056e0f1c24486270c4a1acc2f5930e80e713fc04e8073001a198425a92db00f240cc84491f5127d01e6006866100f1027627f800d094a19847e484c900f34244819407389fe00d41468073051500d62f3803480e703a407c84ff001a129433081e504621ae410682d5092632b4536406789fe198434e92031bd600d600684a50cc2179468d8cad0991005e252866100ce1a749018079002e027401a84930bc20b647458073051500d62528067002e01e4009800d00220bf4330865b0d3a027400a8013007a00ec01a802f0f660a1c2b282d705ee1ada00bc07900ce1a7490184a51d2a14bc29c853704160b4402780a5002e1d8c06184931a36134401e800a80f3019c34e9203094a198416880790ec63a541b0846321e207446c480bd0a5e3bdc5de807f027249dc6fd413982d20d0c00f85f5212a0bda03fd11b076a0d2203cc0670cc237ac330800d00ce1a749018079094a02747e08cad088e178486c849321c61624005407980ce1a74901800d094a19848f1809d1e9604e409680790926054490b8d8900fe17943508cad21c6162443641518e92124c1c69171192635843718283188d01fe90b8e850f4d01e62f082d90f4e1cc2033c33103a6194c033807901ae003408240798026004400a889d0dc6179c1df86a900fe116401d90d10eed019e32981d306622f5c0338013007600d40a886e312ce289c03c41518bce453203cc5e122ae0b6c1474067801a1984033865721c5019e33084a50cb62f5c32981d30662003403381511f7a3bcc3e686611de6179c3a983bd01aa3c8453592e700f2377c29b84990935054632981d306621b8c4ff91dc80cf4a747b5866102a22f5c19881d30ca6003437185e700ce11fc0bd91d519660ff465a417b9e42017455340678cc205447b58bd70662074c3298cb100ce37145d7800d23aa32cc2018cb480cf3c8420980670a9205ec45a46e389261d2465846d993924a9a0bcc00d02f11b5e7f989968d97189c1e346c995621b16337856f1ee61bba33dc5db0ac6094c33d46c38046440c88246c18236008a140cec105023582141c17305051ae625281ea8d53179c03f803b20fd19ee2e692130ba115fe2bf889a8cdb15842b185db004600ec01a80ff051a074c2e48f2701de194c2aa85db05aa0b4c35987770e92332a332c5db1f7a044c96e81048ca745cc5fb464d9d82247a31dc7130035182620f889889531a7416e90c6834312a463886b70c1e3112038c1a100e117ee2568db08beb00740088e0d1e59170606a8c6f0ef9161e2258492897312e484a457f94ee38945044579801a11722bac06721f515be5cb85a510150f4675d912722590a9e55080a50d220a9c31d42a985520f422abc8010d5114ae4009082836706cc3d787c3036e1f2a0d9c1b311ea214227cc5fb1009138e64181311ad112e600e92db0fed12d696d87108953025c30686b6892b056c2df8ec31d4e176488d86890b9912363ac842886630034198448b943a3d32242c4f709e2036a1adc57906b510462fa84108907156c3b344638196307222fc01d0c9911760c789a288b7182472f4137826e141221ec43d243d0bce2ed82f285ff12bc17f43658d3a0d92223c233128d104e84b8788872b389c1218da084f3199c7b981f304f10c460f9840c84f30c4433742198bba417c106912512b20b5483f86c325e9085613c8c7c82c7057410a898e82bb408c0b1898702ba107c4c7415d82c6261c6358059131a139c1ca405980b2) (ReplayFast.packedGroup 6 0x3407e867702a2082410a8ca50c7a38d42fe84d123b62e2400d8108842b1a6455e8217148d082607e867709ce1db20a8c0fd0d320544652820882a3003415083b1205e3ed42ce81f9105e4a743e441179fca20cc34c8ac12046292c635821709fa2a6207ec0fd1582443c07e8a9902a21a6410b9099106503f60a8910f0d3203f406d85032132207207ec0fd076240a207ec1510d3242641b6800d022e13c407e4151a21e085411085a7001a054451a89510ae223ca0a8c56702a2003432081631c2a139c25e864103f2244a10ac2150443292c70a84e7221e1f3c54c4215a21e085451a85a71c060cbc40384f1250e28b43d68a42842b443c2b381510762443c2b39287065629c424983c51aa903de17580f684132afc5248a97042e20c20fdc69b0c0a0b2431b41d1883e2b1a0e1c487032f151c0d78625056e1d8a041c3610106065a0ddcff513bd06262a0842682f705ec136826f169105ee598826b166505c6340838b1d8d05ae8e5830f119505860dd80da82a32a5420f9023153505066358330827311bc193407f82d605a4008807e82270c1432584e90975037e42c838881070d8434e855d04aa1a4c3ae80750692069c0b24069860a166c1844065869e1ff4800836f0a520aec3124063801a0a847f987fe80bf25ac438806911b10156240896b10e226144a587e711b100de02a80651a5a0194031805f006e020c3a8819b1ede1c6a041c41f00a90196032875500be020c1a7903c810701943aa805f006e0dc415b8e0a80cb0154333866f00ca168c38b406580aa018c02f8065001a349c0c78729206209e43d14065a532017a031c055006e018c3a286670cde017c0328371069e020c3af869b0bee38d410a87170f421d6a041c055006e018c3a286670cde017c1b685a50b3e1d6c38b8bd900d5019602f803700aa0adc705875f057a169438e874f0eb5018e03180371b4a00343cd872c80c3176420c86e70b95017e02a803706da217a01bc13900c2015401b841f0f4500de02a8311001a018401b873d1ee61d5201bc14101be0154351920f208633040b08037065a020c3728dc31b96398438b8fd7022500de06f920f0d4633040b0904300ca017c0318151006e30ec3cf8c5e82a3037c821920f08e2177482f86a3198205040328063121605442178d311a750586206805480c3015403085ab0cdd018602a866700c20034396406180aa199c321814101be0184032879b0e9a1d1474a85290a2905060a083a701bd0506006806100c60504396872f05da0cea0a0c055083e30c409c805501be1a7466081610cce05043cd875e8283037c02a866f065a167c0a0871682c301840318e6b0e8904e606f8ff90271054694180de8273015406f841f0ea2199c09c832d0b4617549608716827319bc02a412d8212198487140df8eca015427a80551b5e1d1a02ac0550eae01547f980de82433d8c12a82fb06920da418e40558d32197402a86868227019402f8ee118590156006805481bf00343a1408987a20222042c5d908a2116403e86f480cf47fc45240518cc214143c48b5e806b226c51981b715010076028803501ea00742ed866100ce047c00684a501fe03b40be80230226094c1464051806a00743308067023e129407f8bd701da008c08987090cf500d6330801d00ce047c01a80510c0e4b1474e80d90045014600e866100ce047c252911300a2473c096903280a30074028866102363e1488783311ce604e2028c067003a198408d8f85221e0034252808500a2444c096812102a23c0c06f82fc82a3155409cc6b30071037e00e85db1e0641e406f80792101048633084a5003a02140338051222604b401a811f09fe1704090412d83ca158c1794121823e003417e86c10906196a028c0350cc20074033811f0c0e156c74e8050810b007488780670cc2047c08d8f85010a00d400691cf21c502162aa855b0ac61acc81980398662074c65a8653083e1ee201ac11b00ce443c00e800d094a1984009801105fa196c9628035077e29e43368664806b443c00e8067001a004c00882fd258a198408d8f85094a196c2aa86b300720adc01a87490d9500e600e866102363e1424985db007200c483740398026443c090808500720cc443f4121803a176c62e411f801a0fa208dc39b0039019e00e85db1142007412a8d270bb6129433080670ba6477c2d885bf03ca00ec88d825d14f23d34345811f25cd019e00e82550bb63cdc0338f630692195c9274067803a019c447889d0926443c69387150d6603d4198811b0cae15dc36883991b9e331208dc067003a129433087750cb5019e00e82551a4e443c2ed86610b5e019c27f833102364a6c24981211bf24a5c8c5816104ba05a435990951989048600e806709fe349c08d811f04aa176c7b188230692373c14e92e6823f095462b8f6306920bec1b48120823713fc7d6902a80cf1984252801d0b5e07940338bd7186e3b02033c01d04aa12942649061039e30f432b83990da100768878017802e217c00e811b013a019a08dc601002d01ce74c8672806b082c077401d802e03d43004017894a198400b80f5003a047c44780ff1386079420d401d802e227407a8171094a00741988035038e1fb40398749025a0a046b0811b0992355420789931bca0e4c6498c4708722f8443682b109a2359208dcea51bca)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc003800d0342072c06481af00ce45ac2bf40678abe046c0d7916b1b7e02ea016c02d0656001c194837f06f206bc34e800d034240f477b8f430d2602540e580bd0bd614a403380c91eea001c84581c302373fcc50040c988ba058c6df896a80cf06bc03380bb95860e0c71288b480cf06bc2bf80630192046c05d84ed00ce283208dc00d035e15fc0318661003a129408f90d7260e079427b89370ffa24ba064c57f09ce02ee3fe8a29118e38945684031a44a21c2016c031005a175c82f918f019208fa016c69d005a0b4479f83630d8e00c606181a0805b001c7018389250216b4006836d0176032447f8d3d0236050411f802d0062312410d81e1015a0764695900b0dbd05060f981df0556087c80589270e4624ba08dcd3d048208e4672802d055631245428d2a81930b740d040bba502380c359400981760322003c0090d3a33040034047801a0622003c0090fe200240238007081a154c196800d03e60e8c0a040078012197c006840d0406001c109804703ea36b432d877d05f9011e0dc8009081a001c023865f001a046a0fac009065a10340f9866b001a0e8c2d4411b8bae15540f78541260d001e004869d06c23a54348811b003649c400381cb00e1046e004869d06c21a4474a865f037210f492d90f280e702841254009883e046c34e81f5065a01cc12981c900120ca46f48f070d59094e19686090ce501ce0fa841f02360cb407a807283eb107c171800d04a60bcc49d8dc103ea0552179c2530c32107c73689a685c7046c16dc36109520682129c41f13ce199c33785091bfd0846349847d0d21046e08d821104a619ac7174253883e046c34e86ad0cd6139c74c8d7509ea129468984c91caa491c0888f19025e094a164ce990ce1084620f811b156219bc335832d1c161aca0b3ceb902cd046e08d90590372107c16483610421046e0dc841f05920d8408d821184220b5e3dd8fca8237046c08542c98d3a107c348860704230cb40f1c6fb0ce506e629781b88013002427941b98d3a06e41088bfb0b76107c0f181b90d3a49b45588f37113219c2108c53118e106e61d381e3083e1a7400681b904220524349834f0592247449d42c9865a3fd473289a684bb1a747a142118d3a14843d28523096611dc34984291c1229f20dcc4ad074e1484794832d037248420f1c69d074e45ac76087f1081a197c006854108ee10a42e18cd90bae181c108825d03c6319a10cc2d5041a086205dc0bb0b06160468b4219843200744e541398272069c6ed42af8d3618dc3488eef0d1d0a8632f8d14830313d42748a9a8283058c50c8f6c80cb0504520812b147e019451d85a10d3231ac27384b701b5050609589b1147e019451d85a10cd219ba032c12b147e019452085ab054101960958a3f00ca3f940c04065936200344a782e90de628f40958a3f17b226c434c8fe518d6139c06d8065028212242a184c30a52280c16b864885433fd44d8412b855e28e41508a3b02561e84520412b854204ac51d42af854228ec157812b14810abe156885e8543003457a8a39129e107c520841121ea28f42ef85e114560abc478412b9c420cbc4d88ca5147a0a8451c917902560192150cca5147a00344a7859d1d1223c42f08b8905aa17ac629418181b628e42d387830d3212da0a0c501100a036c44584850ad501962d6885f001a0b240328ff312f1019606d800d02820a843e390311042060403241418d32036c3c584e7028219f2032c69918d6139c3c5882710261f1c24382bd00ca0dc2164c00d1fe6253a157c1f9075e3ed20c0c2af001a0b240ae87c503010b2663584e70bba3dcc0f98f870af90abe2ee869f021a3b94302905f044a0b247b383a9057e224c16c863f018e08ec0f9800d01b61f14157412b8bba0b2434f8af50f2e0ea4258812b057f14e47cb82be82273fac89c4059855a21ac02c885f13de00344a1811313b50166156885f0bba0b6c26082c900b217741d58fd10af90166006869b00b2120446c895d181a252c513801b10e2224c80f8bd485b721ac156885f0562244216cc2c90d360294550914685af34cc51e42c98d36180c9758f0e855b155482d926f187e3d7c2fb84530aaa1a6c32f903d15aa3e3c156836b0782096c79642c789ea036a0f2c66103ca1cca15dc5e312d90ac616382bb148200344bc82670562006c50686bf12c2276a163c8a50576290406d81b7001a25e445f837315720d3c1bb869b0d260adc294854708fe0f3c1aa8aac8577099c15d8e8b012a0b8c163842321421c3c53787d11f96197c1c4879d15590b1e15d8267156e01fc506800d12f20bac7458093012a455c34e8fcd122e0d3c7a1882d1bed0aee006826715720ac403f82bb058d01fe34e8e9521e60d841d3801b009e14e40b4909d00fd0b1e55b869d001a25e41338a0d1aba0bac7e683e522ee0d3c55683891dee3d0c82785eb1536178c6db8a6e85630ac4006897913b640c463e8aac857707cc47d42b1801a0c4c4bc40ab8cbe136201bc03701550a7601b86f8853700dc3524283806e3922140c0370d7509b601b8e4a84d700dc71e42539abe2f941f684e2844312243a04215890e22e463e85eb03e60e52104cfd50d0a0a6a07ec6992046384c27e80fc834b46d431e40fd9fca03f20a8c1a5034e16da07ec0fd0cee139c34c815101b620743c58a3482a3) (ReplayFast.packedGroup 6 0xc03982dd05961a040834073800601cc34290f480e7028c0018a6700e60b9406280ab0c9e02c41148ec70b2217ac08d8b7d16260ffc0a18b808237197408d8121083e2b943f791408243197c32e866115de35d4250411b8cbe19742d385ab14ba249c56c8489117102c65b18b5d08022c0a039c64f00e502ae533864f019a394c47282e481471974051833100a1028e00180a30d0202ac0d681a902760f5c32884df0cbe1984657811b02862d741f980b08237050c5b140b1a53e2d62055d1d72555028e16282d30d021aaa039c0a3016101367f982468007197408f83890006197c331804d017219740398599023501ce32e865f0f31013632e811f0cbe01344fb865d0cbe198c36b404d8cba000c08f8663009a046c22e404d96c608d432e811f07120adc5898f7d07ea189a021c65f0cba1aca001c04300060b3444989b9030a04ea001c04301560314039864f0d02197434282cd046a01345b18b5b000616141c4832d0bf218d472885ca8087047c03980ab046a08c416f80a10cba0e2416a865f0cba2cd40018b630b062d946b88b5d048e010c592831516ae1a343b48b61165614fc2ce8ad88087198402140ab80e602ac16f8120830b379c23d9242809b13546f3804c82430b54763865f0cc2198c11e88cb1f45047e3308046817b2df405e8b1281570b7c055862f00e60b54166811f045e047c0918121168a2c4c5c28b3d053e06145b783e307f22ddc5c084d109aa05145c18b29165e11a413641858cbe19841e28443089a123c5bd8b23030a11946b541218cbe193c32e86610d0a064c09083c50886372c2e58b4310be0e220c9c65f0cba0fdc1fd8afd15fe2c542b4858313e236bc1c441218c9e19743428b0716e22d041f7858316d20e247c185cb10bd047e32f86610cc608f45b18b03022a0fec1f78f13216a354205ed1631d920fd45b740ab85c2455c330804724861a14340865f0cba194415382bf1d9230246a68b0716de10045b5407d807a3afa039c22b04522c0c5b183fb08020fbc5ac8b5d1b962d6a038c22102c5019e0ce8c2680c32f647e08acb0711011e0338061008e00349408071083e0ae2038c66b00e23fbc1e84061803200342aa85d70155011e023865f0aa6019c30382850db61e541cf806104b606d4796406180ce0184003806a80c32f64023c41f15d602f46d7401980fa019c2ec80731e8e01f400c80470282019c0308193253e064c22d855b0bb206e40e1820109320da48d4845880c301cc0338047003206e403e81410242001c08f8061002203c48e187ed010901862ec81c30372018400f82fb085a47f41b382e504763b3c11c41c380ee221c0c141038bb205942e3810280c33a9c305860f00c106e617c925080c33a9c03081890932021208fc07300ce19ac0a0804700fa176463e8121000e00f41e58ebf043a0e643fb84210bfe1ba40c4822509320b9422a839d102208ea039c07d00ce176400c8141008e04840068e010076086c039811f003e10841dc8e9f0109047e02380191c020484006803b0436019c2aa865f1e5901ce2aa865f030601dc3be80730932008c1dc808480fb0504006807d03e602f4044d0dd023d01f6023840d111e022200cc01900fa06d6109840c80fb01f4023815f011305040da407d80320054023815f024200ec367929f00ce00ec03e8013000e19ac078802f066206e40448607054906e67c986310549022603385d908ae055c0ad815f0d2e1a4434080891cde172492684cb09ae1aba044cebd0cae48f200cc04702ae056c20f814100ce0034753801903e60224305860702ca01dc0b6865f0d91022600c8067008e056c0af808925fe262c32f8eb90686073a044c41f0282011c0908067001a078410d81b905f208240444019808e057c0a0840d003206d60da81b881132ac40448670836b107c2d58ac715ae2aac1c38d1c8033001c20f8141008e0484033840d02b63a9c0ab866b0bb2182c307860702ca01dc0b6818904b600642e8868d0ca21acc6ba8f8316c604dc5c0418980ee176437a822508aa35c48c4416d8bb2056c24a825b0686059c011412180ce01ee12a85db00f60a3466d82d30416048203dc07500f60486090815b02ae0c72023c41f008e05b40c481b50ce2107c0b68e78836b019c55881b517ad0626297804682db011c23380670bae155420681ef084a4bfc297871e808f011c2338141083e05b40dc86710cce0c64570416d883e39e2044c66b0111011e335814100ce107c02381b905ae2ac43388089811241d42cf8ad6808f05b427380670aaa197c0068047131631f416b90911f76389c3068dc906be4bfa0b6c067028219cc16b85a31b5e16ac4fc404780ce028c307816d0312197c2aa8e270db6095c02387910efa1bd20c4c007001a019c307816d031219ac0a0841f03720b5c558856f07a21dbc33886c509d6464c4b0891a8373107c2c541898146176c74e824f0e4e09ec80a906d1eca00fc5e4416d814602540a08498811319ac275808882834a04033411f9b56063a064c211255502f627782c680e3107c3584067800e217a027cc39005b0d8412e802d039a07241b0869d1d2a1a440278070805b00b403380bb803a01fa033d023000e0d840d7869d1e863a5429487890a8a036c89084ba805b408c016869d0c0e1a441b0816d24da0234799855f0a52)) (q (ReplayFast.packedGroup 6 0x96330865d0f12136c0988b5a800b000c0028af900de01ca002c00309ce04440028b0703162c4a002c00309ce197c330865100fa1382001c025161e014c00280250cc2197c34283c5161e014c584804900062c04028803f0c2e1a0431f8637088612445858dd908c22c1401b8b03030a2bea012c65f0cc20094021805300fa2db2029c4d100a1010e01283fb00a213445c04025804a197c33083c500a5009602984310006197c32e86610cc600945ba8b4f008611342828b1d02460e3c133826f223a2cda012c0430cba198434283ef17021414091805109a600fc00186810922110c22680a90c6e2d540558b2916f63764012846116ce0a5c0ca829c80a3194402884dd010e0144059810701890146028865d0cc204d2028c09b0146197409980508147021c32f866116be0fe41f68b5900fa2d6a04dc087023604ec32f866100fa2d62043c651010e137c32e86610a0a050c58140878cba198403780730a0a2c3a002c005162501ce0018b010cba1984342866301aa026c7d18af7051e2bf4137870480df04c45814043807e000c8b3403f807e000c11d865f0cc2010c0378b0700e62c3485a839716120f9c589406f80e6010c58683f31625010e039804300de2dac0518b7c80df01cc021806f16e60fbc5be406f8cbe198401f800322763afa021c891024200fe01f80730006010c5a8808700de09a46d18b4a80df000c039803f00862df406582270d0a2a2c08f4043807e02c40378da30086000c5aa8b3d04d22d32037c03f1b4602c4001807300de02d401f86850512047c5aa8b3d169a458c05e8f83170a0cd45bd411f8cbe197408f892a819702c400182408163077c01f8681127901be0378227160501be01f8b13023e197432f8003160201cc586861f15de198c3428afd151610fa01fc0b1007e01cc06581370b1a2df45c2806f167a089c5b1406f8c3a0a6432f866107ea2dbc1e2918d086201bc591413780e600fc8b140cb807e2c4a058c03f00062d5201fc003007e2c04039840116a100fe03980b1007e186c30f8b7f0b1a01cc1f78b72807f02c4039803e810f2ce41138b5c807f197c33080a307de10045b98b6b1d7e16341e2918d007e2dfc2188b1f010e2ce2058c0730cbe1984586861f01460f9c5838b09078a463475f858d08622bdc01f8b1515fa021e14c806e80e7032c03980b10006197c327865d0d0a1acc11d8137024605c4218818b02f6110c22680870b96163405581531a1d062e1fb83fb161d05ee583840316d905c603980b10006197432f823b0d66032c32786810cc21a141e2877308da163424b80c1010e172c1cf8f8e810f1a14001828f010d04de24980b1000601cc32e865f04761acc5f780cb0cc2194409b858d000a1fdc380413780e6197c32e86b3019602c4001864f0d0a163c0b89141026e13c41478b0f231a03120b8c64f0d0a13ec1968b0f0b96110c0624137819601cc05880030cbe19748a0826309e22cec5878b5304de03142268b20826b050c28240cb8162000c1208135026e05c2043c32d03ce032c043415380060fbc1c78b4f04de2cda09bc65f0cc201cc05880030cba090411d86b30ca2054c430868d026d054e340858d09a21a3a065c00302f62c6c58b8269163102b6065902480e702c40398b13167a2e04092818c80e72c4c05680b100061984039823b23d2008410e8f1300a501ce0398153162604d4058800316aa2cf45978861170a135414c846904da2ca2039cb13026a139c0588072810f197c32e8661125a24bc4888d85124d01ce23880030cbe19845aa8b3d0476062c02983c5089a01cc21880871645062e2c6872100420f6a0a9c4e708fe1984023865d0cc6150c40141358cba19840a981350a09061632e86611bb902b605680b10006197433082411bba000c0b8c14302e1054e0658eaf093211b409d40ad82a602c40c28b810162000c32f8661031a2c045828b09052e01241ef8b07078a110c226843116162bdc2308029015a09bc746818b03322bec7578b10831b000c32f865d0cc21a141fc83ed16d22d3c1e2844d08620a3c58e826f071e048c382418595fa2cdc1f68b3a82a72c4c5c08125820e02ce01e91508153000c05980a916350486001823a8163000c32f864f0d021a143318121016200fc8a88185044e164c0c986ff0ba2099c127819d16ee2dec5898b55168a012423080b3052a04943498b671e662cbc0c5836f04d5049609080b1044e193c01f91510b26047c32e8389024a198c32f8193030a1a1437f85d1033a2c4c13f8b23168a000c5aa829516ee2dec230868d02a62e0c597818d1ad60fb4039419d87562fe4331865f0cba40a405c4193824202c4113864f007e45442c9865d023e0e2409284710c2a025424c412596862de2058c0b1024204945898107018a089c32e86610a0a000c4f04125824a048400183fb07ee089c58789e107210496090865d0cc22c1c0838b6d024a0ca428241258cbe19745b7810716da089c26a8b2703262fbc3f681251659064e001810713c22db20c2c65f0cc20e6422183cc824304845818b59007e2d8c8a883ef16b50486581811b87f62d8a029c053000a0df2083c40322b503165b683fb170102c61c080058162001458440b187c20fbc58340ab96462c741f78af681470fec1f98b0c80e7198c5898b2f170204941328b288007) (ReplayFast.packedGroup 6 0xcc40a18255047e2e1a12ac19504833fcc0cc423f9852100c49b40378bfa093c31c92bd1c6a18f40068253048200dc11f42538fa60c5a127c1a522ae224a0f7c1eb03f207ba0f2c1e501b5092e1b482d883cb019470c818c806b00d41b981e4848f3fcc0e8405f97b20882002c00500bd05e60028178809b00140264239800a3972028c00500a100c60028030846300141584061800a018202ac00500a9018e0028062806b001401a422f800a200a115c005048d08a60028652844700141e34221800a0e2210fc00511a90876002843e81d70014075421b800a1d2210bc0050865084e0028d4c841700146674209800a1cfa103c005140d080e0028a548403001453241f5800a29ba0f8c005139907be002890683d700144b541e5800a28ca0f1c005152107860028a8083bf00144ae41dd800a252a0edc00512850766002897883af00144de41d1800a276a0e7c0051221072e002892e8393001449141bb800a23f20dcc00515c906d600289ee8367001450441ad800a23b20d4c0051451067e00289ac833b00145064199800a23a20cbc0051401065600288d883270014438418f800a220a0c6c0051149062e0028ab8830b04c421441818a5217ac0cb417b800a0034630848082eb178c1dc827c82e314bc00c40a38e3e0062023c4a700310016002804680db028c0364085807a021204dc053246a1b4448686d104aa026a0b6c5230031059e202815d8a3e00620a0c70b003104d60cf87690f7903ce09a81b30281037e17680f280bf120446c816312962354438896b00be117456d8487088207cc1d5917701bd0496092908c82ab02d40a9c02d188504fe5eb8018826b054c09a83f307ba316c678826f1a9104d609a813f07ce31541378cec82a7054c0aa83e11a8233a41378c5082ab352c67a826f18c5054e62c8d4704de33ba0a0c141197e332c1f08cb88283050465e83e7196d05061f983dd198504fe673826f189904ee09f908c826f2e942858bea826b35141f38d3e8007000c0b34133800605b2098c0030a81049600192ec8243000c656411f800647d208dc0030e05045e001926a8227000c0ed4111800649e2086c00303e1041e00191c88207000c17f40fd800640ea077c003099d039e0018d148197000c1bd40c5800636ca05ec0030a2102d600191068097000c02540b380063b0a058c0031f4102ae00191908153000c8c2409b80061472044c003212101f6001887480e7000c8a74071800638ca035c0031bd5019e001868680a7000c32d404d809a0c22028d2330705001e00980150ac90016028800500a6001c2eb8a1d2065001e196885f0282001c0f9800d000a0ca497884931ace0e8c0384053800e080c002405180a2003400284fb09ea055413c87f480a3050400381f3001a022201fc3bd1dfe019c20e86e90b7e334c0814007881a001620f80070b720014003804713ce00744718aaf13ea014401f89a680a3001c0238005003a0ccc0f1885f0b4601ac4f84005800e001402380f50cce0b22024c00300761652021c0030ef90066039805100860124403801900fa290c27b805309fa01947c3898a80e7010c028801900a642fc5258073148e290c2d0848924a6292203ec0191c261a6400c4073803231ac02880430092201c52184f70032014c27e806500e6178c08940738032014c024807309fa3d440864073800613f42a98683040e413a029c0190086014407e8a4480a3003400c8fe500a20db416180510032057427b805312fa42fc4c184890f51014e07e801880a3012400c869910323fcc00c8699139e1fcc10b89dc80933f9400cc003003201440298f8510bd006604d8019009201cc20f805080e701f402881bb003301442eb81b500e600642068203091601ca051c6b5050501f62d5805080e70034039807d217e028c07e897c814701cc03e90bf01fa3fcc4ef407d80a201f403982ad0086217a043cc23200501f60218005083e277a039c00d00fa01cc4c18e6d142101ce051807300860a8c526888d02ea021a039c0a3015201cc15188aa80e7028c03980a9836e12243bf80a921621522054c489036e22fc2a48919003a0602051c00d02c601f4736838280fb01f4051800d1fe6058a043cfe5100d01f603e80a3010e010c0068ff312a206dc70c834f022e16dc244900c8147021c03e804313664a444ee4087810e026e021800d10be0aca043c043001a01f404d89e315a2021c0c7409b8086003404d8951149a021c4d9409b813627744f281b70efd026e02180a3013600145648ac30b4e122431382b7057a2464693863314160e22051c00d1a5a261204dc279158606dc0cd8041123101f6021800d10ca21e403e88ab010f09e4002407d9152010c44688a700e712247f290cf0f6d01be0018db480a7001c028c00d056501260e88ad08087001c0069023056500fe42f827501ce217a012c0031de5001642f8ff5000a00340ee80250bb2176c077803783be1cca012cff510be001487f81dd008e156c7ea92190446007478184a500d60bec1a1833d17ae354c6e784d103d50016940866b0d65000e0028003027e00dc00280030cc2198c0eb8024806f3794001402580061984331813f021100165b18003004a2d6c1f583e70009009600180b316b20fdc1f9800596be1dec5ae40038006139c3288051000a0fb4012812509c1))) (q (q (ReplayFast.packedGroup 6 0x8aa061c187060902567f9818e80e33fcc0cb404b98162fb45d44001812a0eec1e184c50002012c03892a0812b362c79d80c3012e02541e191d900ba08b41198bbb18fa1a0c8758261021a2064198838b019e060c06c864c819f00341e1812c819b35942858c92817b46e40964099856e0b541688222811708842ce8178811311ac92c404780a20572020c013032a064c0b181b7000e010422e40138026011c04c80510112052400c40898026077c00b808903b9011e003845d011607ac0c9801303be14a401681628027022c0f5800708ba005c34e80bd02c603340238117090203440ae80cf0025034602385292002139c38384c920d20182067c7a502ba18440c240cd83d6001c22e8163090e1a741b6801703ba064c10481d902e21e9434985eb03b60d3c894862505da3b5c19b82930292052c0628481006e1844066817924762e6c72184091d1d03362f2906b02d900de003845d006e02e2062c69d24da001c22e87a50bd644a43a780b8817f1d3c0bc40bd802e07740c9814d0d3a022c0f5801d03b2045c2a6408b816a022c09f809983be005c0ee8193029a0222045c01703ba052405a81df011347e40ed407d8a0e10aa036c50702dd0066290801880c3149400c405b8a4e006202cc15f0031015e259801880a312b400c4037a046018201ac007254500a62f181d4802f005c88f8163000e117401484890326058c003845d17aa077c06881811d2900a600b81d9006a001c22e802902f605646c28178806b058c0f5801d20ba0762016c1b71b7d005e00b8029805a00a42f58d27033600ce0f5800708ba02e48948162805b001c22e8d270442038c2d88a0b02f100a6003845d1a4e08849158179086a1e740f54021804211740b1911521fa077c014869d0059008601082670f7500b688f84b6805300842ec88a0804307740bd80210bd600a434e869103b60d3c7ef4029804211740bd85f10bde099c10f81dd02c610c410481df057a09c413980291f5e22fc0208353037a01b2010c267043e05ec22e81dd005a077c21d81790bc60082016c1630d3a00b43248529223e38c2016c43b02f2122431083072229008615e85b50a96206a009c405202e0882007cff303e1001e00380e70066003c34d80890c7d003e019870d001e1a6c01b865901be006c2ef801300b200847098679089200b405f80350c561a3c449800d08f248c40054035841e18e2016c0330d36008433c8c4f0e1a006c00780591fca2a8402b927680431a6c019870d001e0be402c85dd006e196406f801b004218e455080c5006e003411d81151f8e2404005402180661c340bd85df006e0884009869b05c218ac44980510d2214cc23a8479069e006401a8bda8027177c01680bc801f00cc3868013182e00dc00d800d004237f412f834500fa482c44986390d1a003a010c0330e1a004c60b83a10d3617741e782e100a2092c09c834c8027004c2ee905e8027008400983a100661c3400d80370d36022431f86390bbe180c0458099019a016c0618ed907b61d8c0628679046603ca062c0c50441033606786c7005a074c0a2831a818b05e402d80c30ec6167401c409980a207f4550408987420b8462280518d361a3c3498369154100ce0448033006e1a6c6d18109127a037c17c805100ce006c01b869b0c5201641a5868f0a3201f2044c5e103f600cc01b82af0c5e368c33a82888067289c019405986d2027c04c8e1080670e8424780592502039c01940598d360d84016876304b20b3a019c08900661fe485f869b0cf2384c00d800d00b101f60b48db101c203da02cc23b1196391a019c00d011200dc110817b00fa0334062886b00660162062c1790b3a33ac7f8407d891e1a6c03e4089891e1a6c063807d954230743474035881600d202cd0bf00b100960068130800f1a6c01b80c5001a074433b819f22ae01f400384cb1a5e3b8c16081c5023212c432c84af004a4aa47e28089215a1a9a044d0bf034a0f142ef810680fb047c1ed4007818a45e4062869b057e067c00681d10cee0c342728007006e037c0e290bf0cf2329403e8089055208d40058d710a7502260448125047501f603e81150226232c17e4125a33a38a2044cca5217e00dc00681250015001e06281c5217e00dc00680890fee0f2c00982fd00a6329400341d19fca03120e2d0e10189069673e800a833f408c062413181120f2a07bce0d00a5037e038893c804b031406f80251d820034098848c81bf3294062c0c5250205ea062c12b018a00dc11085510b5a003434d80f703b6065410f80de81ef003412a80370442154434d80f68257003411c81dc818b16b410c8179018a178401b82210aa2167400e902f0ada07440ce83f10255061e17582e9033d042601b8da30d36267c2b1893c80ab076c0ee8195181a077a028c0370bba417c4734037844e4a7471a81e7049e069404683610d3617f45e892bd0c7a003420a8037030e222431c8597038a0c5c06085e922d63e3c734805500a2134486c810880a3018c006823f23aa0d6c7368050847f43641e28772844f408c0f3c69b0bfa093c5e890530bfa093c31c92bd1c6a18f412981e704764b6402441e78bfa093c31c92bd1c6a1f4c01b869b082a06941b5801b03ce0cbc00690e10211079e127869b082a38d495e85fd0c7200dc0f382270c7a30740608253001a) (ReplayFast.packedGroup 6 0x1ae838806a80e70724838816280d739b40d640678436124c623405f8d3a1a3c3088c7080b300840ca4057832a0ccc010403f83b2447c7494011802200ca01ac5550136452c1ab40338066003400c801b0006175402f403380320b6c00d402f8d7a000a014c4a5191d007e00c85d9003500462eb800380b2006401f80570022006c00f84050006196432b82f90b96174405485eb048601ac0148079010e26fc8d4803d08ad00a600c8007007e006c00f84050006195c2e8824300d6172c0338011068600bc3068659015200cc01491030772022a019c03300ae001c249821b0a92150c2858c91192a0dbc25d8064806713a41188816805f001c2e882430b9617ac02b82b712623f9c22a807913160eac10d84bf0c4a062a015c5390b79000e03580190036007c202803f00ae00440018347069e00d41108007001a1b6c2e581790a9601ec017808501021c8c1158f3d00560652017c1bb0402233c0ef4003807e006400d802f04b60f4c00f840500ae05247c9850f0a521a5c0b2803300ee04cc22b800300524a7a033c1b903923d241014033803200fc0088057005e090c00d825b1f26052428785290d2e17ac03c85c502b631f403992fe805f007c2028019007e015c0088221001a006c0038ee70ba2173c72b8345069605e42a585eb0d120d3c0a4807b016200cc017850e803f007c00c803f00ae006c289814906920d2c32b85cd006b1a24033402f9e7a02040eb401f8022368c00c803f00ae006c003850d0a523a542898149006a00bc00f85610b96021c0448290811711440e18498811308841dc8ec90926086c6ca8d870b0a3462043c5eb002a007c00c801b04b639bc121803f00ae0044110800d000e05e403c8115031205941e982e7200619a41158723032d00be01f801900ae14342948513029200d474a80111b4639bc00d8007010e195c88185cb007618340174087801a00fc00c80570a1a14a42898149006a3a5400882210036001c1a3834f00ce1a2436d85cb02f2152c03d808103ae3aac0ef408182f208840428723010208ac7558194810b065c22e821d1ee502062d383750a7e369a03dc1b90392233c0b140798442001c006817900663cf40cc822b032e36840eb402fa38600bc6e881c1066208da01ace950022368c00c801b04b639bc003800d17fa172434b8369067a014c07e807b24b201e401d803480f7106405281c300ee060c0e08a74806b4964044809701a200d403c91c3005e00f40e38237028624fa03cc0431bc1004601f801900363f5490c840500b2015c28685290022354c19e80fc8023006401f805900ae006c90c84051faa01e412d86070ab60044021860a80af127c02b40118022116c28685130a5205246a991c3015a021203ccf3124b100fe00c801b000e0034450803f1faa4864303805f0f2a0e7c07f84a280bf00640bc805f032a11740b181df0b4e43f202fc019009900fe00c801b0442017c01f819905d219a43c3808702f100fe02f801900362284003807902f201ec01f8081032e075c10a81f08103228402f807902f200643c3801a80f708840dc8203057a168401f821b0c4d01e62b381f9003203d425283310092022c672405f803200344508007032a11740b181df057a03d446d8062805708843348007001a117415e820902f202e48018f7d0e4614341bb8edd05e20bbc1c9802b08ca06f40d885f30535015e11881ce8033006403c85e70102017c0ad8341067e015a02fc01900f201bc345836106d20d9c006805f1e3e3a9403d81c7027a03940788f5702061b0a03dc01d1e3e179c09a80a503823e8c3fb888680f3007400c8361069e017c03d800700ea016602c813e80eb05e403a81e103ea084c8574075881601d4100820300ca0ecc37b40758816390c03081b901d60dc430d902c80c3102c03080e7042e062c1b9853d20c501861d786f68033055400c807901461a5a00cc06104a2093403d85ad00ea179c0408d4f00320384064853701223112070c0810bce094478f803b0686000c4df40919e66024422a801f011d0326404824d000e1a5c6698aa88033179c128824d00b20d1c78f803b05f60244255801880eb0184126824300f6003400b805f02f2028c34b8691188a05c43418075051e07cc7b986ed081607c2051c05f02f201ec2a788f700c3017c0bc807b0a9e0d240a4805901464054030868302fe0a2a030c6930d2214a42f58fed00c1028e1a4815701461a0c06440a3800e0adc1a4805902ae017c0bc807b058a4aac1698c450d2e184c23b8e5304420ad407b86eb03c501ee03d817a80af3d9400181fe8033028c00c80570d85018600e8e1d03e9017e2f2806b0e2a0034150817b002e0184106805f02b20384071c40b001d03865ec822102b2038480b81e281c32f6411085e5182a090c8bf8289056e03ca066c493043603346b0405f8e32038402f82a10a521c540bd80e30816405c073cf9d0315038e38a817b054205640f185ed01cd03862f287151e6e0f0c1dd868b0c763d32030c00d002e1c540ac80591982038434583470cb20b9c32b806120d20c0469440e180b2038405180190caa0e9407140f7988a45fc079c5eb0bda22c410040e782b20a842f281e317b20834110911904860a2415b85a10c45038e2f286c3040a00f42bd40e180b205b2068c0a1012e11ca067c1f3242a)) (q (ReplayFast.packedGroup 6 0x365c0cb4019801e0034003845d05d60c0c4b08196802f003c0068e6d02c5003e00780150255003e00d800f0366001c0bd83830352121c00b8221223217b492982430c4a169c15b8179041a1c642ba8286802f001c0d4817b17b205e41d785a72059003e0a980010032003400b801d000e003c01380211fa602547f9819703ae203402881711da100860288028803b003400b817b01c600640068017003a05e4660800f004217ac34485b31b6e191c121909e8043006401380210a521a5c1a781e5004616cc2a58d8a804f0034117402380460eac21b40238bca003400b8007203a01c42f682208043001c00680e71e1a08bc032802d0319007600385671c861bb42f5824300ea0d3c1a283490d2e0bec0d390b8803700742ed8003001a005c01a81790042169c00d4021801a005c041800700d2080200ec0010706067400381b30352176c05f83b31af21bdc90d82208037003400b81791dfa07cc31982b701323fcc0f891e1036900460088019003500560408007002a00740cb4015802a00740cc818f036a22fc0eb401d9fe6002200ac00900fe0054120800104623fcc18480cf1ef500560b88e94801300340048015035e1a7474a83610ec608440154015801200040ec91e31d2a058c294854506523042004c04103bd0006003910f000200740bc80090b4e00340424009803a000400484a500910026887800102f20024003800d003a008400a8073206212240cb4021839612240e4401582c6122422e4009801a002400a8031004e443c19880010066008400481790fda08a4651801d004500ce8878021004e005400480010072443c0008179239e0eac816817b239e110c2ef8eed0c5a48bc2e54031a39e110c2258a79221e473c1d5800102f240b40bd922f0ba207b47814027802a433400e8027221e0004026805880430054004800700422284227844501da00c474f8eaf08e21e92018ccd30002443c01984a50061008688780010012005407a84a5000e00cc010844f088a334c3f680ed0063060c036802982e20572010c01501fe03d400480211b8a1912010c0f5221e0cc40008009002a00740038063006605e466987ed00421b7406940158012001c24940098012003400a910f0002007400384ff239e12e41d584a51a3605e4816817b14f2044417c806b00b1008e031825503f2058c0c984f71d350056004800d0046009c00a8cf4804f1a7405980ba802b443c0008179003a005412a4023a21e0034000833119c2008c019804e8047443c000817900c60074010c0150392433c0dd4015800e07e40104009801a33d4887800102f2008c00a8009221e00040bc83af1afe0e5c27f8d991b1e0fb460384a5025e138200ac009002a33d4887800102f2359c198802700520ebc6bf803100660482018d10f1ace0cc40138fbc8053443c6b38331004e00040118178801333d4887800102f2002427f8d670662009c8ea8d7f075e008e00e81ee801300040144005993e366c2858d948003001c000803b000a178c1de8009060e05dc485898b14d6035406b92e7041a01e420b4009915e001600484a5000a03b4080802308be262c00d82fd1dfe014a004c00501da06440004005801200046fc80050ae63c0a002c001004639fc0048df9221e00ec249821b009e009c0d5810501ae262c6fe8004804708340004009a39e0eec07492ff000300040048023098e145a011ca930003002400088730bc60ef4484920102ea469c53592e700460aec24d817d00f1008e1de85e31ba611bc0608457011e146c09f400180620b9c887802300020024249821b009e13fc07d80f9239e3d5c1dd8305221e058c0c981df220606dc0ee8e2502e100c601180010012443c249821b0062013e19881d3045232c2011d10f0046018c194910f0046018c8e783bb01f213fc01380010012013c7ab80551bca1c44881870700cd0156004910f0046018c27f804f1eae12948e783bb14d2051c0e6808d1889013e88780090046018c018c4ff15d23c0a011c0270002443c00480310046131c8d3801d009e437c00240318062131c8d380bb0062131c8d38123221e009c00081ab000a437c2f28324800b2ef406180048063009c000812303563ef42528d1b020a036406b8031221a0d2c065835d0bae4292018d10f004e000410d822f09ee3a6c018400198fa0002011c4930436021a000d10f01ea018c00e817b00fa0004778810100ee0152000c0ed01fe000426391b2800303b407f807d003a1d4c07a8009094a13241dd8023000202240f48f02811308ec16e82cb126a043c87b408798e6358c094812717c23794658407d803a006a004d10f001201f400e80818022006a03ec00900fa129487491cf077640ca03ec0d501ba39ec36e8c77013e06ac08283c3234e219c32b8d291c21019e7db821b00ce00c464981731961002603e8009078603543a98f0280fb00241de83c3077603543a9807d0dba04bc366802303d208f203ecea5094a024c0d1811d017a007481040099d4a035488784a50992473c8d38c0f09a61b740a080930142002432b8c27070a34a4810807d019a40e418582fc8013473c36e809f1cf6129426484d5234e443c13b80ef0442156411280810d06178c2ee83230d4e086c004408181aa4bca03dcbff0a16301203cc475011e04fa03bce6d035a0e0c10391610351) (q (ReplayFast.packedGroup 5 0x3874004400b981e007c00584e4800b007409f8001000a0eac27390630011002e00d801880030004002801d003600f40088f51001a47ba002c0050926002c00780d70049003e000801d003600146698493002602c401384cb00de002c0108499018e48b4016800d015e003c3b5808f0046262c06f80290475002e00d81710236011a004c00101b600246558014800b002c002805d0056060c009c0010215002e00e800500ba006c607800b0caa162427280d7000205c4001802b001a209485c400b800200340218012800b007400d800b063e133426885890156007c002839f1f06008c8d14005800a016a00fc01f00360cfc0018026802704ec009402982d6004a011d0ff09a2008a012c00300da00a485c40218a6e11c40104011878a00a4012400980220022001c151000500b60088557000500ae008852b000500a62618002804f00441604023929a000a010c67f0005007e2db8002803b31ac001401b8d32000a00cc5890155005600a88a2802f3f94001401581b6004403281b71d62000a009ce03000500468118002801f43e42494005800a003c008801307f601ec5d340139aee142c64c401188020fcc09b400f801e10041f98bf0801f30141fd8d7c800b012c64d83f500090026032816109f1000e00080030022002430b800d002e015c00a81dc8007000c05a80168013001c0018017001200bc006845d0032027400a4009835239b42bc40038006001c00680170022004c007800903b900461238c23008a12ea007c00d00ad000e008800f1cda000a007c2390007006c001800d03b9000e00d8003003e003a00dc00d03be076c1a88ed702923694121801b002e3c7c80a81af210d006e0ef81db000e11741a88faf032900661238c331fe61a5200bc007002e003400d845c802f007400d800d0002004c0ec81eb002e006434e80210a5240043708c108043005c006800f002607ac00c869d0f4a031434985eb03b605ec1a7912905da0ce401b81490e56017a00ec00d0002005c00c869d000e006c22e81eb03b2065400e817b00421e9493685eb2252497405c402180320034003845d03d600040ec800f002e00740bd81a1014e08241b6852902e238748008dbf1e1a053c0a684ed037e101c36981db05020bb41228359066d007600780190d3a092432485291f3a05c200cc001001a005c00c801b03d6076401f90b3075a12740b881670ded006e736800e803300340078333000e117400c813f0292082c7324019802e0034003845d001e0bac19982010606078c0008019003605e40fb81970416369488b8fd900c202da00dc0070032072c007800d08ba0bac18181f30bca) (ReplayFast.packedGroup 0 0x1c00b8005000200742738149000617ec005852902e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30124 : (runProg 6 (evenMask 217) (s30124,get4 s30124 0) p30124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h74 h84 h91 h94 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30124 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4820,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),(R Z5506 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1837 36),(R Z6872 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2858⟩,⟨⟨Z293,(R Z4963 u91 91),Z293,Z293⟩,⟨Z1112,(R Z5736 u112 112),Z1112,Z1112⟩,⟨(R u36 Z2035 36),(R Z7285 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u74 Z485 74),Z5260,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),Z5986,(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154)⟩,⟨(R u107 Z2278 107),(R Z7590 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3895⟩,⟨⟨(R u74 Z689 74),Z5393,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1651,(R Z6694 u116 116),Z1651,Z1651⟩,⟨Z2619,(R Z7813 u116 116),Z2619,Z2619⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),Z5575,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1909,Z6942,Z1909,Z1909⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z331 71),Z5017,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5770 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),(R Z7393 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z540 u91 91),(R Z5295 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1431 84),Z6086,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7625 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4211⟩,⟨⟨(R u71 Z740 71),Z5413,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z6766,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u36 Z2672 36),Z4679⟩⟩,⟨⟨⟨Z88,Z4889,Z88,Z88⟩,⟨(R (R u84 Z1022 84) u116 116),Z5615,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6990 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z364 71),Z5048,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5820 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z7470,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3388⟩,⟨⟨(R u74 Z587 74),(R Z5324 u91 91),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1487,Z6418,Z1487,Z1487⟩,⟨Z2472,Z7707,Z2472,Z2472⟩,Z4306⟩,⟨⟨Z785,(R Z5456 u91 91),Z785,Z785⟩,⟨Z1757,Z6797,Z1757,Z1757⟩,Z2755,(R Z4769 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4941,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u69 69),Z5645,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1990 7),Z7026,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5215 u91 91) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R Z5847 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z7526 u28 28),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3519⟩,⟨⟨Z638,Z5365,Z638,Z638⟩,⟨(R u127 Z1583 127),(R Z6558 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2550 121),(R Z7754 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4427⟩,⟨⟨(R u65 Z843 65),(R Z5484 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1821 36),(R Z6843 u28 28),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u126 Z2813 126),(R Z4792 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4831 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5540,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1874,(R Z6879 u116 116),Z1874,Z1874⟩,Z2863⟩,⟨⟨(R Z297 u69 69),Z4977,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1124 u94 94),Z5741,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2047 36),Z7335,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u74 Z489 74),Z5269,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z6002,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2308,(R Z7594 u28 28),Z2308,Z2308⟩,Z4010⟩,⟨⟨(R u7 Z710 7),(R Z5398 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u94 94),Z6719,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2651,(R Z7821 u116 116),Z2651,Z2651⟩,Z4583⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),Z5584,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u69 69),(R Z6957 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2907⟩,⟨⟨(R u7 Z335 7),Z5033,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5775,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z7421 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨Z555,Z5304,Z555,Z555⟩,⟨(R u84 Z1437 84),(R Z6226 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2401,(R Z7641 u116 116),Z2401,Z2401⟩,Z4243⟩,⟨⟨(R u71 Z748 71),(R Z5426 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z6777 u116 116),Z1706,Z1706⟩,(R u36 Z2680 36),Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5628,Z1032,Z1032⟩,⟨Z1957,(R (R Z6999 u28 28) u116 116),Z1957,Z1957⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),(R Z5193 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z5826,Z1212,Z1212⟩,⟨(R Z2183 u110 110),Z7479,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3427⟩,⟨⟨Z599,Z5336,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),Z6450,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7716 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4330 u91 91)⟩,⟨⟨Z796,(R Z5460 u91 91),Z796,Z796⟩,⟨(R Z1761 u100 100),Z6811,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2764,Z4776⟩⟩,⟨⟨⟨Z267,Z4946,Z267,Z267⟩,⟨Z1077,Z5711,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z7205 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u74 Z470 74),(R Z5220 u91 91),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u57 Z1239 57),Z5854,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2253 36),Z7541,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3613⟩,⟨⟨(R Z647 u69 69),Z5370,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u127 Z1595 127),Z6602,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2576,(R (R Z7764 u28 28) u116 116),Z2576,Z2576⟩,Z4447⟩,⟨⟨(R u65 Z851 65),(R (R Z5489 u91 91) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1825 36),Z6856,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2821,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4836,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5563,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1894,Z6911,Z1894,Z1894⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z319 71),Z4985,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z5750,Z1129,Z1129⟩,⟨Z2072,Z7348,Z2072,Z2072⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z493,Z5275,Z493,Z493⟩,⟨(R Z1336 u94 94),Z6018,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7607,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4038⟩,⟨⟨(R u7 Z719 7),Z5403,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7826,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z5604,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z6974,Z1924,Z1924⟩,Z2920⟩,⟨⟨(R u7 Z339 7),(R Z5038 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5780,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7448 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3353⟩,⟨⟨(R u74 Z575 74),(R Z5314 u91 91),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1443 u91 91),Z6354,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u107 Z2440 107),Z7662,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4271⟩,⟨⟨Z768,(R Z5433 u91 91),Z768,Z768⟩,⟨(R u36 Z1726 36),Z6784,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2735,Z4735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z5633 u112 112),Z1054,Z1054⟩,⟨(R Z1971 u110 110),Z7011,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2952 121)⟩,⟨⟨Z387,(R Z5201 u112 112),Z387,Z387⟩,⟨(R u84 Z1219 84),Z5835,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2220 107),(R Z7491 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3449⟩,⟨⟨Z620,Z5344,Z620,Z620⟩,⟨Z1554,Z6514,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z7741 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4347 u91 91)⟩,⟨⟨(R Z806 u112 112),(R (R Z5466 u91 91) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,(R Z2770 u125 125),Z4781⟩⟩,⟨⟨⟨Z271,Z4950,Z271,Z271⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5725 u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),Z7244,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u74 Z477 74),Z5237,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u57 Z1251 57),Z5864,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z2257 36),(R Z7550 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3663⟩,⟨⟨Z652,Z5376,Z652,Z652⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6626,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7798,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4514⟩,⟨⟨Z859,(R Z5494 u91 91),Z859,Z859⟩,⟨(R u36 Z1829 36),Z6860,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2829,(R Z4803 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4855,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R Z5569 u112 112),Z910,Z910⟩,⟨Z1900,Z6925,Z1900,Z1900⟩,Z2884⟩,⟨⟨(R u71 Z327 71),Z5008,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z5765,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7372,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z519 u43 43),Z5290,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1362 u28 28) u155 155),Z6054,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2334,Z7618,Z2334,Z2334⟩,Z4106⟩,⟨⟨(R u7 Z725 7),Z5408,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z6759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z7844 u116 116),Z2667,Z2667⟩,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4884 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5611,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,Z6978,Z1937,Z1937⟩,(R Z2927 u116 116)⟩,⟨⟨(R u7 Z343 7),Z5043,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,Z5786,Z1184,Z1184⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7463,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨(R u74 Z583 74),(R (R Z5320 u91 91) u112 112),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6382,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7675,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z4298⟩,⟨⟨Z776,(R Z5439 u91 91),Z776,Z776⟩,⟨Z1744,Z6793,Z1744,Z1744⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4745⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4932,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1064,Z5639,Z1064,Z1064⟩,⟨(R Z1976 u110 110),Z7017,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5206,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1223,(R Z5841 u112 112),Z1223,Z1223⟩,⟨(R u107 Z2228 107),Z7517,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3501⟩,⟨⟨Z629,Z5348,Z629,Z629⟩,⟨Z1564,(R Z6538 u28 28),Z1564,Z1564⟩,⟨(R u121 Z2542 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4379⟩,⟨⟨Z811,(R Z5470 u91 91),Z811,Z811⟩,⟨(R u107 Z1808 107),Z6834,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 Z2806 126),Z4786⟩⟩,⟨⟨⟨Z289,(R Z4958 u91 91),Z289,Z289⟩,⟨Z1103,(R Z5732 u112 112),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z7270 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u74 Z481 74),Z5243,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u121 Z1279 121),Z5962,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,(R Z7568 u28 28),Z2261,Z2261⟩,Z3823⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5380,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1638,Z6650,Z1638,Z1638⟩,⟨(R Z2610 u116 116),(R Z7806 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4542⟩,⟨⟨Z882,(R Z5500 u91 91),Z882,Z882⟩,⟨(R u36 Z1833 36),Z6865,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2854,(R Z4808 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z5511,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1838 36),Z6874,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u127 Z2859 127)⟩,⟨⟨(R Z294 u69 69),(R Z4964 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1114,Z5738,Z1114,Z1114⟩,⟨(R u36 Z2041 36),(R Z7288 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u74 Z486 74),(R Z5261 u112 112),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5990 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2284,(R Z7591 u28 28),Z2284,Z2284⟩,Z3955⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5394,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1652,(R Z6702 u116 116),Z1652,Z1652⟩,⟨Z2620,(R Z7815 u116 116),Z2620,Z2620⟩,Z4574⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z947 84),Z5578,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1911,Z6953,Z1911,Z1911⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z332 71),Z5018,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5771 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),(R Z7401 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3305 126)⟩,⟨⟨Z546,(R Z5296 u112 112),Z546,Z546⟩,⟨Z1433,(R Z6094 u116 116),Z1433,Z1433⟩,⟨(R (R Z2345 u110 110) u125 125),Z7626,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z4227 u112 112)⟩,⟨⟨(R u71 Z742 71),Z5415,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6770,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u36 Z2674 36),Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4890,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5625 u112 112),Z1023,Z1023⟩,⟨Z1951,(R Z6993 u28 28),Z1951,Z1951⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z365 71),Z5049,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),(R Z5821 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2164,(R Z7472 u116 116),Z2164,Z2164⟩,Z3390⟩,⟨⟨(R u74 Z588 74),(R Z5325 u91 91),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1490,Z6422,Z1490,Z1490⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7708,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4307⟩,⟨⟨Z787,(R (R Z5457 u91 91) u112 112),Z787,Z787⟩,⟨Z1758,Z6802,Z1758,Z1758⟩,Z2757,Z4771⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4942,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u69 69),Z5648,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1992 7),(R Z7029 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z431 65),(R Z5216 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R Z5848 u112 112),Z1228,Z1228⟩,⟨(R (R u107 Z2240 107) u123 123),(R Z7527 u28 28),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3545⟩,⟨⟨Z641,(R Z5366 u112 112),Z641,Z641⟩,⟨(R u127 Z1588 127),(R (R Z6562 u28 28) u116 116),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2551 121),(R Z7759 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4430⟩,⟨⟨(R u65 Z845 65),(R Z5485 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1822 36),(R Z6844 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 Z2815 126),Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4832,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5547,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,(R Z6881 u116 116),Z1879,Z1879⟩,Z2864⟩,⟨⟨(R Z298 u69 69),Z4981,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1126 u94 94),Z5744,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2048 36),Z7336,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u74 Z490 74),(R Z5270 u112 112),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u74 Z1317 74),Z6006,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2310,(R (R Z7595 u28 28) u116 116),Z2310,Z2310⟩,(R Z4022 u112 112)⟩,⟨⟨(R u7 Z713 7),(R Z5399 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u94 94),Z6720,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2655,Z7822,Z2655,Z2655⟩,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4876 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z5598,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1921 u69 69),(R Z6961 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2908⟩,⟨⟨(R u7 Z336 7),Z5034,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5776,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z7428,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨Z564,Z5305,Z564,Z564⟩,⟨(R u84 Z1438 84),(R Z6310 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2423 u43 43),(R (R Z7650 u28 28) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4246⟩,⟨⟨(R u71 Z749 71),(R Z5428 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6779,Z1712,Z1712⟩,(R u36 Z2683 36),Z4711⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5629,Z1046,Z1046⟩,⟨Z1962,Z7003,Z1962,Z1962⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z369 71),Z5197,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),Z5829,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2216 107),(R Z7481 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3443⟩,⟨⟨Z602,Z5338,Z602,Z602⟩,⟨(R (R Z1498 u94 94) u125 125),Z6474,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2507,(R Z7725 u116 116),Z2507,Z2507⟩,(R Z4338 u91 91)⟩,⟨⟨Z798,(R Z5461 u91 91),Z798,Z798⟩,⟨(R Z1762 u100 100),Z6813,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2766 u125 125),(R Z4777 u112 112)⟩⟩,⟨⟨⟨Z268,Z4947,Z268,Z268⟩,⟨Z1079,Z5713,Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z7211,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071⟩,⟨⟨(R u74 Z472 74),Z5229,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 Z1242 57),Z5855,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z7542,Z2254,Z2254⟩,Z3645⟩,⟨⟨(R Z649 u69 69),Z5371,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1600 u91 91),Z6610,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7769,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4450⟩,⟨⟨(R u65 Z853 65),(R (R Z5490 u91 91) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1826 36),Z6857,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2825,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5564,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1895,Z6913,Z1895,Z1895⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z320 71),Z4986,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5761 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z7357 u28 28),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z514,(R Z5285 u112 112),Z514,Z514⟩,⟨Z1353,(R Z6022 u116 116),Z1353,Z1353⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7610 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4042⟩,⟨⟨(R u7 Z720 7),Z5404,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z6753,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7828 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z5606,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z6975,Z1925,Z1925⟩,Z2924⟩,⟨⟨(R u7 Z340 7),(R Z5039 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5781,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z7449 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩,⟨⟨(R u74 Z576 74),(R Z5316 u91 91),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1447,Z6358,Z1447,Z1447⟩,⟨(R u127 Z2441 127),Z7668,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z4286 u112 112)⟩,⟨⟨Z770,(R Z5435 u91 91),Z770,Z770⟩,⟨Z1729,Z6785,Z1729,Z1729⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4736 u91 91)⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨Z1056,(R Z5635 u112 112),Z1056,Z1056⟩,⟨(R Z1972 u110 110),Z7012,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z398 1),Z5202,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z5838 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2222 107),Z7507,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3469⟩,⟨⟨Z621,(R Z5345 u112 112),Z621,Z621⟩,⟨Z1556,Z6518,Z1556,Z1556⟩,⟨(R u121 Z2535 121),(R Z7742 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4351 u91 91)⟩,⟨⟨(R Z807 u112 112),(R Z5467 u91 91),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R Z1791 u43 43),Z6823,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2771 u125 125),Z4782⟩⟩,⟨⟨⟨Z285,(R Z4953 u91 91),Z285,Z285⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5726,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),(R Z7252 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u74 Z478 74),Z5239,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u121 Z1268 121),Z5866,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,Z7557,Z2258,Z2258⟩,Z3670⟩,⟨⟨Z654,Z5377,Z654,Z654⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6634,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,Z7799,Z2596,Z2596⟩,Z4531⟩,⟨⟨Z864,(R Z5495 u91 91),Z864,Z864⟩,⟨(R u36 Z1830 36),(R Z6861 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2832,(R Z4805 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4857,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z5570 u112 112),Z915,Z915⟩,⟨Z1902,Z6926,Z1902,Z1902⟩,Z2885⟩,⟨⟨(R u71 Z328 71),Z5010,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5766,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z7375 u116 116),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u107 Z523 107),(R Z5292 u112 112),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6058,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2336,(R Z7621 u116 116),Z2336,Z2336⟩,(R Z4195 u91 91)⟩,⟨⟨(R u71 Z733 71),Z5409,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z6762 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z7846 u116 116),Z2668,Z2668⟩,(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4885 u112 112),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5612,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6980 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2928⟩,⟨⟨(R u71 Z361 71),Z5044,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R Z5817 u112 112),Z1196,Z1196⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z7464,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨(R u74 Z584 74),(R Z5321 u91 91),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6386,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2459,(R Z7676 u116 116),Z2459,Z2459⟩,Z4299⟩,⟨⟨Z777,(R Z5440 u91 91),Z777,Z777⟩,⟨Z1746,Z6794,Z1746,Z1746⟩,Z2748,Z4748⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4933,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1067,Z5640,Z1067,Z1067⟩,⟨Z1977,(R Z7020 u116 116),Z1977,Z1977⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5211 u91 91),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1224,(R Z5843 u112 112),Z1224,Z1224⟩,⟨(R u107 Z2233 107),Z7518,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3503⟩,⟨⟨Z631,Z5349,Z631,Z631⟩,⟨(R Z1579 u63 63),(R Z6542 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2544 121),(R Z7749 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4399⟩,⟨⟨(R u1 Z814 1),(R Z5471 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z6835,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2807 126),Z4788⟩⟩,⟨⟨⟨Z290,(R (R Z4959 u91 91) u112 112),Z290,Z290⟩,⟨Z1105,(R Z5733 u112 112),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z7274,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3120 u123 123)⟩,⟨⟨(R u74 Z482 74),Z5244,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1280 121),Z5970,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2262 36),(R Z7578 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3854⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R Z5390 u112 112),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1639,(R Z6666 u116 116),Z1639,Z1639⟩,⟨Z2611,Z7808,Z2611,Z2611⟩,Z4543⟩,⟨⟨Z883,(R Z5501 u91 91),Z883,Z883⟩,⟨(R u36 Z1834 36),(R Z6867 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2855,(R Z4809 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5515,Z897,Z897⟩,⟨Z1871,Z6875,Z1871,Z1871⟩,(R u127 Z2860 127)⟩,⟨⟨(R Z295 u69 69),Z4973,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1118,Z5739,Z1118,Z1118⟩,⟨(R u36 Z2042 36),(R Z7322 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u74 Z487 74),Z5264,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5994,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z7592 u28 28),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3974⟩,⟨⟨Z705,Z5395,Z705,Z705⟩,⟨(R Z1653 u94 94),(R Z6710 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2623,(R Z7817 u116 116),Z2623,Z2623⟩,Z4581⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),Z5579,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1914,Z6954,Z1914,Z1914⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5019,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1161 71),(R Z5772 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7407,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3319⟩,⟨⟨Z551,Z5300,Z551,Z551⟩,⟨(R u84 Z1434 84),(R Z6194 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7628 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4231⟩,⟨⟨(R u71 Z745 71),(R (R Z5424 u91 91) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z6771,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2677,Z4695⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4891,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z5626,Z1025,Z1025⟩,⟨Z1953,(R Z6995 u28 28),Z1953,Z1953⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z366 71),Z5052,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z5823,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u74 Z2171 74),Z7475,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3424⟩,⟨⟨Z591,(R Z5333 u112 112),Z591,Z591⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6442 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7710 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4315 u91 91)⟩,⟨⟨Z790,(R Z5458 u91 91),Z790,Z790⟩,⟨(R Z1759 u100 100),(R Z6808 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2758,Z4773⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4944,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u69 69),Z5650,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1993 7),(R Z7032 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u74 Z467 74),(R Z5218 u91 91),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1232,(R Z5850 u112 112),Z1232,Z1232⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z7529 u28 28) u116 116),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3546⟩,⟨⟨Z644,Z5367,Z644,Z644⟩,⟨(R u127 Z1589 127),(R Z6566 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2556,(R Z7760 u28 28),Z2556,Z2556⟩,(R Z4443 u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5486 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1823 36),(R (R Z6846 u28 28) u116 116),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z2816 126),Z4794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4834,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z5549,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,(R Z6883 u116 116),Z1885,Z1885⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z308 7),Z4983,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1127 u94 94),Z5745,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2054,Z7337,Z2054,Z2054⟩,(R u127 Z3257 127)⟩,⟨⟨(R u74 Z491 74),Z5273,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1322 74),Z6010,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7596 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4026⟩,⟨⟨(R u7 Z714 7),(R Z5400 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1658 u94 94),Z6725,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2658,Z7823,Z2658,Z2658⟩,Z4631⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z5600,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u69 69),Z6965,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2912⟩,⟨⟨(R u7 Z337 7),(R Z5036 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5777,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7440,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3328⟩,⟨⟨(R u74 Z573 74),Z5308,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1439,Z6318,Z1439,Z1439⟩,⟨(R u107 Z2438 107),Z7660,(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z4255 u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z5429 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1723 36),Z6780,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2719,Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z5630,Z1051,Z1051⟩,⟨Z1963,Z7009,Z1963,Z1963⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z370 71),Z5198,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),Z5830,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2217 107),(R Z7484 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3445⟩,⟨⟨Z609,Z5341,Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z6486 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7736 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4339 u91 91)⟩,⟨⟨Z801,(R Z5462 u91 91),Z801,Z801⟩,⟨Z1763,Z6814,Z1763,Z1763⟩,(R Z2767 u125 125),Z4778⟩⟩,⟨⟨⟨Z269,Z4948,Z269,Z269⟩,⟨Z1082,Z5714,Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z7217 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u74 Z473 74),Z5233,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u57 Z1248 57),Z5858,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,(R Z7544 u116 116),Z2255,Z2255⟩,Z3649⟩,⟨⟨(R Z650 u69 69),Z5374,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1606,Z6614,Z1606,Z1606⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7787,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4451⟩,⟨⟨(R u65 Z854 65),(R (R Z5491 u91 91) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1827 36),Z6858,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2826,(R Z4800 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4852 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z5566 u112 112),Z908,Z908⟩,⟨Z1898,Z6919,Z1898,Z1898⟩,Z2874⟩,⟨⟨(R u71 Z321 71),Z4988,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5762,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7365,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z515 u43 43),Z5288,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1358,Z6026,Z1358,Z1358⟩,⟨(R (R Z2321 u61 61) u173 173),Z7612,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z4098⟩,⟨⟨(R u7 Z722 7),Z5405,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z6754 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7835 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4881,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1013 84),Z5609,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z6976,Z1928,Z1928⟩,(R Z2925 u116 116)⟩,⟨⟨(R u7 Z341 7),(R Z5040 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5783,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨Z579,(R Z5317 u91 91),Z579,Z579⟩,⟨Z1461,(R Z6362 u28 28),Z1461,Z1461⟩,⟨(R u127 Z2443 127),Z7673,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4291⟩,⟨⟨Z771,(R (R Z5436 u91 91) u112 112),Z771,Z771⟩,⟨Z1732,Z6786,Z1732,Z1732⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4741⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4930 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1058,(R Z5636 u112 112),Z1058,Z1058⟩,⟨(R Z1974 u110 110),(R Z7014 u116 116),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5204,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1221 84),(R Z5839 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2224 107),Z7508,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3471⟩,⟨⟨Z625,Z5346,Z625,Z625⟩,⟨Z1558,(R Z6526 u116 116),Z1558,Z1558⟩,⟨(R u121 Z2538 121),(R Z7743 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4359 u91 91)⟩,⟨⟨(R Z809 u112 112),(R Z5468 u91 91),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u107 Z1802 107),Z6824,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u126 Z2800 126),(R Z4784 u91 91)⟩⟩,⟨⟨⟨Z287,(R Z4955 u91 91),Z287,Z287⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5728,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),(R Z7253 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3116⟩,⟨⟨(R u74 Z479 74),(R Z5240 u112 112),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u121 Z1270 121),Z5869,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2259 36),(R Z7559 u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3696⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5378,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6638,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),(R Z7801 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4535⟩,⟨⟨Z871,(R Z5496 u91 91),Z871,Z871⟩,⟨(R u36 Z1831 36),Z6862,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2852,(R (R Z4806 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z5572,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1903,Z6931,Z1903,Z1903⟩,Z2888⟩,⟨⟨(R u71 Z329 71),Z5015,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5768 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z7388,Z2083,Z2083⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u107 Z526 107),(R Z5293 u112 112),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6074,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2339,Z7622,Z2339,Z2339⟩,Z4199⟩,⟨⟨(R u71 Z736 71),Z5410,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z6764,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u36 Z2669 36),(R Z7848 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4886 u112 112),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5613,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6986,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z362 71),Z5045,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,(R Z5818 u112 112),Z1197,Z1197⟩,⟨(R (R (R Z2160 u10 10) u58 58) u170 170),(R Z7466 u116 116),(R (R (R Z2160 u10 10) u58 58) u170 170),(R (R (R Z2160 u10 10) u58 58) u170 170)⟩,Z3384⟩,⟨⟨(R u74 Z585 74),(R Z5322 u91 91),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1484,(R Z6394 u116 116),Z1484,Z1484⟩,⟨Z2461,(R (R Z7695 u28 28) u116 116),Z2461,Z2461⟩,Z4303⟩,⟨⟨Z778,(R Z5441 u91 91),Z778,Z778⟩,⟨Z1755,Z6795,Z1755,Z1755⟩,Z2749,Z4749⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4935,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1070 u69 69),Z5641,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1984 7),Z7022,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z424 65),(R Z5212 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R Z5844 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z7520 u116 116),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3505⟩,⟨⟨Z632,Z5350,Z632,Z632⟩,⟨Z1581,(R Z6550 u28 28),Z1581,Z1581⟩,⟨(R u121 Z2547 121),(R Z7750 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4403⟩,⟨⟨(R u1 Z817 1),(R (R Z5481 u91 91) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),(R Z6840 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u126 Z2809 126),Z4789⟩⟩,⟨⟨⟨Z291,(R Z4960 u91 91),Z291,Z291⟩,⟨Z1106,(R Z5734 u112 112),Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R Z7276 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3121 u116 116) u123 123)⟩,⟨⟨(R u74 Z483 74),Z5245,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1282 u91 91),Z5974,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2271 107),(R Z7588 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3866⟩,⟨⟨(R u74 Z679 74),Z5391,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1640,(R Z6682 u116 116),Z1640,Z1640⟩,⟨(R Z2612 u116 116),Z7809,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4545⟩,⟨⟨(R Z885 u20 20),(R Z5503 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1835 36),Z6868,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u127 Z2856 127),(R Z4810 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,Z5519,Z899,Z899⟩,⟨Z1873,(R Z6876 u116 116),Z1873,Z1873⟩,(R u127 Z2862 127)⟩,⟨⟨(R Z296 u69 69),Z4975,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1123 u94 94),Z5740,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z7333 u28 28),Z2044,Z2044⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u74 Z488 74),Z5266,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5998,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2295,(R Z7593 u28 28),Z2295,Z2295⟩,Z3998⟩,⟨⟨(R u7 Z707 7),(R Z5397 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u94 94),Z6717,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,Z7818,Z2632,Z2632⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4865,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),Z5582,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1919 u69 69),Z6955,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z334,(R Z5029 u112 112),Z334,Z334⟩,⟨(R u71 Z1163 71),Z5774,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z7413 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨Z553,Z5301,Z553,Z553⟩,⟨(R u84 Z1435 84),Z6202,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u125 125),Z7639,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4239⟩,⟨⟨(R u71 Z746 71),(R Z5425 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z6774,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u36 Z2678 36),Z4699⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4892,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,Z5627,Z1027,Z1027⟩,⟨Z1954,(R Z6996 u28 28),Z1954,Z1954⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z367 71),Z5054,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,Z5825,Z1210,Z1210⟩,⟨(R u74 Z2177 74),(R Z7477 u116 116),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3425⟩,⟨⟨Z597,Z5334,Z597,Z597⟩,⟨(R (R Z1496 u94 94) u125 125),Z6446,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7713,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z4319 u91 91)⟩,⟨⟨Z795,(R Z5459 u91 91),Z795,Z795⟩,⟨(R Z1760 u100 100),Z6810,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2761,Z4774⟩⟩,⟨⟨⟨Z247,(R Z4945 u112 112),Z247,Z247⟩,⟨Z1076,(R Z5710 u112 112),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z7188,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u74 Z469 74),(R Z5219 u91 91),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1235,Z5853,Z1235,Z1235⟩,⟨Z2242,Z7539,Z2242,Z2242⟩,Z3610⟩,⟨⟨(R Z646 u69 69),Z5369,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u127 Z1594 127),(R Z6594 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2560,(R (R Z7761 u28 28) u116 116),Z2560,Z2560⟩,Z4446⟩,⟨⟨(R u65 Z849 65),(R (R Z5488 u91 91) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1824 36),Z6851,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u126 Z2818 126),Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5562,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z6902,Z1893,Z1893⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z317 7),(R Z4984 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),Z5748,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,Z7338,Z2059,Z2059⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u74 Z492 74),Z5274,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1328 74),Z6014,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7605,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4030⟩,⟨⟨(R u7 Z716 7),(R Z5401 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6727,Z1659,Z1659⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7825 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4642⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4878,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z1007 84),Z5602,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1923 u69 69),(R Z6972 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2914⟩,⟨⟨(R u7 Z338 7),(R Z5037 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5779,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7445 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3351⟩,⟨⟨(R u74 Z574 74),Z5310,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1440 84),(R Z6342 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7661,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z4259⟩,⟨⟨Z758,(R Z5432 u91 91),Z758,Z758⟩,⟨(R u36 Z1724 36),(R Z6783 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2731,Z4734⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5632 u112 112),Z1053,Z1053⟩,⟨Z1966,Z7010,Z1966,Z1966⟩,(R u121 Z2951 121)⟩,⟨⟨Z386,Z5200,Z386,Z386⟩,⟨Z1217,Z5833,Z1217,Z1217⟩,⟨(R u107 Z2219 107),(R Z7488 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3446⟩,⟨⟨Z615,Z5342,Z615,Z615⟩,⟨Z1553,Z6506,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z7737 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4342 u91 91) u112 112)⟩,⟨⟨Z805,(R Z5465 u91 91),Z805,Z805⟩,⟨(R Z1764 u100 100),(R Z6816 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2769 u125 125),Z4780⟩⟩,⟨⟨⟨Z270,Z4949,Z270,Z270⟩,⟨Z1088,Z5715,Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z7225 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u74 Z476 74),Z5236,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1250 57),Z5860,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u36 Z2256 36),Z7547,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3661⟩,⟨⟨(R Z651 u69 69),(R Z5375 u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1614,(R Z6622 u116 116),Z1614,Z1614⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7789 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4454⟩,⟨⟨(R u65 Z856 65),(R (R Z5492 u91 91) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1828 36),Z6859,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2828,(R Z4802 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4853,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z5568 u112 112),Z909,Z909⟩,⟨Z1899,Z6920,Z1899,Z1899⟩,Z2878⟩,⟨⟨(R u71 Z322 71),Z4989,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5764,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u100 100),Z7370,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R Z518 u43 43),Z5289,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1360,Z6046,Z1360,Z1360⟩,⟨Z2332,Z7613,Z2332,Z2332⟩,Z4103⟩,⟨⟨(R u7 Z723 7),Z5406,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6756,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2665 u123 123),(R Z7842 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4883 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R Z5610 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z6977,Z1931,Z1931⟩,(R Z2926 u116 116)⟩,⟨⟨(R u7 Z342 7),Z5042,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5784,Z1182,Z1182⟩,⟨Z2136,Z7461,Z2136,Z2136⟩,Z3375⟩,⟨⟨Z582,(R Z5319 u91 91),Z582,Z582⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6374,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7674,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z4295⟩,⟨⟨Z774,(R Z5437 u91 91),Z774,Z774⟩,⟨Z1743,(R Z6791 u116 116),Z1743,Z1743⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4743⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4931,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1062,Z5638,Z1062,Z1062⟩,⟨(R Z1975 u110 110),Z7016,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5205,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1222,(R Z5840 u112 112),Z1222,Z1222⟩,⟨(R u107 Z2226 107),(R Z7510 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3489⟩,⟨⟨Z628,Z5347,Z628,Z628⟩,⟨Z1559,(R Z6534 u28 28),Z1559,Z1559⟩,⟨(R u121 Z2541 121),(R Z7744 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4363 u91 91)⟩,⟨⟨(R Z810 u112 112),(R Z5469 u91 91),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u107 Z1805 107),Z6831,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 Z2803 126),Z4785⟩⟩,⟨⟨⟨Z288,(R Z4956 u91 91),Z288,Z288⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5730,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z7265,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3118 u116 116) u123 123)⟩,⟨⟨(R u74 Z480 74),Z5241,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u121 Z1271 121),Z5954,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2260 36),(R Z7562 u116 116),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3757⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5379,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6646 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),Z7803,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4539⟩,⟨⟨Z873,(R Z5497 u91 91),Z873,Z873⟩,⟨(R u36 Z1832 36),Z6864,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u127 Z2853 127),(R Z4807 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4861 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z5574,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1905,Z6940,Z1905,Z1905⟩,Z2897⟩,⟨⟨(R u71 Z330 71),Z5016,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5769 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z7390 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u107 Z532 107),(R Z5294 u112 112),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1366 u28 28) u155 155),Z6082,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7623,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4203⟩,⟨⟨(R u71 Z739 71),Z5412,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z6765,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2671,Z4675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4887 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5614,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6988,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z363 71),Z5047,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z5819 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z7469,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3385⟩,⟨⟨(R u74 Z586 74),(R Z5323 u91 91),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1485,(R Z6410 u28 28),Z1485,Z1485⟩,⟨Z2463,Z7705,Z2463,Z2463⟩,Z4305⟩,⟨⟨Z779,(R Z5454 u91 91),Z779,Z779⟩,⟨Z1756,(R Z6796 u28 28),Z1756,Z1756⟩,Z2752,Z4768⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4937 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u69 69),Z5644,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1986 7),(R Z7025 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z427 65),(R Z5214 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),(R Z5845 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R u107 Z2238 107) u123 123),(R Z7522 u28 28),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3517⟩,⟨⟨Z635,Z5363,Z635,Z635⟩,⟨Z1582,(R Z6554 u28 28),Z1582,Z1582⟩,⟨(R u121 Z2548 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4411⟩,⟨⟨(R u65 Z840 65),(R Z5482 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1820 36),(R Z6841 u28 28),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u126 Z2812 126),Z4791⟩⟩,⟨⟨⟨Z292,(R Z4962 u91 91),Z292,Z292⟩,⟨Z1108,(R Z5735 u112 112),Z1108,Z1108⟩,⟨Z2030,Z7283,Z2030,Z2030⟩,(R Z3123 u116 116)⟩,⟨⟨(R u74 Z484 74),Z5258,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1288,Z5978,Z1288,Z1288⟩,⟨(R u107 Z2272 107),(R Z7589 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3868⟩,⟨⟨(R u74 Z683 74),Z5392,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1649,Z6686,Z1649,Z1649⟩,⟨Z2613,(R Z7810 u116 116),Z2613,Z2613⟩,(R Z4562 u112 112)⟩,⟨⟨(R u84 Z891 84),(R Z5504 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1836 36),Z6869,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2857,(R Z4811 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30124 ok30124)
